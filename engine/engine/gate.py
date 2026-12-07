#!/usr/bin/env python3
"""Select the host's Lean gate or reserve the shared build lock for a portable run."""

from __future__ import annotations

import ctypes
from collections.abc import Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
import errno
import fcntl
import os
from pathlib import Path
import re
import select
import signal
import stat
import subprocess
import sys
import time
from typing import Final, NoReturn

HERE: Final = Path(__file__).resolve()
BUILD_LOCK: Final = Path.home() / ".cache/compass-build.lock"
SLOT: Final = "COMPASS_LEAN_GATE_SLOT"
SELECTED: Final = "ARTA_LEAN_GATE"
GATED_ENVIRONMENT: Final = ("HOME", "PATH", "TMPDIR", "LANG", "LEAN_NUM_THREADS", SLOT, SELECTED)
WAIT_SECONDS: Final = 4 * 60 * 60
GROUP_RECORD: Final = re.compile(rb"([1-9][0-9]*) ([0-9]+\.[0-9]{6}|[0-9a-f-]{36}:[0-9]+)\n")


@dataclass(frozen=True)
class InstalledGate:
    command: Path


@dataclass(frozen=True)
class PortableSlot:
    lock: Path

    @property
    def command(self) -> Path:
        return HERE

    @property
    def owners(self) -> Path:
        return self.lock.with_suffix(".owners")

    def active(self) -> bool:
        """An inherited marker is valid only inside its recorded process group."""
        marker = os.environ.get(SLOT, "")
        if not marker.startswith("portable:"):
            return False
        group = os.getpgrp()
        owner = self.owners / f"{group}.group"
        try:
            pid, stamp = read_group(owner)
        except FileNotFoundError:
            return False
        return (pid == group and marker == f"portable:{pid}:{stamp}"
                and GroupIdentity(self.owners).start(pid) == stamp)


def default_gate_paths() -> tuple[Path, ...]:
    return tuple(Path(directory) / "arta-lean-gate" for directory in os.get_exec_path())


def select_provider() -> InstalledGate | PortableSlot:
    """The first present executable owns this invocation and all its gated children."""
    override = os.environ.get(SELECTED)
    paths = default_gate_paths() if override is None else (Path(override),)
    for path in paths:
        try:
            path.lstat()
        except FileNotFoundError:
            if override is not None:
                raise
            continue
        if not stat.S_ISREG(path.stat().st_mode) or not os.access(path, os.X_OK):
            raise PermissionError(f"cannot execute selected Lean gate {path}")
        return InstalledGate(path.resolve(strict=True))
    slot = os.environ.get(SLOT, "")
    if (slot and not slot.startswith("portable:")) or os.environ.get("COMPASS_LEAN_GATE_WRAPPED"):
        raise FileNotFoundError(f"inherited installed gate is missing from {paths}")
    return PortableSlot(BUILD_LOCK)


def in_slot() -> bool:
    provider = select_provider()
    return provider.active() if isinstance(provider, PortableSlot) else bool(os.environ.get(SLOT))


def gate_command() -> Path:
    return select_provider().command


def enter_portable(command: Sequence[str]) -> None:
    """Enter once around a standalone build, including its ungated compiler children."""
    provider = select_provider()
    if isinstance(provider, PortableSlot) and not provider.active():
        exec_command([str(provider.command), *command], os.environ)


def read_group(path: Path) -> tuple[int, str]:
    record = GROUP_RECORD.fullmatch(path.read_bytes())
    if not record:
        raise ValueError(f"malformed portable slot owner {path}")
    pid, stamp = int(record[1]), record[2].decode("ascii")
    if pid <= 1 or pid > 2**31 - 1 or path.name != f"{pid}.group":
        raise ValueError(f"invalid process group in {path}")
    return pid, stamp


class GroupIdentity:
    """The native checker's start-time operations, loaded before forking the admitted command."""

    def __init__(self, owners: Path) -> None:
        self.lib = ctypes.CDLL(str(owners / "identity.so"))
        self.lib.arta_slot_start.argtypes = [ctypes.c_int, ctypes.c_char_p]
        self.lib.arta_slot_record.argtypes = [ctypes.c_char_p]
        self.lib.arta_slot_reap.argtypes = [ctypes.c_char_p, ctypes.c_char_p]

    @classmethod
    def build(cls, owners: Path) -> GroupIdentity:
        owners.mkdir(mode=0o700, exist_ok=True)
        directory = owners.lstat()
        if (not stat.S_ISDIR(directory.st_mode) or directory.st_uid != os.getuid()
                or directory.st_mode & (stat.S_IWGRP | stat.S_IWOTH)):
            raise PermissionError(f"portable slot needs a private owner directory: {owners}")
        pending = owners / "identity.new"
        subprocess.run(["cc", "-std=c11", "-fPIC", "-shared", "-o", pending,
                        HERE.with_name("slot_identity.c")], check=True, timeout=60)
        pending.replace(owners / "identity.so")
        return cls(owners)

    def start(self, pid: int) -> str | None:
        stamp = ctypes.create_string_buffer(80)
        error = self.lib.arta_slot_start(pid, stamp)
        if error == errno.ESRCH:
            return None
        self.check(error)
        return stamp.value.decode("ascii")

    @staticmethod
    def check(error: int) -> None:
        if error:
            raise OSError(error, os.strerror(error))

    def record(self, owners: Path) -> None:
        self.check(self.lib.arta_slot_record(os.fsencode(owners)))

    def reap_group(self, pid: int, expected: str) -> None:
        deadline = time.monotonic() + 10
        while self.start(pid) in (None, expected):
            error = self.lib.arta_slot_reap(str(pid).encode(), expected.encode())
            # macOS can return EPERM for an exited leader until its parent
            # reaps it. Only disappearance or a different identity ends the wait.
            if error != errno.EPERM:
                self.check(error)
            try:
                os.killpg(pid, 0)
            except ProcessLookupError:
                return
            except PermissionError:
                pass
            if time.monotonic() >= deadline:
                raise TimeoutError(f"process group {pid} still exists after portable slot recovery")
            time.sleep(0.025)

    def recover(self, owners: Path) -> None:
        for record in owners.iterdir():
            if record.name.startswith(".pending-"):
                record.unlink()  # An interrupted native record never admitted its command.
            if record.suffix != ".group":
                continue
            pid, expected = read_group(record)
            self.reap_group(pid, expected)
            record.unlink()


@contextmanager
def exclusive(lock: Path, timeout: float) -> Iterator[int]:
    lock.parent.mkdir(parents=True, exist_ok=True)
    with lock.open("a+b") as handle:
        deadline = time.monotonic() + timeout
        reported = False
        while True:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if not reported:
                    print(f"waiting for portable Lean slot {lock} (up to {timeout:g}s)", file=sys.stderr, flush=True)
                    reported = True
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise TimeoutError(f"timed out waiting for portable Lean slot {lock}") from None
                time.sleep(min(remaining, 0.1))
        # Close the descriptor to release it. A forked child still registering its
        # group shares the same open file description if its supervisor dies.
        yield handle.fileno()


def exec_command(command: Sequence[str], env: Mapping[str, str]) -> NoReturn:
    os.execvpe(command[0], list(command), env)


def exit_code(status: int) -> int:
    code = os.waitstatus_to_exitcode(status)
    return code if code >= 0 else 128 - code


def run_while_owner_lives(slot: PortableSlot, identity: GroupIdentity, descriptor: int,
                          owner_pipe: int, command: Sequence[str]) -> int:
    """The guardian retains the build lock until the work ends, even if its caller is killed."""
    guardian = os.getpid()
    child = os.fork()
    if not child:
        try:
            os.close(owner_pipe)
            os.setsid()
            pid = os.getpid()
            identity.record(slot.owners)
            _, stamp = read_group(slot.owners / f"{pid}.group")
            if os.getppid() != guardian:
                os._exit(1)
            os.set_inheritable(descriptor, True)
            exec_command(command, {**os.environ, SLOT: f"portable:{pid}:{stamp}",
                                   "LEAN_NUM_THREADS": "1", "COMPASS_CHECK_JOBS": "1"})
        except BaseException as exc:
            print(f"portable Lean slot: {exc}", file=sys.stderr, flush=True)
            os._exit(127)
    while True:
        ended, status = os.waitpid(child, os.WNOHANG)
        if ended:
            return exit_code(status)
        if select.select([owner_pipe], [], [], 0.1)[0]:
            # Our unreaped child still owns its PID, including before setsid/registration.
            os.kill(child, signal.SIGKILL)
            _, status = os.waitpid(child, 0)
            return exit_code(status)


def portable_run(slot: PortableSlot, command: Sequence[str], timeout: float = WAIT_SECONDS) -> int:
    if slot.active():
        exec_command(command, os.environ)
    if os.environ.get(SLOT, "").startswith("portable:"):
        raise ValueError("portable slot marker does not belong to this process group")
    with exclusive(slot.lock, timeout) as descriptor:
        groups = GroupIdentity.build(slot.owners)
        groups.recover(slot.owners)
        sys.stdout.flush()
        sys.stderr.flush()
        reader, writer = os.pipe()
        guardian = os.fork()
        if not guardian:
            try:
                os.close(writer)
                os.setsid()
                status = run_while_owner_lives(slot, groups, descriptor, reader, command)
                groups.recover(slot.owners)
                os._exit(status)
            except BaseException as exc:
                print(f"portable Lean slot: {exc}", file=sys.stderr, flush=True)
                os._exit(1)
        os.close(reader)
        try:
            _, status = os.waitpid(guardian, 0)
        finally:
            os.close(writer)
        # A killed guardian can leave its registered group behind. The caller
        # owns a second descriptor on the same kernel lock through recovery.
        groups.recover(slot.owners)
        return exit_code(status)


def main(args: list[str]) -> int:
    provider = select_provider()
    if args == ["--lock-path"]:
        print(BUILD_LOCK)
        return 0
    if args == ["--path"]:
        print(provider.command)
        return 0
    if args == ["--suite-wrapper"]:
        if isinstance(provider, PortableSlot) and not provider.active():
            print(provider.command)
        return 0
    if args in (["--require-slot"], ["--require-wrapper"]):
        wrapped = (args == ["--require-wrapper"] and isinstance(provider, InstalledGate)
                   and bool(os.environ.get("COMPASS_LEAN_GATE_WRAPPED")))
        if not (wrapped or in_slot()):
            raise ValueError("run inside the Lean slot")
        return 0
    if not args:
        raise ValueError("expected a command to run in the Lean slot")
    if args[0] == "--locked-build":
        if len(args) < 2:
            raise ValueError("expected a build command")
        args = args[1:]
        if isinstance(provider, InstalledGate):
            lock_script = r"""#!/usr/bin/env bash
# Run a build under the shared lock on macOS (lockf) or Linux (flock).
# Keep the lock file and propagate failure from either locking or the command.
set -eu

if [ "$#" -lt 2 ]; then
  echo "usage: with_build_lock.sh LOCK COMMAND [ARG...]" >&2
  exit 2
fi
lock=$1
shift
lock_directory=${lock%/*}
if [ "$lock_directory" = "$lock" ]; then lock_directory=.; fi
mkdir -p "$lock_directory"

if command -v lockf >/dev/null 2>&1; then
  exec lockf -k "$lock" "$@"
elif command -v flock >/dev/null 2>&1; then
  exec flock "$lock" "$@"
else
  echo "cannot take build lock $lock: install lockf (macOS) or flock (Linux)" >&2
  exit 127
fi
"""
            args = ["bash", "-c", lock_script, "with_build_lock.sh", str(BUILD_LOCK), str(provider.command), *args]
    if isinstance(provider, InstalledGate):
        exec_command([str(provider.command), *args], {**os.environ, SELECTED: str(provider.command)})
    return portable_run(provider, args)


def gated_environment(**settings: str) -> dict[str, str]:
    """The environment of a gated Lean call: the inherited variables above, then `settings`."""
    env = {**{k: os.environ[k] for k in GATED_ENVIRONMENT if k in os.environ}, **settings}
    provider = select_provider()
    if isinstance(provider, InstalledGate):
        env[SELECTED] = str(provider.command)
    return env


def unslotted(env: Mapping[str, str]) -> dict[str, str]:
    """A gated environment without its slot, for a program that makes no gated call: a compiler the
    runner starts by absolute path. What such a program computes then cannot depend on the slot it
    ran in, so a result kept under its environment (engine/runtime/objects.py) is one result in
    every slot. A program that may run Lean through the gate gets the gated environment itself."""
    return {k: v for k, v in env.items() if k not in (SLOT, SELECTED)}


def slot_lean_processes(env: Mapping[str, str]) -> int:
    """How many Lean processes a gated environment's slot may run at once: the gate gives each slot
    LEAN_NUM_THREADS. A runner reads it here and never sets it."""
    value = env.get("LEAN_NUM_THREADS", "")
    if not value.isdecimal() or int(value) < 1:
        raise ValueError(f"expected the gate's LEAN_NUM_THREADS, a positive whole number, not {value!r}")
    return int(value)

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"Lean slot: {exc}")
