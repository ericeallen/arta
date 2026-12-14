#!/usr/bin/env python3
"""Select the host's Lean gate or reserve the shared build lock for a portable run.

Provides gate selection and process-slot locking to bound concurrent Lean/Lake
builds and compiler invocations:

- `InstalledGate`: delegates to the first installed gate in `default_gate_paths`
  (or the `SELECTED` override) when present.
- `PortableSlot`: fallback when no host gate is installed. It acquires an
  exclusive `flock` on `BUILD_LOCK`, compiles `slot_identity.c`
  into a private `identity.so` to stamp each child process group with its kernel
  start time (guarding recovery kills against PID reuse), and spawns a guardian
  process that tears the group down if the caller dies. Waiters poll the lock
  without FIFO ordering. Later arrivals can overtake them. A waiter acquires
  the lock or reports a timeout after four hours. An installed gate sets its
  own admission policy.

Also provides `gated_environment`, `unslotted` (stripping slot markers so cached
builds share object-store keys across slots), and `slot_lean_processes`.

`Supervised`, `run_supervised` and `--within SECONDS -- COMMAND...` run a command within a
deadline in a process group of its own that keeps the caller's slot, and stop the whole group.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import ExitStack, contextmanager
import ctypes
from dataclasses import dataclass
import errno
import fcntl
import functools
import hashlib
import json
import locale
import math
import os
from pathlib import Path
import re
import select
import selectors
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from types import FrameType, TracebackType
from typing import IO, Final, Literal, NoReturn, Protocol, assert_never, overload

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
        """Does the owner record name this process group and its current kernel start time?"""
        group = os.getpgrp()
        owner = self.owners / f"{group}.group"
        try:
            pid, stamp = read_group(owner)
        except FileNotFoundError:
            return False
        private_directory(self.owners, "portable slot needs a private owner directory")
        return pid == group and GroupIdentity(self.owners).start(pid) == stamp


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
    """Check portable membership by process group, or the installed gate's own slot marker."""
    provider = select_provider()
    return provider.active() if isinstance(provider, PortableSlot) else bool(os.environ.get(SLOT))


def gate_command() -> Path:
    """Return the executable path of the active gate provider (host gate or this script)."""
    return select_provider().command


def enter_portable(command: Sequence[str]) -> None:
    """Enter once around a standalone build, including its ungated compiler children."""
    provider = select_provider()
    if isinstance(provider, PortableSlot) and not provider.active():
        exec_command([str(provider.command), *command], os.environ)


def private_directory(path: Path, refusal: str) -> None:
    """Make `path` a directory, or keep it, only if this user owns it and no one else may write in
    it; otherwise raise `PermissionError` with `refusal`, since another user could plant records."""
    path.mkdir(mode=0o700, exist_ok=True)
    directory = path.lstat()
    if (not stat.S_ISDIR(directory.st_mode) or directory.st_uid != os.getuid()
            or directory.st_mode & (stat.S_IWGRP | stat.S_IWOTH)):
        raise PermissionError(f"{refusal}: {path}")


def read_group(path: Path) -> tuple[int, str]:
    """Parse and validate a `<pid>.group` owner record (`<pid> <start-stamp>\\n`)."""
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        # Both stamp formats fit in 80 bytes. A malformed FIFO or a huge file cannot stall recovery.
        info = os.fstat(fd)
        data = os.read(fd, 81) if stat.S_ISREG(info.st_mode) and info.st_size <= 80 else b""
    finally:
        os.close(fd)
    record = GROUP_RECORD.fullmatch(data)
    if not record:
        raise ValueError(f"malformed portable slot owner {path}")
    pid, stamp = int(record[1]), record[2].decode("ascii")
    if pid <= 1 or pid > 2**31 - 1 or path.name != f"{pid}.group":
        raise ValueError(f"invalid process group in {path}")
    return pid, stamp


QUALIFICATION: Final = "ARTA_QUALIFICATION"
QUALIFICATION_CC: Final = "ARTA_QUALIFICATION_CC"
QUALIFICATION_RUN: Final = "ARTA_QUALIFICATION_RUN"


@dataclass(frozen=True)
class Compiler:
    """The C driver and its macOS build settings, selected together before a build."""
    path: str
    sdkroot: str | None
    developer_dir: str | None

    def __post_init__(self) -> None:
        if not Path(self.path).is_absolute():
            raise ValueError(f"{QUALIFICATION_CC} requires an absolute compiler path")
        for name, directory in (("SDKROOT", self.sdkroot), ("DEVELOPER_DIR", self.developer_dir)):
            if sys.platform == "darwin":
                if not directory or not Path(directory).is_absolute() or not Path(directory).is_dir():
                    raise ValueError(f"missing {name} directory {directory}")
            elif directory is not None:
                raise ValueError(f"unexpected {name} outside macOS")

    @property
    def settings(self) -> dict[str, str]:
        if self.sdkroot is None or self.developer_dir is None:
            return {}
        return {"SDKROOT": self.sdkroot, "DEVELOPER_DIR": self.developer_dir}

    def qualification_settings(self) -> dict[str, str]:
        # The marker must survive independently of the compiler: losing the latter must
        # never turn a qualified build into a fresh lookup on the host.
        return {QUALIFICATION: "1", QUALIFICATION_CC: self.path, **self.settings}


def query_path(name: str, out: bytes, err: bytes, code: int) -> str:
    if code:
        raise ValueError(f"{name} failed with exit {code}: {err.decode(errors='replace').strip()}")
    try:
        lines = out.decode().splitlines()
    except UnicodeDecodeError as error:
        raise ValueError(f"{name} returned invalid text: {error}") from error
    if len(lines) != 1 or "\0" in lines[0] or not Path(lines[0]).is_absolute():
        raise ValueError(f"{name} did not return one absolute path")
    return lines[0]


def host_compiler(environment: Mapping[str, str]) -> Compiler:
    """Resolve the host once, before even the qualification process tracker is available."""
    if sys.platform != "darwin":
        found = shutil.which("cc", path=environment.get("PATH"))
        if found is None:
            raise ValueError("cc is not on PATH")
        return Compiler(str(Path(found).resolve(strict=True)), None, None)

    def lookup(env: Mapping[str, str], *command: str) -> str:
        result = subprocess.run(command, env=env, capture_output=True, timeout=90)
        path = query_path(" ".join(command), result.stdout, result.stderr, result.returncode)
        return str(Path(path).resolve(strict=True))

    developer = lookup(environment, "/usr/bin/xcode-select", "-p")
    pinned = {**environment, "DEVELOPER_DIR": developer}
    sdk = lookup(pinned, "/usr/bin/xcrun", "--show-sdk-path")
    return Compiler(lookup(pinned, "/usr/bin/xcrun", "--find", "cc"), sdk, developer)


def qualification_compiler(environment: Mapping[str, str]) -> Compiler | None:
    """Only a standalone invocation may omit the compiler selection."""
    if not any(key in environment for key in (QUALIFICATION_RUN, QUALIFICATION, QUALIFICATION_CC)):
        return None
    if environment.get(QUALIFICATION) != "1":
        raise ValueError(f"missing or invalid {QUALIFICATION} marker")
    return Compiler(environment.get(QUALIFICATION_CC, ""),
                    environment.get("SDKROOT") if sys.platform == "darwin" else None,
                    environment.get("DEVELOPER_DIR") if sys.platform == "darwin" else None)


def qualification_environment(environment: Mapping[str, str]) -> dict[str, str]:
    """Carry the complete selection across filters without importing standalone host settings."""
    compiler = qualification_compiler(environment)
    if compiler is None:
        return {}
    settings = compiler.qualification_settings()
    if QUALIFICATION_RUN in environment:
        settings[QUALIFICATION_RUN] = environment[QUALIFICATION_RUN]
    return settings


def build_compiler(environment: Mapping[str, str]) -> Compiler:
    """Only a standalone build discovers the host compiler."""
    return qualification_compiler(environment) or host_compiler(environment)


class GroupIdentity:
    """The native checker's start-time operations, loaded before forking the admitted command."""

    def __init__(self, owners: Path) -> None:
        self.lib = ctypes.CDLL(str(owners / "identity.so"))
        self.lib.arta_slot_start.argtypes = [ctypes.c_int, ctypes.c_char_p]
        self.lib.arta_slot_record.argtypes = [ctypes.c_char_p]
        self.lib.arta_slot_reap.argtypes = [ctypes.c_char_p, ctypes.c_char_p]

    @classmethod
    def build(cls, owners: Path, *, compiler: Compiler | None = None) -> GroupIdentity:
        """Compile `slot_identity.c` into `owners/identity.so` inside a user-private directory."""
        if compiler is None:
            compiler = qualification_compiler(os.environ)
        private_directory(owners, "portable slot needs a private owner directory")
        pending = owners / "identity.new"
        environment = None if compiler is None else {**os.environ, **compiler.settings}
        subprocess.run(["cc" if compiler is None else compiler.path, "-std=c11", "-fPIC", "-shared", "-o", pending,
                        HERE.with_name("slot_identity.c")], env=environment, check=True, timeout=60)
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

    def kill_group(self, pid: int, expected: str) -> None:
        """Send SIGKILL once, with the native start-stamp check. The caller waits for exit."""
        error = self.lib.arta_slot_reap(str(pid).encode(), expected.encode())
        # macOS can return EPERM for an exited leader until its parent reaps it.
        if error != errno.EPERM:
            self.check(error)

    def reap_group(self, pid: int, expected: str) -> None:
        """SIGKILL group `pid` while its start stamp still matches `expected`, up to 10 s."""
        deadline = time.monotonic() + 10
        while self.start(pid) in (None, expected):
            self.kill_group(pid, expected)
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
        """End every group recorded among `owners` (`end_recorded_group`). Every record is tried, and
        the first failure is raised afterwards with the others as notes, so that one bad record does
        not leave the groups after it running."""
        failures: list[Exception] = []
        for record in owners.iterdir():
            if record.name.startswith(".pending-") or record.suffix == ".group":
                try:
                    end_recorded_group(record, self.reap_group)
                except Exception as error:
                    failures.append(error)
        if failures:
            first, *others = failures
            for other in others:
                first.add_note(f"also: {other}")
            raise first


def end_recorded_group(record: Path, reap: Callable[[int, str], None]) -> None:
    """End one group record in the native format: a `.pending-*` record, which never admitted its
    command, is removed; a published record's group is reaped by `reap`, then the record removed. A
    record already ended, by the keeper that started its group or by another recovery, is done."""
    if record.name.startswith(".pending-"):
        record.unlink(missing_ok=True)
        return
    try:
        pid, expected = read_group(record)
    except FileNotFoundError:
        return
    reap(pid, expected)
    record.unlink(missing_ok=True)


@contextmanager
def exclusive(lock: Path, timeout: float) -> Iterator[int]:
    """Acquire an exclusive `flock` on `lock`, polling up to `timeout` seconds, yielding its fd."""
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


def lead_session(parent: int, slot: tuple[PortableSlot, GroupIdentity] | None) -> dict[str, str]:
    """Become the leader of a new session. With a portable slot, record the new process group among
    the slot's owners, for its recovery to reap, before anything else can fail. Exit 1 at once if
    `parent` is no longer this process's parent: no one would stop the group. Return the command
    environment. Only installed gates convey membership in the environment."""
    os.setsid()
    if slot is not None:
        portable, identity = slot
        identity.record(portable.owners)
    if os.getppid() != parent:
        os._exit(1)
    return unslotted(os.environ) if slot is not None else os.environ.copy()


def run_while_owner_lives(slot: PortableSlot, identity: GroupIdentity, descriptor: int,
                          owner_pipe: int, command: Sequence[str]) -> int:
    """The guardian retains the build lock until the work ends, even if its caller is killed."""
    guardian = os.getpid()
    child = os.fork()
    if not child:
        try:
            os.close(owner_pipe)
            env = lead_session(guardian, (slot, identity))
            os.set_inheritable(descriptor, True)
            exec_command(command, {**env,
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
    """Run `command` in `slot` under a guardian process, recovering stale groups before/after."""
    compiler = qualification_compiler(os.environ)
    if slot.active():
        exec_command(command, unslotted(os.environ))  # discard a marker from an older portable gate
    if os.environ.get(SLOT, "").startswith("portable:"):
        raise ValueError("portable slot marker does not belong to this process group")
    with exclusive(slot.lock, timeout) as descriptor:
        groups = GroupIdentity.build(slot.owners, compiler=compiler)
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


# Supervised commands: a deadline, bounded pipes, and a process group that ends with its command.
#
# A supervisor (`Supervised`, `run_supervised`, `--within`) starts a keeper, this file run as
# `--keep`. In the caller's process group the keeper decides which portable slot it keeps
# (`slot_to_keep`), then leads a session of its own and forks the command, which leads a new session
# through `lead_session`. The keeper is the command's parent and outside its process group. It holds
# the command unreaped until the group has no live member, so that no other group can carry the
# number it signals. The supervisor holds the only write end of a lifeline pipe: its end of file (the
# supervisor's exit, death or stop) makes the keeper stop the group. The keeper reports on a status
# pipe (`StatusLine`), and its decisions are one pure function, `step`.

TERM_GRACE: Final = 10.0
# Seconds from SIGTERM to SIGKILL. Longer than the installed gate's own stop (SIGTERM to its slot,
# 5 s, SIGKILL) plus its keeper's 0.25 s poll, so that a supervised gate stops its slot before its
# shell is killed. That gate's keeper leads a session of its own; if the slot's processes outlive
# its SIGKILL, it waits for them up to 30 s more after this group has ended. Those are the gate's
# to stop, not this group's.
KILL_GRACE: Final = 5.0
SETTLE: Final = 10.0  # seconds a group may outlive its command before its members are stragglers
GROUP_POLL: Final = 0.05
RUNNING_POLL: Final = 1.0  # a backstop: SIGCHLD reports the command's exit at once
RECORD_REAP_SECONDS: Final = 5.0
CHUNK: Final = 64 * 1024
PROBLEM_LENGTH: Final = 2000  # characters, so that every status line fits a pipe's buffer at once
MOST_DESCRIBED: Final = 20
SIGNALS_THAT_STOP: Final = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)
# Python ignores these at start-up; `subprocess` restores them for a child, and so does the keeper.
RESTORED_SIGNALS: Final = tuple(getattr(signal, name) for name in ("SIGPIPE", "SIGXFZ", "SIGXFSZ")
                                if hasattr(signal, name))


@dataclass(frozen=True)
class Member:
    """A process listed in a process group: what it runs, and whether it is live. A zombie is not,
    nor is a process that has left the group; one that cannot be read counts as live."""
    pid: int
    command: str
    live: bool


LIBPROC: Final = "/usr/lib/libproc.dylib"
PROC_PGRP_ONLY: Final = 2  # <sys/proc_info.h>
PROC_PIDTBSDINFO: Final = 3
PROC_PIDPATHINFO_MAXSIZE: Final = 4096
SZOMB: Final = 5  # <sys/proc.h>
MOST_LISTED: Final = 1024


class BsdInfo(ctypes.Structure):
    """Darwin's `struct proc_bsdinfo` (<sys/proc_info.h>)."""
    _fields_ = ([(name, ctypes.c_uint32) for name in (
                    "flags", "status", "xstatus", "pid", "ppid", "uid", "gid", "ruid", "rgid",
                    "svuid", "svgid", "rfu")] +
                [("comm", ctypes.c_char * 16), ("name", ctypes.c_char * 32)] +
                [(name, ctypes.c_uint32) for name in ("nfiles", "pgid", "pjobc", "tdev", "tpgid")] +
                [("nice", ctypes.c_int32), ("start_sec", ctypes.c_uint64), ("start_usec", ctypes.c_uint64)])


def group_members(pgid: int) -> list[Member] | str:
    """Every process listed in group `pgid`, in order of pid, or why they cannot be listed (which
    must count as not empty). Through libproc on Darwin and /proc elsewhere, with
    engine/kernel/exec.c's reading of liveness (`none_live`); no subprocess, so no wait to bound."""
    try:
        return darwin_members(pgid) if sys.platform == "darwin" else proc_members(pgid)
    except (OSError, ValueError, IndexError) as error:
        return f"the group's processes cannot be listed: {error}"


@functools.cache
def darwin_libproc() -> ctypes.CDLL:
    libproc = ctypes.CDLL(LIBPROC, use_errno=True)
    libproc.proc_listpids.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_int]
    libproc.proc_pidinfo.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_uint64, ctypes.c_void_p,
                                     ctypes.c_int]
    libproc.proc_pidpath.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_uint32]
    return libproc


def darwin_members(pgid: int) -> list[Member]:
    libproc = darwin_libproc()
    pids = (ctypes.c_int * MOST_LISTED)()
    ctypes.set_errno(0)
    size = libproc.proc_listpids(PROC_PGRP_ONLY, pgid, pids, ctypes.sizeof(pids))
    if size < 0 or (size == 0 and ctypes.get_errno()):
        error = ctypes.get_errno() or errno.EIO
        raise OSError(error, f"proc_listpids: {os.strerror(error)}")
    if size >= ctypes.sizeof(pids):
        raise ValueError(f"more than {MOST_LISTED - 1} members")
    members = []
    for pid in sorted(pid for pid in pids[:size // ctypes.sizeof(ctypes.c_int)] if pid > 0):
        info = BsdInfo()
        ctypes.set_errno(0)
        read = libproc.proc_pidinfo(pid, PROC_PIDTBSDINFO, 0, ctypes.byref(info), ctypes.sizeof(info))
        if read <= 0 and ctypes.get_errno() == errno.ESRCH:
            live = False  # a zombie, or exited since the listing
        elif read != ctypes.sizeof(info):
            live = True
        else:
            live = info.pgid == pgid and info.status != SZOMB
        path = ctypes.create_string_buffer(PROC_PIDPATHINFO_MAXSIZE)
        length = libproc.proc_pidpath(pid, path, ctypes.sizeof(path))
        command = os.fsdecode(path.value) if length > 0 else "unreadable" if live else "exited"
        members.append(Member(pid, command, live))
    return members


def proc_members(pgid: int) -> list[Member]:
    members = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            try:
                line = (entry / "stat").read_bytes()
            except PermissionError:
                # getpgid does not need to read this process's private /proc files.
                if os.getpgid(int(entry.name)) == pgid:
                    members.append(Member(int(entry.name), "unreadable", True))
                continue
            state, _, group = line[line.rindex(b")") + 2:].split()[:3]
            if int(group) != pgid:
                continue
            try:
                command = (entry / "cmdline").read_bytes().replace(b"\0", b" ").strip()
            except PermissionError:
                command = b"unreadable"
        except (FileNotFoundError, ProcessLookupError):
            continue  # it exited while the walk read it
        live = state not in (b"Z", b"X")
        members.append(Member(int(entry.name), os.fsdecode(command) or "exited", live))
    return sorted(members, key=lambda member: member.pid)


def describe(members: Sequence[Member]) -> str:
    shown = ", ".join(f"pid {member.pid} ({member.command})" for member in members[:MOST_DESCRIBED])
    hidden = len(members) - MOST_DESCRIBED
    return shown + (f", and {hidden} more" if hidden > 0 else "") if members else "none"


def describe_members(pgid: int) -> str:
    """The group's live members for a report, or why they cannot be listed."""
    members = group_members(pgid)
    return members if isinstance(members, str) else describe([m for m in members if m.live])


class StoppableGroup(Protocol):
    @property
    def pid(self) -> int: ...

    def signal(self, signum: int) -> None: ...  # nothing if the group is gone or no longer this one

    def empty(self) -> bool: ...


@dataclass(frozen=True)
class StopOutcome:
    description: str  # what happened, for a log line
    problems: tuple[str, ...]  # nonempty when members outlived SIGKILL's grace


def signal_until_empty(group: StoppableGroup, signum: int, seconds: float) -> bool:
    """Give TERM one delivery. During the KILL grace, reach children forked during a broadcast."""
    deadline = time.monotonic() + seconds
    group.signal(signum)
    while not group.empty():
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        time.sleep(min(GROUP_POLL, remaining))
        if signum == signal.SIGKILL and time.monotonic() < deadline:
            group.signal(signum)
    return True


def stop_group(group: StoppableGroup, term_grace: float, kill_grace: float) -> StopOutcome:
    """The one stop policy: SIGTERM, up to `term_grace` seconds for the group to empty, then SIGKILL
    and up to `kill_grace`. Members that outlive both are a problem; it never waits longer."""
    started = time.monotonic()
    if group.empty():
        return StopOutcome("not running", ())
    if signal_until_empty(group, signal.SIGTERM, term_grace):
        return StopOutcome(f"stopped by SIGTERM in {time.monotonic() - started:.1f} s", ())
    if signal_until_empty(group, signal.SIGKILL, kill_grace):
        return StopOutcome(f"killed after SIGTERM's {term_grace:g} s", ())
    return StopOutcome("still running", (
        f"process group {group.pid} still has members after SIGTERM, {term_grace:g} s, SIGKILL and "
        f"{kill_grace:g} s: {describe_members(group.pid)}",))


@dataclass(frozen=True)
class PinnedGroup:
    """The group led by the keeper's command, which the keeper holds unreaped. Its number is
    signaled directly: no other group can carry it meanwhile, and before the command has led the
    group the signal finds nothing."""
    pid: int

    def signal(self, signum: int) -> None:
        try:
            os.killpg(self.pid, signum)
        except (ProcessLookupError, PermissionError):
            pass  # no group yet, or only zombies (EPERM on Darwin): the listings decide

    def empty(self) -> bool:
        """One listing shows no live member."""
        members = group_members(self.pid)
        return not isinstance(members, str) and not any(member.live for member in members)


def group_remains(pgid: int) -> list[Member] | str | None:
    """None when the group has ended: a listing shows no live member, the group is sent SIGKILL, and
    a second listing shows none either. Otherwise its live members, or why they cannot be listed.
    This is engine/kernel/exec.c's rule (`zombie_group`): after a listing with no live member, only
    a process joining the group from elsewhere in its session can make it live again, and the
    SIGKILL reaches one that joined before the second listing, which shows it. Only listings
    decide: SIGKILL to a group of zombies succeeds on Linux and fails with EPERM on Darwin. Unlike
    exec.c, which judges by kill's result, a member reaped or gone between the two listings is no
    reason to doubt: each member's liveness is read."""
    return confirmed_members(pgid, lambda: PinnedGroup(pgid).signal(signal.SIGKILL))


def confirmed_members(pgid: int, before_second: Callable[[], None] | None = None) -> list[Member] | str | None:
    """Require two empty observations. A recorded group only permits inspection."""
    for observation in range(2):
        if observation and before_second is not None:
            before_second()
        members = group_members(pgid)
        if isinstance(members, str):
            return members
        live = [member for member in members if member.live]
        if live:
            return live
    return None


def described(remains: list[Member] | str) -> str:
    return remains if isinstance(remains, str) else describe(remains)


class DarwinSiginfo(ctypes.Structure):
    """Darwin's `siginfo_t` (<sys/signal.h>)."""
    _fields_ = [("signo", ctypes.c_int), ("errno", ctypes.c_int), ("code", ctypes.c_int),
                ("pid", ctypes.c_int), ("uid", ctypes.c_uint32), ("status", ctypes.c_int),
                ("addr", ctypes.c_void_p), ("value", ctypes.c_void_p), ("band", ctypes.c_long),
                ("pad", ctypes.c_ulong * 7)]


DARWIN_P_PID: Final = 1  # <sys/wait.h>
DARWIN_WAIT_OPTIONS: Final = 0x04 | 0x01 | 0x20  # WEXITED | WNOHANG | WNOWAIT
CLD_KILLED: Final = 2  # <sys/signal.h>, the same on Linux
CLD_DUMPED: Final = 3


@functools.cache
def darwin_libc() -> ctypes.CDLL:
    libc = ctypes.CDLL(None, use_errno=True)
    libc.waitid.argtypes = [ctypes.c_int, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_int]
    return libc


def command_exit(pid: int) -> int | None:
    """Child `pid`'s return code once it has exited (negative for a signal, as `Popen` gives it),
    leaving it unreaped; None while it runs. On Darwin through libc, since Python has `os.waitid`
    there only from 3.13 and the scripts support 3.11."""
    if sys.platform == "darwin":
        info = DarwinSiginfo()
        if darwin_libc().waitid(DARWIN_P_PID, pid, ctypes.byref(info), DARWIN_WAIT_OPTIONS):
            error = ctypes.get_errno()
            raise OSError(error, f"waitid: {os.strerror(error)}")
        if info.pid == 0:
            return None
        code, status = int(info.code), int(info.status)
    else:
        result = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
        if result is None:
            return None
        code, status = result.si_code, result.si_status
    return -status if code in (CLD_KILLED, CLD_DUMPED) else status


def wait_for_exit(pid: int, seconds: float) -> None:
    """Until child `pid` has exited, up to `seconds`; at once if it is not this process's child."""
    deadline = time.monotonic() + seconds
    try:
        while command_exit(pid) is None and time.monotonic() < deadline:
            time.sleep(GROUP_POLL)
    except ChildProcessError:
        return


@dataclass(frozen=True)
class RecordedGroups:
    """The launcher's record-directory variable and its installation, which scopes crash recovery."""
    variable: str
    reaper: Path  # registrar installation path, used to namespace records

    def __post_init__(self) -> None:
        if not self.variable or "=" in self.variable or "\0" in self.variable:
            raise ValueError(f"invalid environment variable name {self.variable!r}")
        if not self.reaper.is_absolute():
            raise ValueError(f"the registrar path must be absolute: {self.reaper}")

    def parent(self, temporary: Path) -> Path:
        """Only this checkout and registrar share recovery. Never consume a previous format's records."""
        namespace = hashlib.sha256(os.fsencode(HERE) + b"\0" + os.fsencode(self.reaper)
                                   + b"\0" + os.fsencode(self.variable)).hexdigest()[:24]
        return temporary / f"recorded-groups-{os.getuid()}-{namespace}"


def open_recorded_groups(parent: Path) -> tuple[Path, int, int]:
    """Publish a locked directory and the FIFO whose last writer owns all its checker sessions."""
    private_directory(parent, "recorded groups need a private directory")
    directory = Path(tempfile.mkdtemp(dir=parent, prefix=".new-"))
    with ExitStack() as descriptors:
        try:
            lock = os.open(directory, os.O_RDONLY)
            descriptors.callback(os.close, lock)
            fcntl.flock(lock, fcntl.LOCK_EX)
            directory = directory.rename(parent / f"keeper-{os.getpid()}-{directory.name.removeprefix('.new-')}")
            fifo = directory / ".owner"
            os.mkfifo(fifo, 0o600)
            # Open the reader first so the write-only open succeeds on both Darwin and Linux.
            with os.fdopen(os.open(fifo, os.O_RDONLY | os.O_NONBLOCK), "rb"):
                writer = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
                descriptors.callback(os.close, writer)
        except BaseException:
            (directory / ".owner").unlink(missing_ok=True)
            directory.rmdir()
            raise
        descriptors.pop_all()
        return directory, lock, writer


def live_checkers(record: Path) -> str | None:
    """The live members of this recorded group, or why emptiness could not be confirmed.
    A record authorizes observation only. The witness in the original session owns every signal."""
    pid, _ = read_group(record)
    try:
        os.killpg(pid, 0)
    except ProcessLookupError:
        return None
    except PermissionError:
        pass  # Darwin can report EPERM for zombies.
    live = confirmed_members(pid)
    return described(live) if live is not None else None


def end_recorded_groups(directory: Path, owner: int | None, deadline: float) -> list[str]:
    """Retire one run, release all of its checker witnesses together, and verify every record
    against one deadline. When recovering a dead keeper, its writer has already closed."""
    retired = directory if directory.name.endswith(".closed") else directory.with_name(directory.name + ".closed")
    problems: list[str] = []
    pending: list[Path] = []
    try:
        if retired != directory:
            directory.rename(retired)
        for record in retired.iterdir():
            if time.monotonic() >= deadline:
                problems.append(f"checker record inspection exceeded its deadline in {retired}")
                break
            if record.name == ".owner":
                continue
            if record.name.startswith(".pending-"):
                record.unlink(missing_ok=True)
                continue
            try:
                live = live_checkers(record)
                if live is None:
                    record.unlink(missing_ok=True)
                elif owner is None:
                    problems.append(f"could not confirm the end of checker group {record.stem}: {live}")
                else:
                    pending.append(record)
                    problems.append(f"checker group {record.stem} after the command exited: {live}")
            except FileNotFoundError:
                continue  # its witness confirmed the group gone
            except (OSError, ValueError) as error:
                problems.append(f"recorded group {record}: {error}")
    finally:
        if owner is not None:
            os.close(owner)
    # EOF wakes every witness, including one that has not yet reached its first read. Only inspect
    # the evidence here. A forged or stale record cannot cause any signal to its numeric group.
    while pending:
        remaining: list[Path] = []
        for record in pending:
            try:
                live = live_checkers(record)
                if live is None:
                    record.unlink(missing_ok=True)
                else:
                    remaining.append(record)
            except FileNotFoundError:
                continue
            except (OSError, ValueError) as error:
                problems.append(f"recorded group {record}: {error}")
            if time.monotonic() >= deadline:
                problems.append(f"checker record inspection exceeded its deadline in {retired}")
                return problems
        pending = remaining
        if pending:
            time.sleep(max(0.0, min(GROUP_POLL, deadline - time.monotonic())))
    if not any(record.name != ".owner" for record in retired.iterdir()):
        (retired / ".owner").unlink(missing_ok=True)
        retired.rmdir()
    return problems


def names(path: Path, descriptor: int) -> bool:
    """Whether `path` reaches the file open as `descriptor`."""
    try:
        return os.path.samestat(path.lstat(), os.fstat(descriptor))
    except FileNotFoundError:
        return False


def sweep_recorded_groups(parent: Path, deadline: float) -> list[str]:
    """End the recorded groups of keepers that died before ending them: every directory under
    `parent` that no live keeper locks."""
    problems = []
    for directory in parent.iterdir():
        if time.monotonic() >= deadline:
            problems.append(f"previous checker record inspection exceeded its deadline in {parent}")
            break
        try:
            # Old keepers created the FIFO after taking the directory lock and before renaming.
            # An empty staging directory can still be a creator's between mkdir and flock.
            if directory.name.startswith(".new-") and not (directory / ".owner").is_fifo():
                continue
            lock = os.open(directory, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        except FileNotFoundError:
            continue  # its keeper ended it meanwhile
        except OSError as error:
            problems.append(f"recorded groups in {directory}: {error}")
            continue
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            # Whoever ends a directory holds its lock until it is gone or retired under another
            # name: one that the listing named and that name no longer reaches was ended meanwhile.
            if names(directory, lock):
                problems += end_recorded_groups(directory, None, deadline)
        except BlockingIOError:
            continue  # a live keeper's
        except OSError as error:
            problems.append(f"recorded groups in {directory}: {error}")
        finally:
            os.close(lock)
    return problems


def slot_to_keep() -> tuple[PortableSlot, GroupIdentity] | None:
    """In the caller's process group: the portable slot that a new session of this process keeps."""
    provider = select_provider()
    if isinstance(provider, PortableSlot) and provider.active():
        return provider, GroupIdentity(provider.owners)
    return None


# The status pipe, keeper to supervisor. Its language, whose text fields are JSON strings, so that
# no text can break a line:
#   status  = [ expired ] { previous } failed | started outcome
#   expired = "expired" LF                           (keeper observed its deadline)
#   failed  = "failed" SP errno SP json-text LF       (could not start, or stopped while starting)
#   started = "started" SP pid LF
#   outcome = { problem | expired } [ exited { problem | expired } ] { previous } "done" LF
#   exited  = "exited" SP returncode LF               (Popen's: negative for a signal)
#   problem = "problem" SP json-text LF
#   previous = "previous" SP json-text LF             (diagnostic from an earlier run)
# `exited` is missing only when the command's exit was never seen (it outlived SIGKILL). What goes
# wrong before `started` is reported after it, or in the text of `failed`.


@dataclass(frozen=True)
class Started:
    pid: int


@dataclass(frozen=True)
class Failed:
    error: int
    text: str


@dataclass(frozen=True)
class Exited:
    returncode: int


@dataclass(frozen=True)
class Problem:
    text: str


@dataclass(frozen=True)
class PreviousRun:
    text: str


@dataclass(frozen=True)
class Done:
    pass


@dataclass(frozen=True)
class Expired:
    """The keeper did not observe the command finish by the run deadline."""


StatusLine = Started | Failed | Exited | Problem | PreviousRun | Done | Expired
STATUS_FORMS: Final = re.compile(
    r"started (?P<pid>[1-9][0-9]{0,9})|exited (?P<returncode>-?[0-9]{1,10})"
    r'|failed (?P<error>[0-9]{1,5}) (?P<failure>".*")|problem (?P<problem>".*")|previous (?P<previous>".*")'
    r'|(?P<done>done)|(?P<expired>expired)')


def format_status(line: StatusLine) -> bytes:
    match line:
        case Started(pid):
            text = f"started {pid}"
        case Failed(error, why):
            text = f"failed {error} {json.dumps(why)}"
        case Exited(returncode):
            text = f"exited {returncode}"
        case Problem(why):
            text = f"problem {json.dumps(why[:PROBLEM_LENGTH])}"
        case PreviousRun(why):
            text = f"previous {json.dumps(why[:PROBLEM_LENGTH])}"
        case Done():
            text = "done"
        case Expired():
            text = "expired"
        case _:
            assert_never(line)
    return f"{text}\n".encode("ascii")


def parse_status(line: bytes) -> StatusLine:
    """The one reader of a status line: the whole line, or `ValueError`."""
    form = STATUS_FORMS.fullmatch(line.removesuffix(b"\n").decode("ascii")) if (
        line.endswith(b"\n") and line.isascii()) else None
    if form is None:
        raise ValueError(f"malformed status line {line!r}")
    if form["pid"]:
        pid = int(form["pid"])
        if pid > 2**31 - 1:
            raise ValueError(f"invalid pid in status line {line!r}")
        return Started(pid)
    if form["returncode"]:
        return Exited(int(form["returncode"]))
    if form["done"]:
        return Done()
    if form["expired"]:
        return Expired()
    text = json.loads(form["failure"] or form["problem"] or form["previous"])
    if not isinstance(text, str):
        raise ValueError(f"expected a JSON string in status line {line!r}")
    if form["failure"]:
        return Failed(int(form["error"]), text)
    return PreviousRun(text) if form["previous"] else Problem(text)


# The keeper's states, events and actions, all closed sets.


@dataclass(frozen=True)
class Starting:
    """The command child is forked; it has neither exec'd nor failed to."""
    child: int


@dataclass(frozen=True)
class Running:
    pid: int


@dataclass(frozen=True)
class Settling:
    """The command has exited. Its group and captured writers may settle until `until`."""
    pid: int
    until: float


@dataclass(frozen=True)
class Stopping:
    """The group has been stopped; the command's exit is reported if it is seen."""
    pid: int


@dataclass(frozen=True)
class Ended:
    """`done` written."""


@dataclass(frozen=True)
class NotRun:
    """`failed` written."""


KeeperState = Starting | Running | Settling | Stopping | Ended | NotRun


@dataclass(frozen=True)
class ExecSucceeded:
    pass


@dataclass(frozen=True)
class ExecFailed:
    error: int
    text: str


@dataclass(frozen=True)
class CommandExited:
    returncode: int
    at: float


@dataclass(frozen=True)
class StopRequested:
    """The lifeline's end of file, SIGTERM, SIGINT or SIGHUP, or a status write that failed."""


@dataclass(frozen=True)
class Tick:
    """No other event by `now`. While settling, `settled` certifies both an empty group and
    the last writer closed on each captured pipe. In other states it is False."""
    now: float
    settled: bool


KeeperEvent = ExecSucceeded | ExecFailed | CommandExited | StopRequested | Tick


@dataclass(frozen=True)
class Report:
    line: StatusLine


@dataclass(frozen=True)
class Detach:
    """Point the keeper's stdin, stdout and stderr at /dev/null, so that the command's pipes reach
    end of file when its group's processes have closed them."""


@dataclass(frozen=True)
class KillChild:
    """SIGKILL the command child and any group it leads, and wait for it to exit."""
    child: int


@dataclass(frozen=True)
class ReportStragglers:
    """Report the group's live members, if any, as left running after the command exited."""
    pid: int


@dataclass(frozen=True)
class StopGroup:
    pid: int


@dataclass(frozen=True)
class Finish:
    """Confirm the group empty (`group_remains`), end its slot record, reap the command, end the
    recorded groups, and write `last` with what could not be done."""
    pid: int
    last: Done | Failed


Action = Report | Detach | KillChild | ReportStragglers | StopGroup | Finish
CANCELLED: Final = "stopped before the command started"


def step(state: KeeperState, event: KeeperEvent, settle: float) -> tuple[KeeperState, tuple[Action, ...]]:
    """The keeper's decisions: what `event` does in `state`, and the actions it takes."""
    match state:
        case Starting(child):
            match event:
                case ExecSucceeded():
                    return Running(child), (Report(Started(child)), Detach())
                case ExecFailed(error, text):
                    return NotRun(), (Finish(child, Failed(error, text)),)
                case StopRequested():
                    return NotRun(), (KillChild(child), Finish(child, Failed(errno.ECANCELED, CANCELLED)))
                case CommandExited() | Tick():
                    return state, ()  # the error pipe decides how the start ended
                case _:
                    assert_never(event)
        case Running(pid):
            match event:
                case CommandExited(returncode, at):
                    return Settling(pid, at + settle), (Report(Exited(returncode)),)
                case StopRequested():
                    return Stopping(pid), (StopGroup(pid),)
                case ExecSucceeded() | ExecFailed() | Tick():
                    return state, ()
                case _:
                    assert_never(event)
        case Settling(pid, until):
            stragglers = (ReportStragglers(pid), StopGroup(pid), Finish(pid, Done()))
            match event:
                case Tick(_, True):
                    return Ended(), (Finish(pid, Done()),)
                case Tick(now, False) if now >= until:
                    return Ended(), stragglers
                case StopRequested():
                    return Ended(), stragglers
                case Tick() | ExecSucceeded() | ExecFailed() | CommandExited():
                    return state, ()
                case _:
                    assert_never(event)
        case Stopping(pid):
            match event:
                case CommandExited(returncode, _):
                    return Ended(), (Report(Exited(returncode)), Finish(pid, Done()))
                case Tick():
                    return Ended(), (Finish(pid, Done()),)  # its exit was not seen
                case StopRequested() | ExecSucceeded() | ExecFailed():
                    return state, ()
                case _:
                    assert_never(event)
        case Ended() | NotRun():
            return state, ()
        case _:
            assert_never(state)


@dataclass(frozen=True)
class KeepRequest:
    """What a supervisor tells its keeper, as the keeper's command line (`--keep`)."""
    lifeline: int
    status: int
    term_grace: float
    settle: float
    deadline: float
    recorded_groups: RecordedGroups | None
    command: tuple[str, ...]
    output_readers: tuple[int, ...] = ()

    def arguments(self) -> list[str]:
        recorded = ([] if self.recorded_groups is None else
                    ["--recorded-groups", self.recorded_groups.variable, str(self.recorded_groups.reaper)])
        outputs = [arg for fd in self.output_readers for arg in ("--output-pipe", str(fd))]
        return ["--keep", str(self.lifeline), str(self.status), repr(self.term_grace), repr(self.settle),
                repr(self.deadline), *recorded, *outputs, "--", *self.command]

    @classmethod
    def parse(cls, arguments: Sequence[str]) -> KeepRequest:
        if len(arguments) < 8 or arguments[0] != "--keep":
            raise ValueError("usage: --keep LIFELINE STATUS TERM_GRACE SETTLE DEADLINE "
                             "[--recorded-groups VARIABLE REGISTRAR] [--output-pipe FD]... -- COMMAND...")
        lifeline, status = (descriptor_number(text) for text in arguments[1:3])
        term_grace, settle, deadline = (seconds(text) for text in arguments[3:6])
        rest = arguments[6:]
        recorded = None
        if rest[0] == "--recorded-groups" and len(rest) >= 3:
            recorded, rest = RecordedGroups(rest[1], Path(rest[2])), rest[3:]
        outputs: list[int] = []
        while len(rest) >= 2 and rest[0] == "--output-pipe":
            reader = descriptor_number(rest[1])
            if len(outputs) == 2 or reader in (lifeline, status, *outputs):
                raise ValueError("expected distinct descriptors for the captured pipes")
            outputs.append(reader)
            rest = rest[2:]
        if len(rest) < 2 or rest[0] != "--":
            raise ValueError("expected -- and a command")
        return cls(lifeline, status, term_grace, settle, deadline, recorded, tuple(rest[1:]), tuple(outputs))


def descriptor_number(text: str) -> int:
    if not text.isdecimal() or not 2 < int(text) < 2**31:
        raise ValueError(f"invalid descriptor {text!r}")
    return int(text)


def seconds(text: str) -> float:
    try:
        value = float(text)
    except ValueError:
        raise ValueError(f"invalid number of seconds {text!r}") from None
    if not math.isfinite(value) or value < 0:
        raise ValueError(f"invalid number of seconds {text!r}")
    return value


def error_number(error: BaseException) -> int:
    return error.errno if isinstance(error, OSError) and error.errno else errno.EIO


def write_all(fd: int, data: bytes) -> None:
    view = memoryview(data)
    while view:
        view = view[os.write(fd, view):]


def read_available(fd: int) -> bytes | None:
    """What a non-blocking descriptor holds now: b"" at end of file, None if nothing yet."""
    try:
        return os.read(fd, CHUNK)
    except BlockingIOError:
        return None


def ready_descriptors(reading: Sequence[int], writing: Sequence[int],
                      timeout: float | None) -> tuple[set[int], set[int]]:
    """Which of the descriptors can be read and written, waiting up to `timeout` seconds."""
    with selectors.DefaultSelector() as selector:
        for fd in reading:
            selector.register(fd, selectors.EVENT_READ)
        for fd in writing:
            selector.register(fd, selectors.EVENT_WRITE)
        ready = selector.select(timeout)
    return ({key.fd for key, mask in ready if mask & selectors.EVENT_READ},
            {key.fd for key, mask in ready if mask & selectors.EVENT_WRITE})


def writers_closed(readers: Sequence[int]) -> bool:
    """POLLHUP observes the last writer's close even with unread bytes, without consuming them.
    Darwin requires POLLIN in the requested events to return POLLHUP on an anonymous pipe."""
    if not readers:
        return True
    poller = select.poll()
    for fd in readers:
        poller.register(fd, select.POLLIN)
    return sum(bool(events & select.POLLHUP) for _, events in poller.poll(0)) == len(readers)


def detach_from_pipes() -> None:
    null = os.open(os.devnull, os.O_RDWR)
    for fd in (0, 1, 2):
        os.dup2(null, fd)
    if null > 2:
        os.close(null)


def kill_unstarted(child: int) -> None:
    for kill in (os.kill, os.killpg):
        try:
            kill(child, signal.SIGKILL)  # I1: the child is unreaped, so its number is still its own
        except (ProcessLookupError, PermissionError):
            pass
    wait_for_exit(child, KILL_GRACE)


def nothing_to_reap(pid: int, stamp: str) -> None:
    """The keeper ends its own slot record only after `group_remains` has found the group empty."""


class Keeper:
    """The `--keep` process: it performs `step`'s actions and turns what it observes into events. It
    owns the descriptors and flags below; the command child closes them before it execs."""

    def __init__(self, request: KeepRequest, slot: tuple[PortableSlot, GroupIdentity] | None) -> None:
        self.request = request
        self.slot = slot
        self.keeper = os.getpid()
        self.lifeline: int | None = request.lifeline
        self.writable = True
        self.started = False
        self.finished = False
        self.expired = False
        self.records_writer: int | None = None
        self.wake = self.wake_writer = self.errors = self.records_lock = -1
        self.error_text = b""
        self.records: Path | None = None
        self.sweep_problems: list[str] = []
        self.dispositions: dict[int, object] = {}
        self.output_readers = list(request.output_readers)

    def start(self) -> int:
        """Catch the signals that stop the group, make the recorded-groups directory, and fork the
        command child; return its pid."""
        self.wake, self.wake_writer = os.pipe()
        os.set_blocking(self.wake, False)
        os.set_blocking(self.wake_writer, False)
        signal.set_wakeup_fd(self.wake_writer, warn_on_full_buffer=False)
        for signum in (signal.SIGCHLD, *SIGNALS_THAT_STOP):
            disposition = signal.getsignal(signum)
            if signum == signal.SIGCHLD or disposition is not signal.SIG_IGN:
                self.dispositions[signum] = disposition
                signal.signal(signum, lambda number, frame: None)  # the wakeup descriptor reports it
        if self.request.recorded_groups is not None:
            parent = self.request.recorded_groups.parent(Path(tempfile.gettempdir()))
            self.records, self.records_lock, self.records_writer = open_recorded_groups(parent)
            self.sweep_problems = sweep_recorded_groups(parent, min(self.request.deadline,
                                                                     time.monotonic() + RECORD_REAP_SECONDS))
        os.set_blocking(self.request.lifeline, False)
        ready, _ = ready_descriptors([self.request.lifeline, self.wake], [], 0)
        owner_gone = self.request.lifeline in ready and self.owner_gone()
        stop_signal = self.wake in ready and any(
            signum in SIGNALS_THAT_STOP for signum in read_available(self.wake) or b"")
        if self.expire_if_due() or owner_gone or stop_signal:
            raise OSError(errno.ECANCELED, CANCELLED)
        self.errors, error_writer = os.pipe()
        child = os.fork()
        if not child:
            self.become_command(error_writer)
        os.close(error_writer)
        return child

    def become_command(self, error_writer: int) -> NoReturn:
        stage = "cannot start the command's session"
        try:
            signal.set_wakeup_fd(-1)
            for signum, disposition in self.dispositions.items():
                signal.signal(signum, signal.SIG_IGN if disposition is signal.SIG_IGN else signal.SIG_DFL)
            for signum in RESTORED_SIGNALS:
                signal.signal(signum, signal.SIG_DFL)
            for fd in (self.wake, self.wake_writer, self.lifeline, self.request.status, self.errors,
                       self.records_lock, self.records_writer, *self.output_readers):
                if fd is not None and fd >= 0:
                    os.close(fd)
            env = lead_session(self.keeper, self.slot)
            if self.records is not None and self.request.recorded_groups is not None:
                env[self.request.recorded_groups.variable] = str(self.records)
            stage = f"cannot run {shlex.quote(self.request.command[0])}"
            exec_command(self.request.command, env)
        except BaseException as error:
            why = error.strerror if isinstance(error, OSError) and error.strerror else str(error)
            try:
                report = f"{error_number(error)} {json.dumps(f'{stage}: {why}')}"
                write_all(error_writer, report.encode("ascii"))
            finally:
                os._exit(127)

    def run(self, child: int) -> None:
        state: KeeperState = Starting(child)
        events: deque[KeeperEvent] = deque()
        while not isinstance(state, (Ended, NotRun)):
            if not events:
                events.extend(self.observe(state))
            state, actions = step(state, events.popleft(), self.request.settle)
            for action in actions:
                events.extend(self.perform(action))

    def observe(self, state: KeeperState) -> list[KeeperEvent]:
        events = self.poll(state)
        # A wakeup, exit or listing can be delivered late. Classify every observation here,
        # including one that appears to finish the run. Stopping still consumes its exit event.
        return [StopRequested(), *events] if self.expire_if_due() else events

    def expire_if_due(self) -> bool:
        """Report the run's deadline once, before accepting any further progress."""
        if self.expired or time.monotonic() < self.request.deadline:
            return False
        self.expired = True
        self.write(Expired())
        return True

    def owner_gone(self) -> bool:
        """EOF stops the run. Before EOF the caller may release each captured read end once,
        by its one-byte index, so that the keeper's observer does not suppress SIGPIPE."""
        assert self.lifeline is not None
        while (released := read_available(self.lifeline)) is not None:
            if not released:
                os.close(self.lifeline)
                self.lifeline = None
                return True
            if len(set(released)) != len(released) or any(i >= len(self.request.output_readers)
                    or self.request.output_readers[i] not in self.output_readers for i in released):
                raise ValueError("invalid output release on the keeper lifeline")
            for index in released:
                fd = self.request.output_readers[index]
                self.output_readers.remove(fd)
                os.close(fd)
        return False

    def poll(self, state: KeeperState) -> list[KeeperEvent]:
        until = self.request.deadline
        now = time.monotonic()
        match state:
            case Starting():
                pass
            case Running():
                until = min(until, now + RUNNING_POLL)
            case Settling(pid, settle_until):
                if PinnedGroup(pid).empty() and writers_closed(self.output_readers):
                    return [Tick(time.monotonic(), True)]
                until = min(until, settle_until, now + GROUP_POLL)
            case Stopping():
                # On Darwin the group can look empty before waitid sees the leader's exit.
                # Allow one group poll for SIGCHLD, within the run deadline.
                until = min(until, now + GROUP_POLL)
            case Ended() | NotRun():
                until = now
            case _:
                assert_never(state)
        reading = [fd for fd in (self.wake, self.lifeline, self.errors) if fd is not None and fd >= 0]
        ready, _ = ready_descriptors(reading, [], max(0.0, until - time.monotonic()))
        events: list[KeeperEvent] = []
        stop = False
        if self.wake in ready:
            stop = any(number in SIGNALS_THAT_STOP for number in read_available(self.wake) or b"")
        if self.lifeline is not None and self.lifeline in ready:
            stop = self.owner_gone() or stop
        if self.errors >= 0 and self.errors in ready:
            chunk = os.read(self.errors, CHUNK)
            self.error_text += chunk
            if not chunk:
                os.close(self.errors)
                self.errors = -1
                events.append(self.start_outcome())
        if isinstance(state, (Running, Stopping)):
            returncode = command_exit(state.pid)
            if returncode is not None:
                events.append(CommandExited(returncode, time.monotonic()))
        if stop:
            events.append(StopRequested())
        if not events:
            events.append(Tick(time.monotonic(), False))
        return events

    def start_outcome(self) -> ExecSucceeded | ExecFailed:
        """The error pipe has reached end of file: empty, the command child exec'd (or died first)."""
        if not self.error_text:
            return ExecSucceeded()
        number, _, text = self.error_text.partition(b" ")
        try:
            why = json.loads(text)
            if number.isdigit() and isinstance(why, str):
                return ExecFailed(int(number), why)
        except ValueError:
            pass
        return ExecFailed(errno.EIO, f"the command child reported {self.error_text!r}")

    def perform(self, action: Action) -> list[KeeperEvent]:
        """Do `action`; return the events it caused (a failed status write is a stop request)."""
        match action:
            case Report(line):
                events = self.write(line)
                if isinstance(line, Started):
                    self.started = True
                return events
            case Detach():
                detach_from_pipes()
                return []
            case KillChild(child):
                kill_unstarted(child)
                return []
            case ReportStragglers(pid):
                members = group_members(pid)
                if isinstance(members, str):
                    return self.write(Problem(f"after the command exited: {members}"))
                live = [member for member in members if member.live]
                if not live:
                    return []
                return self.write(Problem(
                    f"left processes running after the command exited: {describe(live)}"))
            case StopGroup(pid):
                outcome = stop_group(PinnedGroup(pid), self.request.term_grace, KILL_GRACE)
                return [event for problem in outcome.problems for event in self.write(Problem(problem))]
            case Finish(pid, last):
                problems = self.finish(pid)
                self.expire_if_due()  # verification is part of completion, including the recorded groups
                if isinstance(last, Failed):
                    return self.write(Failed(last.error, "; ".join([last.text, *problems])))
                events = [event for problem in problems for event in self.write(Problem(problem))]
                return events + self.write(last)
            case _:
                assert_never(action)

    def write(self, line: StatusLine) -> list[KeeperEvent]:
        if not self.writable:
            return []
        try:
            # A caller may read the command's output before collecting status. Send sweep
            # diagnostics after cleanup, when even a full status pipe cannot delay the command.
            if isinstance(line, (Done, Failed)) and self.sweep_problems:
                if isinstance(line, Failed):
                    detach_from_pipes()  # no Started/Detach on a failed exec
                for problem in self.sweep_problems:
                    write_all(self.request.status, format_status(PreviousRun(problem)))
            write_all(self.request.status, format_status(line))
        except OSError:
            self.writable = False  # the supervisor is gone
            return [StopRequested()]
        return []

    def finish(self, pid: int) -> list[str]:
        """After the group was stopped or emptied: I3, then the slot record, the command's reaping
        and the recorded groups (I4, I5). Returns what could not be done."""
        if self.finished:
            return []
        self.finished = True
        problems = []
        remains = group_remains(pid)
        if remains is not None:
            problems.append(f"left processes running: {described(remains)}")
            signal_until_empty(PinnedGroup(pid), signal.SIGKILL, KILL_GRACE)
            remains = group_remains(pid)
        try:
            if remains is not None:
                problems.append(f"process group {pid} still has members after SIGKILL "
                                f"({described(remains)}); its slot record is kept for the slot's recovery")
            elif self.slot is not None:
                end_recorded_group(self.slot[0].owners / f"{pid}.group", nothing_to_reap)
        except (OSError, ValueError) as error:
            problems.append(f"the slot record of group {pid}: {error}")
        try:
            os.waitpid(pid, os.WNOHANG)  # at once: the slot's recovery waits for this number to go
        except ChildProcessError:
            pass
        if self.records is not None and self.request.recorded_groups is not None:
            try:
                problems += end_recorded_groups(self.records, self.records_writer,
                                                time.monotonic() + RECORD_REAP_SECONDS)
            except OSError as error:
                problems.append(f"recorded groups in {self.records}: {error}")
        if self.started and not writers_closed(self.output_readers):
            problems.append("a process outside the command's group still holds its output")
        return problems

    def abort(self, child: int, error: BaseException) -> None:
        """An unexpected error in the loop: the group is still stopped and finished, and the error
        reported."""
        problems = [f"keeper error: {error!r}"]
        try:
            command_exit(child)  # waitid(WNOWAIT) still recognizes our child until it is reaped
        except ChildProcessError:
            pass  # an exception after finish's waitpid cannot authorize another signal
        else:
            if self.started:
                outcome = stop_group(PinnedGroup(child), self.request.term_grace, KILL_GRACE)
                problems.extend(outcome.problems)
            else:
                kill_unstarted(child)
            problems.extend(self.finish(child))
        if not self.started:
            self.write(Failed(errno.EIO, "; ".join(problems)))
            return
        for problem in problems:
            self.write(Problem(problem))
        self.write(Done())


def keep(request: KeepRequest) -> int:
    """`--keep`: keep one supervised command. Every outcome it can report is a status line."""
    keeper = None
    try:
        slot = slot_to_keep()
        os.setsid()
        keeper = Keeper(request, slot)
        child = keeper.start()
    except Exception as error:
        problems = []
        if keeper is not None and keeper.records is not None and request.recorded_groups is not None:
            try:
                problems = end_recorded_groups(keeper.records, keeper.records_writer,
                                               time.monotonic() + RECORD_REAP_SECONDS)
            except OSError as cleanup:
                problems = [f"recorded groups in {keeper.records}: {cleanup}"]
        failure = Failed(error_number(error), "; ".join([f"the keeper could not start the command: {error}", *problems]))
        if keeper is None:
            write_all(request.status, format_status(failure))
        else:
            keeper.write(failure)
        return 0
    try:
        keeper.run(child)
    except BaseException as error:
        keeper.abort(child, error)
    return 0


class ProcessesLeftRunning(RuntimeError):
    """A supervised command's group did not end cleanly: processes were left running after the
    command exited, or outlived SIGKILL, or the keeper could not confirm the group's end."""

    def __init__(self, args: Sequence[str], problems: Sequence[str]) -> None:
        super().__init__(f"{shlex.join(args)}: {'; '.join(problems)}")
        self.problems = tuple(problems)


def wait_for_pipe(fd: int, writing: bool, deadline: float, limit: float,
                  args: Sequence[str], expire: Callable[[], None]) -> None:
    """Wait for one pipe operation. A ready descriptor may wake a caller after its phase ended."""
    bound = min(deadline, limit)
    remaining = bound - time.monotonic()
    if remaining > 0:
        readable, writable = ready_descriptors([] if writing else [fd], [fd] if writing else [],
                                               None if math.isinf(remaining) else remaining)
        if (readable or writable) and time.monotonic() < bound:
            return
    if bound == limit:
        expire()
    raise subprocess.TimeoutExpired(args, max(0.0, remaining))


class LineReader:
    """Reads of one pipe, each bounded by a deadline (monotonic seconds), keeping what follows a line
    for the next read. A read that reaches `limit` before its own deadline calls `expire` first. A
    read past its bound raises `subprocess.TimeoutExpired`."""

    def __init__(self, fd: int, args: Sequence[str], limit: float = math.inf,
                 expire: Callable[[], None] = lambda: None, on_close: Callable[[], None] = lambda: None) -> None:
        os.set_blocking(fd, False)
        self.fd = fd
        self.args = list(args)
        self.limit = limit
        self.expire = expire
        self.on_close = on_close
        self.buffer = bytearray()
        self.ended = False

    def fill(self) -> None:
        """Append what the pipe holds now."""
        chunk = read_available(self.fd)
        if chunk == b"":
            self.ended = True
        self.buffer += chunk or b""

    def drain(self) -> None:
        """Append everything the pipe holds now."""
        while not self.ended:
            size = len(self.buffer)
            self.fill()
            if len(self.buffer) == size:
                return

    def take_line(self) -> bytes | None:
        end = self.buffer.find(b"\n")
        if end < 0:
            return None
        line = bytes(self.buffer[:end + 1])
        del self.buffer[:end + 1]
        return line

    def take_all(self) -> bytes:
        data = bytes(self.buffer)
        self.buffer.clear()
        return data

    def wait(self, deadline: float) -> None:
        wait_for_pipe(self.fd, False, deadline, self.limit, self.args, self.expire)

    def readline(self, deadline: float = math.inf) -> bytes:
        """The next line with its LF; at end of file what remains, then b""."""
        while (line := self.take_line()) is None and not self.ended:
            self.wait(deadline)
            self.fill()
        return line if line is not None else self.take_all()

    def read_chunk(self, deadline: float = math.inf) -> bytes:
        """What the pipe holds, at least a byte, or b"" at end of file."""
        while not self.buffer and not self.ended:
            self.wait(deadline)
            self.fill()
        return self.take_all()

    def close(self) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1
            self.ended = True
            self.on_close()


class Writer:
    """Writes to one pipe, each bounded as `LineReader`'s reads are."""

    def __init__(self, fd: int, args: Sequence[str], limit: float = math.inf,
                 expire: Callable[[], None] = lambda: None) -> None:
        os.set_blocking(fd, False)
        self.fd = fd
        self.args = list(args)
        self.limit = limit
        self.expire = expire

    def write(self, data: bytes, deadline: float = math.inf) -> None:
        view = memoryview(data)
        while view:
            wait_for_pipe(self.fd, True, deadline, self.limit, self.args, self.expire)
            try:
                view = view[os.write(self.fd, view[:CHUNK]):]
            except BlockingIOError:
                continue

    def close(self) -> None:
        if self.fd >= 0:
            os.close(self.fd)
            self.fd = -1


File = int | IO[bytes] | IO[str] | None


class Supervised:
    """`args` run in a process group and session of their own that keep the caller's Lean slot,
    started and stopped by a keeper process, like a `Popen` whose every wait is bounded by
    `deadline`, `timeout` seconds after the start. At the deadline, on `stop`, on an exception in
    the `with` block, and on the caller's death by any signal, the group is stopped: SIGTERM,
    `term_grace`, SIGKILL. When the command exits, its group has `settle` seconds to empty; members
    still live are stopped and fail the run (`ProcessesLeftRunning`). With `recorded_groups`, the
    groups the command's launcher records in new sessions are reaped when its group has ended.

    `wait` and `communicate` give the command's return code (negative for a signal) or raise:
    `subprocess.TimeoutExpired` when the command, its group or a captured output writer outlasted
    the deadline, `ProcessesLeftRunning`, or `OSError` when the command could not start. With PIPE,
    `stdin` is a `Writer`, and `stdout` and `stderr` are `LineReader`s, each read and write bounded
    by the deadline as well as its own."""

    def __init__(self, args: Sequence[str | os.PathLike[str]], *, timeout: float,
                 cwd: str | os.PathLike[str] | None = None, env: Mapping[str, str] | None = None,
                 stdin: File = subprocess.DEVNULL, stdout: File = None, stderr: File = None,
                 term_grace: float = TERM_GRACE, settle: float = SETTLE,
                 recorded_groups: RecordedGroups | None = None) -> None:
        if not (math.isfinite(timeout) and timeout > 0):
            raise ValueError(f"expected a positive number of seconds, not {timeout!r}")
        self.args = [os.fspath(arg) for arg in args]
        self.timeout = timeout
        self.deadline = time.monotonic() + timeout
        self.settle = settle
        # Include time to publish the final statuses after both kill graces and the checker reap.
        self.stop_wait = self.settle + term_grace + 2 * KILL_GRACE + RECORD_REAP_SECONDS + 1
        self.pid: int | None = None
        self.returncode: int | None = None
        self.problems: list[str] = []
        self.stdin: Writer | None = None
        self.stdout: LineReader | None = None
        self.stderr: LineReader | None = None
        self._lifeline: int | None = None
        self._status: LineReader | None = None
        self._exited: int | None = None
        self._failure: Failed | None = None
        self._finished = False  # `done` or `failed` read, or the keeper gone
        self._expired = False  # the keeper or a caller's I/O phase reached its deadline
        self._reported = False
        self._keeper_waited = False
        self._output: tuple[bytes | None, bytes | None] = (None, None)
        theirs: list[int] = []
        try:
            lifeline, self._lifeline = os.pipe()
            theirs.append(lifeline)
            status, status_writer = os.pipe()
            theirs.append(status_writer)
            self._status = LineReader(status, self.args)
            if stdin == subprocess.PIPE:
                stdin, writer = os.pipe()
                theirs.append(stdin)
                self.stdin = Writer(writer, self.args, self.deadline, self._expire)
            output_readers: list[int] = []

            def capture(file: File) -> tuple[File, LineReader | None]:
                if file != subprocess.PIPE:
                    return file, None
                reader, writer = os.pipe()
                theirs.append(writer)
                index = len(output_readers)
                output_readers.append(reader)
                return writer, LineReader(reader, self.args, self.deadline, self._expire,
                                          lambda: self._release_output(index))

            stdout, self.stdout = capture(stdout)
            stderr, self.stderr = capture(stderr)
            request = KeepRequest(lifeline, status_writer, term_grace, settle, self.deadline, recorded_groups,
                                  tuple(self.args), tuple(output_readers))
            self._keeper = subprocess.Popen([sys.executable, "-I", str(HERE), *request.arguments()],
                                            stdin=stdin, stdout=stdout, stderr=stderr, cwd=cwd, env=env,
                                            pass_fds=(lifeline, status_writer, *output_readers))
        except BaseException:
            self.close()
            raise
        finally:
            for fd in theirs:
                os.close(fd)

    def __enter__(self) -> Supervised:
        return self

    def __exit__(self, kind: type[BaseException] | None, error: BaseException | None,
                 trace: TracebackType | None) -> None:
        try:
            if error is None:
                if not self._reported:
                    self.wait()
                return
            self.stop()
            self._reap_keeper()
            if not self._reported:
                for problem in self.problems:
                    error.add_note(problem)
        finally:
            self.close()

    def wait(self, deadline: float = math.inf) -> int:
        self._wait_for_end(deadline)
        return self._deliver()

    def _wait_for_end(self, deadline: float) -> None:
        if not self._finished and not self._await(min(self.deadline, deadline)):
            self._expire()
            self.stop()
        if time.monotonic() >= deadline:
            self._expired = True

    def stop(self) -> None:
        """Stop the group now, unless it has finished, and wait for the keeper to finish."""
        if not self._finished:
            self._close_lifeline()
            if not self._await(time.monotonic() + self.stop_wait):
                self._abandon()

    def communicate(self, input: bytes | None = None, *, deadline: float = math.inf) -> tuple[bytes | None, bytes | None]:
        """As `Popen.communicate`, within the deadline: after a stop at the deadline,
        `subprocess.TimeoutExpired` carries the output read."""
        pending = memoryview(input or b"")
        if self.stdin is not None and not pending:
            self.stdin.close()
        readers = [reader for reader in (self.stdout, self.stderr) if reader is not None]
        bound = min(self.deadline, deadline)
        while True:
            self._take_lines()
            remaining = bound - time.monotonic()
            if self._finished or remaining <= 0:
                break
            open_readers = [reader for reader in readers if not reader.ended]
            stdin = self.stdin
            writing = [stdin.fd] if stdin is not None and stdin.fd >= 0 and pending else []
            reading = [reader.fd for reader in open_readers]
            assert self._status is not None
            readable, writable = ready_descriptors([*reading, self._status.fd], writing, remaining)
            if time.monotonic() >= bound:
                break
            for reader in open_readers:
                if reader.fd in readable:
                    reader.fill()
            if self._status.fd in readable:
                self._status.drain()
            if stdin is not None and stdin.fd in writable:
                try:
                    pending = pending[os.write(stdin.fd, pending[:CHUNK]):]
                except BlockingIOError:
                    pass
                except BrokenPipeError:
                    pending = memoryview(b"")
                if not pending:
                    stdin.close()
        if self.stdin is not None:
            self.stdin.close()
        self._wait_for_end(deadline)
        # Only buffered bytes remain after the last writer closed, including when the caller
        # collected late. Never wait for or follow an outside writer during failed-run cleanup.
        for reader in readers:
            if not reader.ended and writers_closed((reader.fd,)):
                reader.drain()
        self._output = (None if self.stdout is None else self.stdout.take_all(),
                        None if self.stderr is None else self.stderr.take_all())
        self._deliver()
        return self._output

    def close(self) -> None:
        self._close_lifeline()
        for stream in (self._status, self.stdin, self.stdout, self.stderr):
            if stream is not None:
                stream.close()

    def _close_lifeline(self) -> None:
        if self._lifeline is not None:
            os.close(self._lifeline)
            self._lifeline = None

    def _release_output(self, index: int) -> None:
        if self._lifeline is not None:
            try:
                os.write(self._lifeline, bytes((index,)))
            except BrokenPipeError:
                pass  # the keeper has already closed its copies

    def _expire(self) -> None:
        """The deadline has passed: unless the command's exit has been read, the run has expired;
        unless the keeper has finished, it is asked to stop the group."""
        if self._status is not None:
            self._status.drain()
        self._take_lines()
        if not self._finished:
            self._expired |= self._exited is None
            self._close_lifeline()

    def _await(self, until: float) -> bool:
        """Read status lines until the keeper has finished (True) or until `until` (False)."""
        assert self._status is not None
        while True:
            self._take_lines()
            if self._finished:
                return True
            remaining = until - time.monotonic()
            if remaining <= 0 or not ready_descriptors([self._status.fd], [], remaining)[0]:
                return False
            self._status.drain()

    def _take_lines(self) -> None:
        assert self._status is not None
        while (raw := self._status.take_line()) is not None:
            self._take(raw)
        if self._status.ended and not self._finished:
            if self._status.buffer:
                self.problems.append(
                    f"the keeper's last status line is incomplete: {self._status.take_all()!r}")
            self.problems.append("the keeper ended without reporting the end of the command's group")
            self._finished = True

    def _take(self, raw: bytes) -> None:
        try:
            line = parse_status(raw)
        except ValueError as error:
            self.problems.append(f"keeper: {error}")
            return
        match line:
            case PreviousRun(text) if not self._finished:
                print(f"previous checker run: {text}", file=sys.stderr, flush=True)
            case Expired() if not self._finished:
                self._expired = True
            case Started(pid) if self.pid is None and not self._finished:
                self.pid = pid
            case Failed() if self.pid is None and not self._finished:
                self._failure = line
                self._finished = True
            case Exited(returncode) if self.pid is not None and self._exited is None and not self._finished:
                self._exited = returncode
            case Problem(text) if self.pid is not None and not self._finished:
                self.problems.append(text)
            case Done() if self.pid is not None and not self._finished:
                self._finished = True
            case _:
                self.problems.append(f"keeper: status line out of order: {raw!r}")

    def _abandon(self) -> None:
        """The keeper did not finish within `stop_wait` of the stop: it is killed (it is this
        process's unreaped child), and its group left to the slot's recovery."""
        self.problems.append(f"the keeper did not finish within {self.stop_wait:g} s of the stop; "
                             "its command group could not be confirmed empty")
        self._kill_keeper()
        self._finished = True

    def _kill_keeper(self) -> None:
        self._keeper.kill()
        try:
            self._keeper.wait(timeout=KILL_GRACE)
        except subprocess.TimeoutExpired:
            self.problems.append(f"keeper {self._keeper.pid} is still unreaped after SIGKILL")
        self._keeper_waited = True

    def _reap_keeper(self) -> None:
        self.returncode = self._exited
        if self._keeper_waited:
            return
        try:
            self._keeper.wait(timeout=KILL_GRACE)
        except subprocess.TimeoutExpired:
            self.problems.append("the keeper did not exit after finishing; killed it")
            self._kill_keeper()
        self._keeper_waited = True

    def _deliver(self) -> int:
        """Once the keeper has finished: the command's return code, or its error."""
        self._reported = True
        self._reap_keeper()
        if self._expired:
            expired = subprocess.TimeoutExpired(self.args, self.timeout, *self._output)
            for problem in self.problems:
                expired.add_note(problem)
            raise expired
        if self._failure is not None:
            failure = OSError(self._failure.error, self._failure.text)
            for problem in self.problems:
                failure.add_note(problem)
            raise failure
        if self.problems or self._exited is None:
            raise ProcessesLeftRunning(self.args, self.problems or ["the command's exit was not seen"])
        return self._exited


def text_encoding() -> str:
    """The encoding `subprocess` uses for text (its `_text_encoding`)."""
    return "utf-8" if sys.flags.utf8_mode else locale.getencoding()


def decoded(data: bytes | None) -> str | None:
    """As `subprocess` decodes text output: universal newlines."""
    return None if data is None else data.decode(text_encoding()).replace("\r\n", "\n").replace("\r", "\n")


@overload
def run_supervised(args: Sequence[str | os.PathLike[str]], *, timeout: float, input: bytes | None = None,
                   stdout: File = None, stderr: File = None, capture_output: bool = False,
                   cwd: str | os.PathLike[str] | None = None, env: Mapping[str, str] | None = None,
                   text: Literal[False] = False, check: bool = False,
                   recorded_groups: RecordedGroups | None = None) -> subprocess.CompletedProcess[bytes]: ...
@overload
def run_supervised(args: Sequence[str | os.PathLike[str]], *, timeout: float, input: str | None = None,
                   stdout: File = None, stderr: File = None, capture_output: bool = False,
                   cwd: str | os.PathLike[str] | None = None, env: Mapping[str, str] | None = None,
                   text: Literal[True], check: bool = False,
                   recorded_groups: RecordedGroups | None = None) -> subprocess.CompletedProcess[str]: ...
def run_supervised(args: Sequence[str | os.PathLike[str]], *, timeout: float,
                   input: bytes | str | None = None, stdout: File = None, stderr: File = None,
                   capture_output: bool = False, cwd: str | os.PathLike[str] | None = None,
                   env: Mapping[str, str] | None = None, text: bool = False, check: bool = False,
                   recorded_groups: RecordedGroups | None = None,
                   ) -> subprocess.CompletedProcess[bytes] | subprocess.CompletedProcess[str]:
    """As `subprocess.run`, under `Supervised`: `timeout` is required, and stdin is /dev/null
    unless `input` is given."""
    if capture_output:
        if stdout is not None or stderr is not None:
            raise ValueError("stdout and stderr arguments may not be used with capture_output")
        stdout = stderr = subprocess.PIPE
    data = input.encode(text_encoding()) if isinstance(input, str) else input
    with Supervised(args, timeout=timeout, cwd=cwd, env=env, stdout=stdout, stderr=stderr,
                    stdin=subprocess.DEVNULL if data is None else subprocess.PIPE,
                    recorded_groups=recorded_groups) as process:
        out, err = process.communicate(data)
    returncode = process.returncode
    assert returncode is not None
    if check and returncode:
        raise subprocess.CalledProcessError(returncode, args, decoded(out) if text else out,
                                            decoded(err) if text else err)
    if text:
        return subprocess.CompletedProcess(args, returncode, decoded(out), decoded(err))
    return subprocess.CompletedProcess(args, returncode, out, err)


class Interrupted(Exception):
    def __init__(self, signum: int) -> None:
        super().__init__(signum)
        self.signum = signum


def within(seconds: float, command: Sequence[str]) -> int:
    """`--within SECONDS -- COMMAND...`: COMMAND under `Supervised`, sharing this process's stdin,
    stdout and stderr. The exit status is the command's (128+n for signal n); 124 when the deadline
    passed and the group was stopped; 125 when processes were left running; 126, or 127 when it was
    not found, when the command could not run. On SIGTERM, SIGINT or SIGHUP it stops the group, then
    dies of the same signal, as coreutils `timeout` does."""
    received: list[int] = []
    waiting = False

    def interrupt(signum: int, frame: FrameType | None) -> None:
        received.append(signum)
        if waiting and len(received) == 1:
            raise Interrupted(signum)

    for signum in SIGNALS_THAT_STOP:
        if signal.getsignal(signum) is not signal.SIG_IGN:
            signal.signal(signum, interrupt)
    name = shlex.quote(command[0])
    try:
        with Supervised(command, timeout=seconds, stdin=None) as process:
            try:
                waiting = True
                if received:
                    raise Interrupted(received[0])
                returncode = process.wait()
            finally:
                waiting = False  # even the first signal during cleanup must let it finish
        if received:
            raise Interrupted(received[0])
    except Interrupted as interrupted:
        for note in getattr(interrupted, "__notes__", ()):
            print(f"within: {note}", file=sys.stderr, flush=True)
        signal.signal(interrupted.signum, signal.SIG_DFL)
        os.kill(os.getpid(), interrupted.signum)
        return 128 + interrupted.signum
    except subprocess.TimeoutExpired as error:
        notes = "".join(f"\n  {note}" for note in getattr(error, "__notes__", []))
        print(f"within: {name} did not finish within {seconds:g} s; its process group was stopped{notes}",
              file=sys.stderr, flush=True)
        return 124
    except ProcessesLeftRunning as error:
        print(f"within: {error}", file=sys.stderr, flush=True)
        return 125
    except OSError as error:
        print(f"within: {error.strerror or error}", file=sys.stderr, flush=True)
        return 127 if error.errno == errno.ENOENT else 126
    return returncode if returncode >= 0 else 128 - returncode


def parse_within(arguments: Sequence[str]) -> tuple[float, list[str]]:
    if len(arguments) < 4 or arguments[0] != "--within" or arguments[2] != "--":
        raise ValueError("usage: --within SECONDS -- COMMAND...")
    limit = seconds(arguments[1])
    if limit <= 0:
        raise ValueError(f"expected a positive number of seconds, not {arguments[1]!r}")
    return limit, list(arguments[3:])


def main(args: list[str]) -> int:
    """CLI entry point supporting gate inspection flags, `--locked-build`, `--within`, and command
    execution."""
    if args[:1] == ["--keep"]:
        return keep(KeepRequest.parse(args))
    if args[:1] == ["--within"]:
        return within(*parse_within(args))
    if args[:1] == ["--with-build-lock"]:
        if len(args) < 4 or not re.fullmatch("[0-9]+", args[1]):
            print("usage: with_build_lock.sh SECONDS LOCK COMMAND [ARG...]", file=sys.stderr)
            return 2
        try:
            with exclusive(Path(args[2]), int(args[1])) as descriptor:
                os.set_inheritable(descriptor, True)
                exec_command(args[3:], os.environ)
        except TimeoutError as error:
            print(error, file=sys.stderr)
            return 75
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
            args = [str(HERE), "--with-build-lock", str(WAIT_SECONDS), str(BUILD_LOCK), str(provider.command), *args]
    if isinstance(provider, InstalledGate):
        qualification_compiler(os.environ)  # Refuse a lost selection before delegating.
        exec_command([str(provider.command), *args], {**os.environ, SELECTED: str(provider.command)})
    return portable_run(provider, args)


def gated_environment(**settings: str) -> dict[str, str]:
    """The gate retains the runner's compiler selection even when a caller supplies settings."""
    env = {**{k: os.environ[k] for k in GATED_ENVIRONMENT if k in os.environ}, **settings}
    env.update(qualification_environment(os.environ))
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
