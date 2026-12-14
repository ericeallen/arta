#!/usr/bin/env python3
"""The macOS closer launcher of R-2 §3 ("On macOS"): one pinned, hardened Linux container per call.

    launch_macos.py --image-ref NAME@sha256:HEX --closer-digest HEX --program NAME
                    --request FILE|- --reply FILE|- [--deadline-ms N] [--protect PATH ...]

As with arta-launch, `-` reads the request from stdin and writes the reply payload to stdout; the
report then goes to stderr. That is how the dispatcher runs a launcher (`Dispatch.launchWithin`).

Before it reads a single request byte, the launcher establishes the isolation profile of the
running Docker Desktop VM from the host. It reads the VM's own mount table, as the kernel's bytes
and in the kernel's grammar alone (`mount_table`), and lists every mount that may share a host
directory: every mount whose type is not one of the VM's own local types (`LOCAL_TYPES`), wherever
it is mounted, and every mount under a known share root. Any such mount gives no verdict, naming its
type: the launcher never decides that a share is harmless by where it sits or which host directory
it names, since a VM can mount a share anywhere (Lima and Colima mount `virtiofs /Users`), and it
never needs to know a sharing type's name, since every type it does not know as local counts. A
table the grammar does not admit gives no verdict. The --protect paths are reported against, not
used to excuse a share.
Enhanced Container Isolation would be the alternative profile, but this launcher cannot verify
ECI from the host, so it never relies on it. A failed, unreadable or contradictory policy check, a
missing Docker engine, or a missing image gives no verdict (exit 2) before any book bytes are read.
A request larger than the request bound gives no verdict before it is sent. Both bounds come
from the frame limits' one table, engine/closer/sandbox/frame_limits.h, which C and Lean also
read. No child process inherits the launcher's stdin, so none can read the request before the
profile holds.

When the profile holds, it runs the image by digest with pulling disabled, a read-only root, no
network, a nonroot user, every capability dropped, no-new-privileges, private namespaces, bounded
CPU, memory and PIDs, a noexec private scratch and no host volume, socket, TTY or configuration.
The container's fixed command is the trusted guest supervisor (`arta-launch --container`). It
installs the same filter through the same bootstrap and reports completion on stderr, while the
reply payload travels on stdout. The host requires the guest's complete report and a container
exit status that agrees with it. On a stop during a container run it attempts removal by name. It writes
a line-oriented report in UTF-8, whatever the locale, showing each mount field in the kernel's octal
escapes, and exits 0 (complete transport) or 2 (no verdict).

One deadline, from the launcher's start, covers the Docker checks, the request and the guest, whose
own `--deadline-ms` is the time left. The container gets GUEST_GRACE_S to finish. The reply gets
OUTPUT_GRACE_S after the run or deadline, whichever comes later. New reply files are created with
mode 0600 subject to the umask. SIGTERM, SIGINT or SIGHUP interrupts acquisition, the guest or the
reply. After a stop in the probe or guest, the two removal calls get at most 60 s each. The final
report has its own OUTPUT_GRACE_S, including when a previous phase already timed out.
"""
from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import signal
import stat
import subprocess
import sys
import time
import uuid
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import NoReturn

if __name__ == "__main__" and not __package__:
    # Run by path, as the dispatcher runs it: the frame limits' reader is in this repository.
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.closer import limits as frame_limits

GUEST_LAUNCHER = "/arta-guest/bin/arta-launch"
# The file-system types a Linux VM mounts for itself, none of which carries host files: its disks
# and images, its root and memory filesystems, and the kernel's own interfaces. A mount of any other
# type counts as a share, exactly as the kernel writes the type, so virtio-fs, 9p, every FUSE
# filesystem (`fuse.SUBTYPE`), Docker Desktop's ownership shims and network filesystems are shares
# without being named, and so is a sharing type nobody has listed. A local type missing here costs
# the verdict, naming itself in the report, until it is added.
LOCAL_TYPES = frozenset(name.encode() for name in (
    "btrfs", "erofs", "ext2", "ext3", "ext4", "iso9660", "squashfs", "vfat", "xfs",
    "devtmpfs", "hugetlbfs", "overlay", "ramfs", "rootfs", "tmpfs",
    "autofs", "binfmt_misc", "bpf", "cgroup", "cgroup2", "configfs", "debugfs", "devpts", "efivarfs",
    "fusectl", "mqueue", "nfsd", "nsfs", "proc", "pstore", "rpc_pipefs", "securityfs", "selinuxfs",
    "sysfs", "tracefs",
))
SHARE_ROOTS = (b"/run/host_virtiofs/", b"/host_mnt/", b"/run/host_mark/")
DOCKER_TIMEOUT = 60
GUEST_GRACE_S = 120  # how long the container may run past the deadline, to stop and report
OUTPUT_GRACE_S = 10  # how long the reply, and then the report, may take to be written
# subprocess waits with poll(2), whose signed millisecond timeout is tighter than
# macOS setitimer's 100,000,000 seconds. Leave room for the guest's grace.
MAX_DEADLINE_MS = (2**31 - 1) - GUEST_GRACE_S * 1000
CANCEL_SIGNALS = (signal.SIGTERM, signal.SIGINT, signal.SIGHUP)


@dataclass(frozen=True)
class Mount:
    """One line of the VM's /proc/self/mounts, its fields with the kernel's escapes decoded."""
    source: bytes
    target: bytes
    fstype: bytes


@dataclass(frozen=True)
class Share:
    """One mount of the VM that shares a host directory."""
    target: bytes
    fstype: bytes
    host: bytes | None  # the host path, when the mount sits under a known share root


@dataclass(frozen=True)
class Policy:
    """The result of the isolation-profile check: shares found and why they fail."""
    shares: tuple[Share, ...]
    violations: tuple[str, ...]
    verifiable: bool

    @property
    def holds(self) -> bool:
        """True only when the VM mount table parsed cleanly and showed no host-share violations."""
        return self.verifiable and not self.violations


# A field of /proc/self/mounts (fs/proc_namespace.c): any bytes but space, tab, newline and
# backslash, which the kernel writes as a backslash and three octal digits. Every other byte, a
# Unicode space or line separator included, is part of the field.
_FIELD = re.compile(rb"(?:[^ \t\n\\]|\\[0-3][0-7]{2})*")
_ESCAPE = re.compile(rb"\\([0-3][0-7]{2})")


def unescape(field: bytes) -> bytes:
    """A field the kernel wrote, with each escape decoded to its byte."""
    return _ESCAPE.sub(lambda m: bytes([int(m.group(1), 8)]), field)


def mount_table(table: bytes) -> tuple[Mount, ...] | None:
    """The VM's /proc/self/mounts in the kernel's grammar, the launcher's one reader of it: lines
    ended by a newline, each of six fields separated by single spaces, options beginning with ro or rw, the last two `0`. None for
    anything else."""
    if not table.endswith(b"\n"):
        return None
    mounts = []
    for line in table[:-1].split(b"\n"):
        fields = line.split(b" ")
        if len(fields) != 6 or fields[4:] != [b"0", b"0"] or not all(_FIELD.fullmatch(f) for f in fields[:4]):
            return None
        if fields[3].partition(b",")[0] not in (b"ro", b"rw"):
            return None
        mounts.append(Mount(unescape(fields[0]), unescape(fields[1]), unescape(fields[2])))
    return tuple(mounts)


def host_shares(table: bytes) -> tuple[Share, ...] | None:
    """Every mount that may share a host directory, from the VM's /proc/self/mounts; None if the
    table is not a mount table as the kernel writes one. A mount counts when its type is not a
    local type, wherever it is mounted, or when it sits under a share root, whatever its type."""
    mounts = mount_table(table)
    if mounts is None or not any(m.target == b"/" for m in mounts):
        return None
    shares: list[Share] = []
    for m in mounts:
        root = next((r for r in SHARE_ROOTS if m.target.startswith(r) or m.target == r.rstrip(b"/")), None)
        if m.fstype in LOCAL_TYPES and root is None:
            continue
        host = b"/" + m.target[len(root):].strip(b"/") if root is not None and m.target.startswith(root) else None
        shares.append(Share(m.target, m.fstype, host))
    return tuple(sorted(set(shares), key=lambda s: (s.target, s.fstype)))


def shown(field: bytes) -> str:
    """A mount field in the report: printable ASCII as itself, and every other byte, space and
    backslash included, as the kernel's escape, a backslash and three octal digits. Whatever a path
    holds, it shows as one word of printable ASCII."""
    return "".join(chr(b) if 0x21 <= b <= 0x7e and b != 0x5c else f"\\{b:03o}" for b in field)


def related(a: PurePosixPath, b: PurePosixPath) -> bool:
    """Equal, or one contains the other."""
    return a == b or a in b.parents or b in a.parents


def evaluate(mounts: bytes | None, protected: list[str]) -> Policy:
    """Any shared host directory fails the profile. The violation names it, and the protected
    paths it overlaps when its host path is known."""
    if mounts is None:
        return Policy((), (), False)
    shares = host_shares(mounts)
    if shares is None:
        return Policy((), (), False)
    roots = [PurePosixPath(os.path.realpath(p)) for p in protected]
    violations = []
    for s in shares:
        where = f"{shown(s.fstype)} at {shown(s.target)}" + (f" (host {shown(s.host)})" if s.host is not None else "")
        overlaps = [str(r) for r in roots if s.host is not None and related(PurePosixPath(os.fsdecode(s.host)), r)]
        violations.append(where + (f" overlaps {', '.join(overlaps)}" if overlaps else ""))
    return Policy(shares, tuple(violations), True)


def docker(args: list[str], timeout: float = DOCKER_TIMEOUT, input: bytes | None = None,
           *, cleanup: bool = False) -> subprocess.CompletedProcess[bytes]:
    """Run the Docker CLI. Its stdin is `input` or nothing, never the launcher's own stdin, which
    may hold the request. Cleanup must survive further signals to the launcher's process group."""
    return subprocess.run(["docker", *args], capture_output=True, timeout=timeout, check=False, input=input,
                          stdin=subprocess.DEVNULL if input is None else None, start_new_session=cleanup)


def remove_container(name: str) -> str:
    """Confirm a removal only when rm names the container and inspect confirms its absence."""
    def attempt(args: list[str]) -> subprocess.CompletedProcess[bytes] | None:
        try:
            return docker([*args, name], cleanup=True)
        except (OSError, subprocess.TimeoutExpired):
            return None

    def absent(result: subprocess.CompletedProcess[bytes]) -> bool:
        message = f"No such container: {name}".encode()
        # Docker may print warnings before its final diagnostic.
        last_line = result.stderr.rstrip(b"\r\n").rpartition(b"\n")[2]
        return result.returncode == 1 and last_line in (
            b"Error response from daemon: " + message, b"Error: " + message)

    removal = attempt(["rm", "-f"])
    inspection = attempt(["container", "inspect"])
    if inspection is not None and inspection.returncode == 0:
        return "no"
    # A create can still be in flight when both calls miss. Even rm -f exits zero on a miss,
    # but it prints the name on stdout only when it removed the container.
    if (removal is not None and removal.returncode == 0 and removal.stdout == f"{name}\n".encode()
            and inspection is not None and absent(inspection)):
        return "yes"
    return "unknown"


def report_lines(data: bytes) -> list[str]:
    """A report's lines as the dispatcher reads them (`Transport.ofCall`): decoded lossily and split
    at "\\n" alone, so that no other separator can begin a line. The text after a final "\\n" is
    empty and is no line."""
    lines = data.decode(errors="replace").split("\n")
    return lines[:-1] if lines[-1] == "" else lines


def report_values(lines: list[str], key: str) -> list[str]:
    """The values of a report's lines whose first word is `key`, as the dispatcher reads them
    (`reportValues`): each line's text after its first space."""
    return [value for first, _, value in (line.partition(" ") for line in lines) if first == key]


def report_outcome(lines: list[str]) -> str | None:
    """A report's outcome as the dispatcher reads it (`ReportOutcome.parse`): the value of its one
    `outcome` line, when that value is `complete` or `no-verdict`. A report with no outcome line,
    with two, or with another value has none: it breaks the protocol."""
    values = report_values(lines, "outcome")
    return values[0] if len(values) == 1 and values[0] in ("complete", "no-verdict") else None


class Interrupted(Exception):
    """A stop that ends whatever the launcher is waiting for; `cause` names it in the report."""
    cause = "interrupted"


class DeadlineReached(Interrupted):
    """An armed `alarm_at` expired."""
    cause = "deadline"


class Cancelled(Interrupted):
    """SIGTERM, SIGINT or SIGHUP."""
    cause = "cancelled"


def on_alarm(_sig: int, _frame: object) -> NoReturn:
    """An armed `alarm_at` expired: end the current wait. It raises every time, so every phase with
    an end, the report's included, ends there."""
    raise DeadlineReached


def disarm_alarm() -> None:
    """A late alarm must not interrupt cleanup, which has its own subprocess timeouts."""
    signal.signal(signal.SIGALRM, signal.SIG_IGN)
    signal.setitimer(signal.ITIMER_REAL, 0)


@contextlib.contextmanager
def alarm_at(until: float) -> Iterator[None]:
    """Runs the body with SIGALRM armed for the monotonic time `until`, raising DeadlineReached at
    once if it has passed. Under PEP 475 a blocking system call that the handler interrupts ends with
    the handler's exception, so a blocked open of a FIFO, read, write or subprocess.run ends; and
    subprocess.run kills its child on any exception."""
    left = until - time.monotonic()
    if left <= 0:
        raise DeadlineReached
    try:
        signal.signal(signal.SIGALRM, on_alarm)
        signal.setitimer(signal.ITIMER_REAL, left)
        yield
    finally:
        disarm_alarm()


@dataclass(frozen=True)
class Ended:
    """How a call ended: the report's lines and causes, whether it is complete, and the container a
    stop left behind, which the launcher removes before it reports."""
    lines: tuple[str, ...]
    causes: tuple[str, ...]
    complete: bool
    leftover: str | None


def write_all(fd: int, data: bytes) -> None:
    """Every byte of `data` to `fd`, unbuffered, so that nothing is left to flush at exit."""
    view = memoryview(data)
    while view:
        view = view[os.write(fd, view):]


def report_text(lines: list[str], causes: tuple[str, ...], complete: bool) -> bytes:
    """The report in UTF-8, never through the locale's encoder."""
    out = [*lines, *(f"cause {c}" for c in causes), f"outcome {'complete' if complete else 'no-verdict'}"]
    return "".join(f"{line}\n" for line in out).encode("utf-8", "backslashreplace")


def report_header(a: argparse.Namespace) -> tuple[str, ...]:
    return ("arta-launch-macos 1", f"image {a.image_ref}", f"program {a.program}")


def run(a: argparse.Namespace, deadline_at: float, reply_fd: int | None,
        begin_spawn: Callable[[], str]) -> Ended:
    """Verify the VM isolation profile, read the request and run one hardened container call, each
    step within the deadline. Mark each spawn so main can clean up if a stop escapes this handler."""
    lines = list(report_header(a))
    active_container: str | None = None
    stage = "acquiring"
    accepting_cancel = True

    def on_cancel(_sig: int, _frame: object) -> None:
        # A second signal can arrive inside the first handler. Changing the disposition here also
        # lets CPython print an unraisable error to stderr, the report channel for --reply -.
        nonlocal accepting_cancel
        if accepting_cancel:
            accepting_cancel = False
            raise Cancelled

    try:
        try:
            for sig in CANCEL_SIGNALS:
                signal.signal(sig, on_cancel)
            if not re.fullmatch(r"[a-z0-9._/:-]+@sha256:[0-9a-f]{64}", a.image_ref) or not re.fullmatch(r"[0-9a-f]{64}", a.closer_digest) \
                    or not re.fullmatch(r"[a-z0-9-]+", a.program):
                return Ended(tuple(lines), ("bad-arguments",), False, None)
            with alarm_at(deadline_at):
                # 1. The container engine and the pinned image, by digest, without pulling.
                try:
                    info = docker(["info", "--format", "{{json .}}"])
                    image = docker(["image", "inspect", a.image_ref, "--format", "{{.Id}}"]) if info.returncode == 0 else None
                except (OSError, subprocess.TimeoutExpired):
                    info, image = None, None
                if info is None or info.returncode != 0:
                    return Ended((*lines, "engine unavailable", "request-read no"), ("container-unavailable",), False, None)
                if image is None or image.returncode != 0:
                    return Ended((*lines, "image absent", "request-read no"), ("image-unavailable",), False, None)
                engine = json.loads(info.stdout)
                lines.append(f"engine {engine.get('ServerVersion')} {engine.get('OperatingSystem')} "
                             f"{engine.get('Architecture')} kernel {engine.get('KernelVersion')}")

                # 2. The VM's effective file sharing, read from the VM's own mount table.
                active_container = begin_spawn()
                try:
                    probe = docker(["run", "--rm", "--name", active_container, "--pull", "never",
                                    "--network", "none", "--privileged", "--pid", "host",
                                    "--entrypoint", "nsenter", a.image_ref, "-t", "1", "-m", "cat", "/proc/self/mounts"])
                    if probe.returncode == 0:
                        active_container = None
                        mounts = probe.stdout
                    else:
                        mounts = None
                except (OSError, subprocess.TimeoutExpired):
                    mounts = None
                policy = evaluate(mounts, [str(Path.home()), *a.protect])
                lines.append(f"vm-shares {' '.join(shown(sh.target) for sh in policy.shares) if policy.shares else '(none)'}")
                lines.append("eci unverified")
                if not policy.verifiable:
                    return Ended((*lines, "request-read no"), ("isolation-profile-unverifiable",), False, active_container)
                if policy.violations:
                    lines += [f"share-violation {v}" for v in policy.violations]
                    return Ended((*lines, "request-read no"), ("vm-shares-host-files",), False, None)

                # 3. Only now read the bounded request: unbuffered, so no buffered object is left to
                # flush or to block at exit.
                try:
                    limits = frame_limits.read()
                except (OSError, ValueError):
                    return Ended((*lines, "request-read no"), ("frame-limits-unreadable",), False, None)
                try:
                    fd = 0 if a.request == "-" else os.open(a.request, os.O_RDONLY | os.O_CLOEXEC)
                    try:
                        request_stat = os.fstat(fd)
                        if stat.S_ISREG(request_stat.st_mode):
                            unread = request_stat.st_size - os.lseek(fd, 0, os.SEEK_CUR)
                            if unread > limits.request:
                                return Ended((*lines, f"request-read no {unread}"), ("request-too-large",), False, None)
                        chunks: list[bytes] = []
                        size = 0
                        while size <= limits.request:
                            chunk = os.read(fd, min(1 << 16, limits.request + 1 - size))
                            if not chunk:
                                break
                            chunks.append(chunk)
                            size += len(chunk)
                        request = b"".join(chunks)
                    finally:
                        if fd != 0:
                            os.close(fd)
                except OSError:
                    return Ended((*lines, "request-read no"), ("request-unreadable",), False, None)
            if len(request) > limits.request:
                return Ended((*lines, "request-read no"), ("request-too-large",), False, None)
            lines.append(f"request-read yes {len(request)}")

            # 4. One hardened container, under the time left, which is also the guest's deadline.
            stage = "running"
            left_ms = max(1, int((deadline_at - time.monotonic()) * 1000))
            # With --rm the CLI waits for probe removal before exiting, freeing the name.
            # A lingering probe would make the guest fail closed (name in use, exit 125),
            # and cleanup would still remove it by name.
            active_container = begin_spawn()
            cmd = ["run", "--rm", "-i", "--name", active_container, "--pull", "never", "--read-only", "--network", "none",
                   "--user", "65534:65534", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
                   "--ipc", "private", "--pids-limit", "64", "--cpus", "1", "--memory", "8g", "--memory-swap", "8g",
                   "--tmpfs", "/scratch:rw,noexec,nosuid,nodev,size=16m,mode=1777", "--log-driver", "none",
                   "--entrypoint", GUEST_LAUNCHER, a.image_ref,
                   "--container", "--image", "/arta", "--image-digest", a.closer_digest, "--program", a.program,
                   "--request", "-", "--reply", "-", "--deadline-ms", str(left_ms)]
            try:
                call = docker(cmd, timeout=max(1.0, deadline_at + GUEST_GRACE_S - time.monotonic()), input=request)
            except subprocess.TimeoutExpired:
                return Ended(tuple(lines), ("deadline",), False, active_container)
            except OSError:
                return Ended(tuple(lines), ("container-unavailable",), False, active_container)
            # A killed CLI or Docker's own failure (125) need not have waited for --rm.
            if call.returncode >= 0 and call.returncode != 125:
                active_container = None

            # 5. The guest's report, judged as the dispatcher judges any report: complete only with
            # one outcome line, `outcome complete`, and no cause.
            stage = "replying"
            guest = report_lines(call.stderr)
            lines += [f"guest {line}" for line in guest]
            lines.append(f"container-exit {call.returncode}")
            causes: list[str] = []
            outcome = report_outcome(guest)
            if outcome is None:
                causes.append("guest-report-malformed")
            reported = outcome == "complete" and not report_values(guest, "cause")
            complete = reported and call.returncode == 0 and len(call.stdout) <= limits.reply
            if not complete:
                causes.append("guest-incomplete")
            if reported != (call.returncode == 0):
                causes.append("guest-status-inconsistent")
            if complete:
                # 6. The reply, within OUTPUT_GRACE_S of the run's end or the deadline, the later.
                with alarm_at(max(deadline_at, time.monotonic()) + OUTPUT_GRACE_S):
                    try:
                        if reply_fd is not None:
                            write_all(reply_fd, call.stdout)
                        else:
                            out = os.open(a.reply, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_CLOEXEC, 0o600)
                            try:
                                write_all(out, call.stdout)
                            finally:
                                os.close(out)
                    except OSError:
                        causes.append("reply-unwritable")
            return Ended(tuple(lines), tuple(causes), complete and not causes, active_container)
        finally:
            # Close cancellation and disarm the current phase before handling its stop or returning.
            # Either signal may arrive during this transition. Each can raise at most once here.
            while True:
                try:
                    accepting_cancel = False
                    disarm_alarm()
                    break
                except Interrupted:
                    continue
    except Interrupted as stop:
        if stage == "acquiring":
            return Ended((*lines, "request-read no"), (stop.cause,), False, active_container)
        if stage == "running":
            return Ended(tuple(lines), (stop.cause,), False, active_container)
        unwritten = ("reply-unwritable",) if isinstance(stop, DeadlineReached) else ()
        return Ended(tuple(lines), (stop.cause, *unwritten), False, active_container)


def main() -> int:
    """Run one call (`run`), remove the container a stop left, and write the report once, within
    its own grace."""
    ap = argparse.ArgumentParser(description="macOS closer launcher (R-2 §3)")
    ap.add_argument("--image-ref", required=True)
    ap.add_argument("--closer-digest", required=True)
    ap.add_argument("--program", required=True)
    ap.add_argument("--request", required=True, help="FILE, or - for stdin")
    ap.add_argument("--reply", required=True, help="FILE, or - for stdout")
    ap.add_argument("--deadline-ms", type=int, default=600000)
    ap.add_argument("--protect", action="append", default=[])
    a = ap.parse_args()
    deadline_at = time.monotonic() + min(MAX_DEADLINE_MS, max(0, a.deadline_ms)) / 1000
    # As arta-launch does: the payload keeps the original stdout, and the report goes to stderr, so
    # no report line can reach the payload stream.
    reply_fd = None
    if a.reply == "-":
        sys.stdout.flush()
        reply_fd = os.dup(sys.stdout.fileno())
        os.dup2(sys.stderr.fileno(), sys.stdout.fileno())
    # A late alarm can interrupt run's cancellation handler. Keep track of whether
    # either docker run began, even if that handler never returns an Ended.
    name = f"arta-closer-{uuid.uuid4().hex}"
    spawned = False

    def begin_spawn() -> str:
        nonlocal spawned
        spawned = True
        return name

    signal.signal(signal.SIGALRM, signal.SIG_IGN)
    try:
        ended = run(a, deadline_at, reply_fd, begin_spawn)
    except Interrupted as stop:
        ended = Ended(report_header(a), (stop.cause,), False, name if spawned else None)
    lines = list(ended.lines)
    if ended.leftover is not None:
        lines.append(f"container-removed {remove_container(ended.leftover)}")
    try:
        with alarm_at(time.monotonic() + OUTPUT_GRACE_S):
            write_all(sys.stdout.fileno(), report_text(lines, ended.causes, ended.complete))
    except (DeadlineReached, OSError):
        return 2
    return 0 if ended.complete else 2


if __name__ == "__main__":
    sys.exit(main())
