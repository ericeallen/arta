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
exit status that agrees with it. On timeout or cancellation it removes the container. It writes
a line-oriented report in UTF-8, whatever the locale, showing each mount field in the kernel's octal
escapes, and exits 0 (complete transport) or 2 (no verdict).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import stat
import subprocess
import sys
import uuid
from dataclasses import dataclass
from pathlib import Path, PurePosixPath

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


def docker(args: list[str], timeout: int = DOCKER_TIMEOUT, input: bytes | None = None) -> subprocess.CompletedProcess[bytes]:
    """Run the Docker CLI. Its stdin is `input` or nothing, never the launcher's own stdin, which
    may hold the request."""
    return subprocess.run(["docker", *args], capture_output=True, timeout=timeout, check=False, input=input,
                          stdin=subprocess.DEVNULL if input is None else None)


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


def report(lines: list[str], causes: list[str], complete: bool) -> int:
    """Write the report in UTF-8, never through the locale's encoder, and return the exit status."""
    out = [*lines, *(f"cause {c}" for c in causes), f"outcome {'complete' if complete else 'no-verdict'}"]
    sys.stdout.buffer.write("".join(f"{line}\n" for line in out).encode("utf-8", "backslashreplace"))
    sys.stdout.buffer.flush()
    return 0 if complete else 2


def main() -> int:
    ap = argparse.ArgumentParser(description="macOS closer launcher (R-2 §3)")
    ap.add_argument("--image-ref", required=True)
    ap.add_argument("--closer-digest", required=True)
    ap.add_argument("--program", required=True)
    ap.add_argument("--request", required=True, help="FILE, or - for stdin")
    ap.add_argument("--reply", required=True, help="FILE, or - for stdout")
    ap.add_argument("--deadline-ms", type=int, default=600000)
    ap.add_argument("--protect", action="append", default=[])
    a = ap.parse_args()
    # As arta-launch does: the payload keeps the original stdout, and the report (everything this
    # program prints) goes to stderr, so no report line can reach the payload stream.
    reply_out = os.fdopen(os.dup(sys.stdout.fileno()), "wb") if a.reply == "-" else None
    if reply_out is not None:
        sys.stdout.flush()
        os.dup2(sys.stderr.fileno(), sys.stdout.fileno())
    lines = ["arta-launch-macos 1", f"image {a.image_ref}", f"program {a.program}"]
    causes: list[str] = []
    if not re.fullmatch(r"[a-z0-9._/:-]+@sha256:[0-9a-f]{64}", a.image_ref) or not re.fullmatch(r"[0-9a-f]{64}", a.closer_digest) \
            or not re.fullmatch(r"[a-z0-9-]+", a.program):
        return report(lines, ["bad-arguments"], False)

    # 1. The container engine and the pinned image, by digest, without pulling.
    try:
        info = docker(["info", "--format", "{{json .}}"])
        image = docker(["image", "inspect", a.image_ref, "--format", "{{.Id}}"]) if info.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired):
        info, image = None, None
    if info is None or info.returncode != 0:
        lines.append("engine unavailable")
        return report(lines + ["request-read no"], ["container-unavailable"], False)
    if image is None or image.returncode != 0:
        lines.append("image absent")
        return report(lines + ["request-read no"], ["image-unavailable"], False)
    engine = json.loads(info.stdout)
    lines.append(f"engine {engine.get('ServerVersion')} {engine.get('OperatingSystem')} {engine.get('Architecture')} "
                 f"kernel {engine.get('KernelVersion')}")

    # 2. The VM's effective file sharing, read from the VM's own mount table.
    try:
        probe = docker(["run", "--rm", "--pull", "never", "--network", "none", "--privileged", "--pid", "host",
                        "--entrypoint", "nsenter", a.image_ref, "-t", "1", "-m", "cat", "/proc/self/mounts"])
        mounts = probe.stdout if probe.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired):
        mounts = None
    policy = evaluate(mounts, [str(Path.home()), *a.protect])
    lines.append(f"vm-shares {' '.join(shown(sh.target) for sh in policy.shares) if policy.shares else '(none)'}")
    lines.append("eci unverified")
    if not policy.verifiable:
        return report(lines + ["request-read no"], ["isolation-profile-unverifiable"], False)
    if policy.violations:
        lines += [f"share-violation {v}" for v in policy.violations]
        return report(lines + ["request-read no"], ["vm-shares-host-files"], False)

    # 3. Only now read the bounded request and run one hardened container.
    try:
        limits = frame_limits.read()
    except (OSError, ValueError):
        return report(lines + ["request-read no"], ["frame-limits-unreadable"], False)
    try:
        with sys.stdin.buffer if a.request == "-" else open(a.request, "rb") as f:
            request_stat = os.fstat(f.fileno())
            if stat.S_ISREG(request_stat.st_mode) and f.seekable():
                unread = request_stat.st_size - f.tell()
                if unread > limits.request:
                    return report(lines + [f"request-read no {unread}"], ["request-too-large"], False)
            request = f.read(limits.request + 1)
    except OSError:
        return report(lines + ["request-read no"], ["request-unreadable"], False)
    if len(request) > limits.request:
        return report(lines + ["request-read no"], ["request-too-large"], False)
    lines.append(f"request-read yes {len(request)}")
    name = f"arta-closer-{uuid.uuid4().hex[:12]}"
    cmd = ["run", "--rm", "-i", "--name", name, "--pull", "never", "--read-only", "--network", "none",
           "--user", "65534:65534", "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
           "--ipc", "private", "--pids-limit", "64", "--cpus", "1", "--memory", "8g", "--memory-swap", "8g",
           "--tmpfs", "/scratch:rw,noexec,nosuid,nodev,size=16m,mode=1777", "--log-driver", "none",
           "--entrypoint", GUEST_LAUNCHER, a.image_ref,
           "--container", "--image", "/arta", "--image-digest", a.closer_digest, "--program", a.program,
           "--request", "-", "--reply", "-", "--deadline-ms", str(a.deadline_ms)]
    cancelled = False

    def cancel(_sig: int, _frame: object) -> None:
        nonlocal cancelled
        cancelled = True
        raise KeyboardInterrupt

    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, cancel)
    try:
        run = docker(cmd, timeout=a.deadline_ms // 1000 + 120, input=request)
    except (KeyboardInterrupt, subprocess.TimeoutExpired):
        docker(["rm", "-f", name])
        gone = docker(["container", "inspect", name]).returncode != 0
        lines.append(f"container-removed {'yes' if gone else 'no'}")
        return report(lines, ["cancelled" if cancelled else "deadline"], False)
    guest = report_lines(run.stderr)
    lines += [f"guest {line}" for line in guest]
    lines.append(f"container-exit {run.returncode}")
    # The guest's report is judged as the dispatcher judges any report: complete only with one
    # outcome line, `outcome complete`, and no cause.
    outcome = report_outcome(guest)
    if outcome is None:
        causes.append("guest-report-malformed")
    reported = outcome == "complete" and not report_values(guest, "cause")
    complete = reported and run.returncode == 0 and len(run.stdout) <= limits.reply
    if not complete:
        causes.append("guest-incomplete")
    if reported != (run.returncode == 0):
        causes.append("guest-status-inconsistent")
    if complete:
        try:
            if reply_out is None:
                Path(a.reply).write_bytes(run.stdout)
            else:
                reply_out.write(run.stdout)
                reply_out.flush()
        except OSError:
            causes.append("reply-unwritable")
    return report(lines, causes, complete and not causes)


if __name__ == "__main__":
    sys.exit(main())
