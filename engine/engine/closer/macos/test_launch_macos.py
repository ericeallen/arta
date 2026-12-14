"""The isolation-profile decision of the macOS launcher, on fixed VM mount tables."""
import os
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
import uuid
from pathlib import Path
from typing import BinaryIO
from unittest.mock import PropertyMock, patch

# Keep the standalone test command usable from the launcher's directory.
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from engine.closer import limits as frame_limits
from engine.closer.macos import launch_macos
from engine.closer.macos.launch_macos import (LOCAL_TYPES, Mount, Policy as Profile, evaluate, mount_table,
                                              report_outcome, report_values, shown, unescape)

ROOT = "overlay / overlay rw 0 0\n"
FIXTURE_HOME = Path("/Users", "sample")
USERS = ("virtiofs0 /run/host_virtiofs/Users virtiofs.virtiofs0 rw 0 0\n"
         "/run/host_mark/Users /host_mnt/Users fakeowner rw 0 0\n")
TMP = "virtiofs3 /run/host_virtiofs/tmp virtiofs.virtiofs3 rw 0 0\n"
INSIDE = f"virtiofs5 /run/host_virtiofs{FIXTURE_HOME}/Code/x virtiofs.virtiofs5 rw 0 0\n"
# Lima and Colima mount the host's /Users directly, outside every known share root.
OUTSIDE = "virtiofs0 /Users virtiofs rw 0 0\n"
GRPC_OUTSIDE = "grpcfuse /mnt/anything fuse.grpcfuse rw 0 0\n"
# Other sharing types, each mounted outside every share root.
NINE_P = "mount0 /mnt/lima 9p rw,trans=virtio 0 0\n"
SSHFS = "host:/Users /mnt/sshfs fuse.sshfs rw 0 0\n"
ROSETTA = "rosetta-mount /run/rosetta fuse.rosetta-mount ro 0 0\n"
SYNCED = "/run/mutagen-file-shares-mark /run/mutagen-file-shares selfowner rw 0 0\n"
NFS = "host:/Users /mnt/nfs nfs4 rw 0 0\n"
SMB = "//host/Users /mnt/smb cifs rw 0 0\n"
# Bare FUSE, block-device FUSE and the VirtualBox, Parallels and VMware shared folders, each
# sharing /Users. The old prefix rule ("fuse.") admitted all five.
BARE_SHARES = tuple(f"hostshare /Users {t} rw 0 0\n" for t in ("fuse", "fuseblk", "vboxsf", "prl_fs", "vmhgfs"))
# Not shares: FUSE's control filesystem and the kernel's own pseudo-filesystems.
KERNEL = ("fusectl /sys/fs/fuse/connections fusectl rw 0 0\n"
          "proc /proc proc rw 0 0\nsysfs /sys sysfs rw 0 0\ntmpfs /run tmpfs rw 0 0\n")
# Unlisted sharing types. Each gives no verdict, naming its type.
UNLISTED = ("coda", "smbfs", "afs", "ceph", "lustre", "orangefs", "davfs", "virtio_fs", "hgfs")
# Written here independently of the launcher's list: every file-system type known to carry host
# files into a VM, with the FUSE subtypes the kernel appends; and the local types a Linux VM mounts
# for itself, which must not cost a verdict.
SHARING = ("virtiofs", "virtiofs.virtiofs0", "fuse", "fuse.sshfs", "fuse.grpcfuse", "fuse.vmhgfs-fuse",
           "fuse.prl_fsd", "fuseblk", "fuseblk.ntfs-3g", "fakeowner", "selfowner", "osxfs", "9p", "vboxsf",
           "prl_fs", "vmhgfs", "nfs", "nfs4", "cifs", "smb3", *UNLISTED)
NOT_SHARING = ("fusectl", "proc", "sysfs", "tmpfs", "devtmpfs", "devpts", "mqueue", "cgroup2", "overlay", "ext4",
               "squashfs", "securityfs", "debugfs", "tracefs", "bpf", "binfmt_misc", "configfs", "hugetlbfs")
ESCAPED = "virtiofs7 /run/host_virtiofs/My\\040Files virtiofs.virtiofs7 rw 0 0\n"
PROTECT = [str(FIXTURE_HOME), str(FIXTURE_HOME / "Code" / "arta")]
NBSP, NEL = "\u00a0", "\u0085"
# The kernel escapes only space, tab, newline and backslash, so any
# other space or line separator is part of a field. Each table is one share, (target, type), that a
# general-purpose splitter missed. In some cases the field it read as the type was a local type's name.
SPACED = {
    f"virtiofs0 /Volumes/My{NBSP}Drive virtiofs rw 0 0\n": (f"/Volumes/My{NBSP}Drive", "virtiofs"),
    "virtiofs0 /Volumes/資料\u3000共有 virtiofs rw 0 0\n": ("/Volumes/資料\u3000共有", "virtiofs"),
    "virtiofs0 /mnt/a\u202fb 9p rw,trans=virtio 0 0\n": ("/mnt/a\u202fb", "9p"),
    "grpcfuse /mnt/a\u1680b fuse.grpcfuse rw 0 0\n": ("/mnt/a\u1680b", "fuse.grpcfuse"),
    f"//host/My{NBSP}Share /mnt/smb cifs rw 0 0\n": ("/mnt/smb", "cifs"),
    "virtiofs0 /mnt/a\u2028b virtiofs rw 0 0\n": ("/mnt/a\u2028b", "virtiofs"),
    f"virtiofs0 /mnt/Backup{NBSP}ext4 virtiofs rw 0 0\n": (f"/mnt/Backup{NBSP}ext4", "virtiofs"),
    f"virtiofs0 /Volumes/scratch{NBSP}tmpfs virtiofs rw 0 0\n": (f"/Volumes/scratch{NBSP}tmpfs", "virtiofs"),
    f"my{NBSP}share{NBSP}overlay /mnt/t virtiofs rw 0 0\n": ("/mnt/t", "virtiofs"),
    f"host0 /mnt/x{NBSP}proc 9p rw,trans=virtio 0 0\n": (f"/mnt/x{NBSP}proc", "9p"),
    f"virtiofs0 /mnt/a{NBSP}ext4{NBSP}rw{NEL}b{NBSP}c{NBSP}ext4 virtiofs rw 0 0\n":
        (f"/mnt/a{NBSP}ext4{NBSP}rw{NEL}b{NBSP}c{NBSP}ext4", "virtiofs"),
    f"grpc{NBSP}fuse{NBSP}ext4 /run/host_virtiofs/Users fakeowner rw 0 0\n": ("/run/host_virtiofs/Users", "fakeowner"),
}
# Lines the kernel never writes, each of which makes the table unverifiable.
UNGRAMMATICAL = ("tmpfs\t/run tmpfs rw 0 0\n", "tmpfs  /run tmpfs rw 0 0\n", "tmpfs /run tmpfs rw 0\n",
                 "tmpfs /run tmpfs rw 0 0 0\n", "tmpfs /run tmpfs rw 0 1\n", "tmpfs /r\\un tmpfs rw 0 0\n",
                 "tmpfs /r\\400 tmpfs rw 0 0\n", "tmpfs /r\\04 tmpfs rw 0 0\n", "tmpfs /run tmpfs rw 0 0\r\n",
                 "host /mnt nfs  0 0\n", "host /mnt nfs relatime,rw 0 0\n", "host /mnt nfs rwx 0 0\n",
                 "\n", "tmpfs /run tmpfs rw 0 0")


def check(table: str) -> Profile:
    """The profile check on a table written as text, which the kernel writes in UTF-8."""
    return evaluate(table.encode(), PROTECT)


def kernel_escaped(field: bytes) -> bytes:
    """A field as the kernel writes it into /proc/self/mounts: space, tab, newline and backslash
    as three octal digits, every other byte as itself."""
    return b"".join(b"\\%03o" % b if b in b" \t\n\\" else bytes([b]) for b in field)


def awkward(rng: random.Random, size: int) -> bytes:
    """Bytes of every kind, weighted towards the ones a parser may mistake for structure."""
    special = b" \t\n\r\x0b\x0c\x1c\x1d\x1e\\" + NBSP.encode() + NEL.encode() + "\u2028\u3000".encode()
    return bytes(rng.choice(special) if rng.randrange(3) == 0 else rng.randrange(1, 256) for _ in range(size))


def point(rng: random.Random) -> bytes:
    """A mount point outside every share root, as the kernel writes it, some parts ending in a
    Unicode space and a local type's name."""
    parts = (b"mnt", b"Users", b"run", b"data", b"x", b"My\\040Files", b"tmp", b"sys", b"tab\\011x", b"\xff\xfe",
             f"a{NBSP}ext4".encode(), f"b{NEL}tmpfs".encode(), "c\u3000proc".encode(), "d\u2028overlay".encode())
    return b"/" + b"/".join(rng.choice(parts) for _ in range(rng.randrange(1, 4)))


class Policy(unittest.TestCase):
    def test_users_share_exposes_home(self) -> None:
        p = check(ROOT + USERS + TMP)
        self.assertTrue(p.verifiable)
        self.assertFalse(p.holds)
        self.assertIn(b"/Users", [s.host for s in p.shares])

    def test_share_inside_protected_tree(self) -> None:
        policy = check(ROOT + INSIDE)
        self.assertFalse(policy.holds)
        self.assertIn(f"overlaps {FIXTURE_HOME}", policy.violations[0])

    def test_share_outside_the_roots_gives_no_verdict(self) -> None:
        # A sharing mount outside the known roots was silently ignored.
        for table in (OUTSIDE, GRPC_OUTSIDE):
            p = check(ROOT + table)
            self.assertTrue(p.verifiable)
            self.assertFalse(p.holds, table)

    def test_every_sharing_type_gives_no_verdict(self) -> None:
        # 9p, any FUSE filesystem, synchronized shares and network shares count too.
        # So do bare FUSE, fuseblk and the three VM shared-folder filesystems.
        for table in (NINE_P, SSHFS, ROSETTA, SYNCED, NFS, SMB, *BARE_SHARES):
            p = check(ROOT + table)
            self.assertTrue(p.verifiable)
            self.assertFalse(p.holds, table)
            self.assertEqual(len(p.shares), 1, table)

    def test_unlisted_sharing_type_gives_no_verdict_naming_it(self) -> None:
        # A type is a share unless it is one of the VM's own local types.
        for fstype in ("coda", "smbfs"):
            p = check(ROOT + f"dav /mnt/dav {fstype} rw 0 0\n")
            self.assertTrue(p.verifiable)
            self.assertFalse(p.holds, fstype)
            self.assertEqual(p.violations, (f"{fstype} at /mnt/dav",))

    def test_sharing_types_are_not_local(self) -> None:
        self.assertFalse({t.encode() for t in SHARING} & LOCAL_TYPES)
        self.assertLessEqual({t.encode() for t in NOT_SHARING}, LOCAL_TYPES)

    def test_spaces_and_separators_belong_to_the_field(self) -> None:
        # Every share is found, whatever spaces or line separators its fields hold.
        for table, (target, fstype) in SPACED.items():
            p = check(ROOT + table)
            self.assertTrue(p.verifiable, table)
            self.assertFalse(p.holds, table)
            self.assertEqual([(s.target, s.fstype) for s in p.shares], [(target.encode(), fstype.encode())], table)

    def test_lines_the_kernel_never_writes_are_unverifiable(self) -> None:
        for line in UNGRAMMATICAL:
            p = check(ROOT + line)
            self.assertFalse(p.verifiable, repr(line))
            self.assertFalse(p.holds, repr(line))
        self.assertTrue(check(ROOT + " /run tmpfs rw 0 0\n").holds)  # an empty device name

    def test_mount_table_reads_back_what_the_kernel_wrote(self) -> None:
        # The rule: the kernel's escaping of any fields, read back, gives the fields.
        rng = random.Random(20261130)
        for _ in range(500):
            mounts = tuple(Mount(awkward(rng, rng.randrange(8)), b"/" + awkward(rng, rng.randrange(12)),
                                 awkward(rng, rng.randrange(1, 6))) for _ in range(rng.randrange(1, 6)))
            table = b"".join(b"%s %s %s %s 0 0\n" % (kernel_escaped(m.source), kernel_escaped(m.target),
                                                     kernel_escaped(m.fstype),
                                                     rng.choice((b"ro", b"rw")) + b"," + kernel_escaped(awkward(rng, 6)))
                             for m in mounts)
            self.assertEqual(mount_table(table), mounts, table)

    def test_report_shows_any_field_as_one_ascii_word(self) -> None:
        self.assertEqual(shown("/a b\\\u00a0\n".encode()), "/a\\040b\\134\\302\\240\\012")
        rng = random.Random(20261130)
        for _ in range(500):
            field = awkward(rng, rng.randrange(20))
            word = shown(field)
            self.assertTrue(all(0x21 <= ord(c) <= 0x7e for c in word), word)
            self.assertEqual(unescape(word.encode()), field)

    def test_generated_tables(self) -> None:
        # The rule, over seeded tables: any mount whose type is not a local one, among any mix of
        # local mounts at any point outside the share roots, fails the profile and is the one share
        # reported; with none, the profile holds. The non-local types are the known sharing types
        # and invented names, since a type nobody listed must cost the verdict too.
        rng = random.Random(20261129)
        local = sorted(LOCAL_TYPES)
        for _ in range(500):
            others = [b"src%d %s %s rw 0 0\n" % (i, point(rng), rng.choice(local)) for i in range(rng.randrange(6))]
            p = evaluate(ROOT.encode() + b"".join(others), PROTECT)
            self.assertTrue(p.holds, others)
            invented = "".join(rng.choice("abcdefghijklmnopqrstuvwxyz0123456789_.") for _ in range(rng.randrange(1, 9)))
            share = (rng.choice(SHARING) if rng.randrange(2) or invented.encode() in LOCAL_TYPES else invented).encode()
            at = rng.randrange(len(others) + 1)
            table = ROOT.encode() + b"".join(others[:at] + [b"host %s %s rw 0 0\n" % (point(rng), share)] + others[at:])
            p = evaluate(table, PROTECT)
            self.assertTrue(p.verifiable, table)
            self.assertFalse(p.holds, table)
            self.assertEqual([s.fstype for s in p.shares], [share], table)

    def test_kernel_filesystems_are_not_shares(self) -> None:
        p = check(ROOT + KERNEL)
        self.assertTrue(p.holds)
        self.assertEqual(p.shares, ())

    def test_any_share_gives_no_verdict(self) -> None:
        # No share is judged harmless by where it is or what it names.
        p = check(ROOT + TMP)
        self.assertFalse(p.holds)
        self.assertEqual([s.host for s in p.shares], [b"/tmp"])

    def test_escaped_mount_point(self) -> None:
        self.assertEqual(unescape(b"/a\\040b\\011c\\134d"), b"/a b\tc\\d")
        p = check(ROOT + ESCAPED)
        self.assertFalse(p.holds)
        self.assertEqual([s.host for s in p.shares], [b"/My Files"])
        self.assertEqual(p.violations, ("virtiofs.virtiofs7 at /run/host_virtiofs/My\\040Files (host /My\\040Files)",))

    def test_no_shares_hold(self) -> None:
        self.assertTrue(check(ROOT).holds)

    def test_unreadable_table_is_unverifiable(self) -> None:
        for table in (None, b"", b"garbage\n", USERS.encode(), b"\xff\n", b"overlay / overlay  0 0\n"):
            p = evaluate(table, PROTECT)
            self.assertFalse(p.verifiable, table)
            self.assertFalse(p.holds, table)


class Launcher(unittest.TestCase):
    """The whole launcher against a stand-in `docker` whose VM shares /Users outside the roots:
    no verdict before the request is read."""

    def test_outside_share_stops_before_the_request(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            fake = Path(d) / "docker"
            fake.write_text("#!/bin/sh\n"
                            "case \"$1\" in\n"
                            "  info) echo '{}' ;;\n"
                            "  image) echo sha256:0 ;;\n"
                            f"  run) printf '{ROOT.strip()}\\n{OUTSIDE.strip()}\\n' ;;\n"
                            "esac\n")
            fake.chmod(0o755)
            request = Path(d) / "request"
            request.write_bytes(b"book bytes")
            env = {**os.environ, "PATH": f"{d}:{os.environ['PATH']}"}
            here = Path(__file__).resolve().parent
            r = subprocess.run([sys.executable, str(here / "launch_macos.py"),
                                "--image-ref", "arta@sha256:" + "0" * 64, "--closer-digest", "0" * 64,
                                "--program", "arta-worker", "--request", str(request),
                                "--reply", str(Path(d) / "reply")], env=env, capture_output=True, text=True)
            self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
            self.assertIn("request-read no", r.stdout)
            self.assertIn("cause vm-shares-host-files", r.stdout)
            self.assertFalse((Path(d) / "reply").exists())

    def test_report_outcome(self) -> None:
        # A report's outcome is the value of its one line whose first word is `outcome`.
        for lines, outcome in (
            (["arta-launch 1", "outcome complete"], "complete"),
            (["outcome no-verdict", "arta-launch 1"], "no-verdict"),
            (["outcome complete", "outcome no-verdict"], None),
            (["outcome complete", "outcome complete"], None),
            (["outcome completed"], None),
            (["outcome complete "], None),
            (["outcome"], None),
            ([], None),
            (["outcomes complete", "outcome\tcomplete", "guest outcome complete", "outcome no-verdict"], "no-verdict"),
        ):
            with self.subTest(lines=lines):
                self.assertEqual(report_outcome(lines), outcome)
        self.assertEqual(report_values(["cause a b", "cause", "causes c", "outcome complete", " cause d"], "cause"),
                         ["a b", ""])


# A stand-in for Docker. Every child the launcher starts before the request is due reads whatever
# stdin it was given, as a child that inherited the launcher's stdin could; the hardened run echoes
# its stdin, the request, back as the reply payload. With PROBED set, the profile probe creates that
# file; with ARGV_LOG set, the hardened run writes its arguments there.
STAND_IN = """#!/bin/sh
case "$1" in
  info) cat > /dev/null; echo '{}' ;;
  image) cat > /dev/null; echo sha256:0 ;;
  run) case "$*" in
         *--privileged*) cat > /dev/null; printf '%s' "$MOUNTS"; [ -z "$PROBED" ] || : > "$PROBED" ;;
         *) [ -z "$ARGV_LOG" ] || printf '%s\\n' "$*" > "$ARGV_LOG"
            cat; printf '%b' "${GUEST_REPORT:-arta-launch 1\\noutcome complete\\n}" >&2 ;;
       esac ;;
esac
"""


class Stdio(unittest.TestCase):
    """`-` as arta-launch and the dispatcher use it. The request comes on stdin, the reply
    payload goes to stdout and the report to stderr."""

    def launch(self, d: Path, mounts: str, stdin: BinaryIO | None = None, input: bytes | None = None,
               locale: dict[str, str] | None = None) -> "subprocess.CompletedProcess[bytes]":
        fake = d / "docker"
        fake.write_text(STAND_IN)
        fake.chmod(0o755)
        env = {**os.environ, "PATH": f"{d}:{os.environ['PATH']}", "MOUNTS": mounts, **(locale or {})}
        here = Path(__file__).resolve().parent
        return subprocess.run([sys.executable, str(here / "launch_macos.py"),
                               "--image-ref", "arta@sha256:" + "0" * 64, "--closer-digest", "0" * 64,
                               "--program", "arta-worker", "--request", "-", "--reply", "-"],
                              env=env, capture_output=True, timeout=60, stdin=stdin, input=input)

    def test_pipes_as_the_dispatcher_runs_them(self) -> None:
        request = b"ARTA request \x00\xff" * 1000
        with tempfile.TemporaryDirectory() as d:
            r = self.launch(Path(d), ROOT, input=request)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout, request)
        report = r.stderr.decode().splitlines()
        self.assertIn(f"request-read yes {len(request)}", report)
        self.assertEqual(report[-1], "outcome complete")
        self.assertFalse([line for line in report if line.startswith("cause ")])

    def test_request_starts_at_the_current_stdin_position(self) -> None:
        request = b"\x00\xffok"
        with tempfile.TemporaryDirectory() as d, tempfile.TemporaryFile() as stdin:
            offset = frame_limits.read().request + 1
            stdin.seek(offset)
            stdin.write(request)
            stdin.seek(offset)
            r = self.launch(Path(d), ROOT, stdin=stdin)
        self.assertEqual((r.returncode, r.stdout), (0, request), r.stderr)
        self.assertIn(f"request-read yes {len(request)}", r.stderr.decode().splitlines())

    def test_oversized_unread_tail_is_refused_before_reading(self) -> None:
        unread = frame_limits.read().request + 1
        with tempfile.TemporaryDirectory() as d, tempfile.TemporaryFile() as stdin:
            stdin.truncate(7 + unread)
            stdin.seek(7)
            r = self.launch(Path(d), ROOT, stdin=stdin)
            self.assertEqual(os.lseek(stdin.fileno(), 0, os.SEEK_CUR), 7)
        self.assertEqual((r.returncode, r.stdout), (2, b""), r.stderr)
        self.assertEqual(r.stderr.decode().splitlines()[-3:],
                         [f"request-read no {unread}", "cause request-too-large", "outcome no-verdict"])

    def test_failed_profile_reads_no_request_byte(self) -> None:
        # The stdin offset is shared with every process that inherits it, so it counts what they read.
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "request"
            path.write_bytes(b"book bytes")
            with path.open("rb") as stdin:
                r = self.launch(Path(d), ROOT + OUTSIDE, stdin=stdin)
                self.assertEqual(os.lseek(stdin.fileno(), 0, os.SEEK_CUR), 0)
        self.assertEqual(r.returncode, 2, r.stderr)
        self.assertEqual(r.stdout, b"")
        self.assertIn("cause vm-shares-host-files", r.stderr.decode().splitlines())

    def test_unlisted_type_is_named_in_the_report(self) -> None:
        # The launcher must identify coda as a nonlocal filesystem.
        with tempfile.TemporaryDirectory() as d:
            r = self.launch(Path(d), ROOT + "dav /mnt/dav coda rw 0 0\n", input=b"book bytes")
        self.assertEqual(r.returncode, 2, r.stderr)
        self.assertEqual(r.stdout, b"")
        report = r.stderr.decode().splitlines()
        self.assertIn("share-violation coda at /mnt/dav", report)
        self.assertIn("cause vm-shares-host-files", report)

    def test_guest_lines_end_at_newline_alone(self) -> None:
        # The guest's report is read in the dispatcher's grammar, where a line ends at "\n" alone. A
        # diagnostic holding any other separator Python knows stays one line, so it cannot supply a
        # completion that the rest of the report contradicts. (The stand-in exits 0 whatever it says.)
        for separator in ("\r", "\v", "\f", "\x1c", "\x1d", "\x1e", "\x85", "\u2028", "\u2029"):
            guest = f"arta-launch 1\\ndiagnostic{separator}outcome complete\\noutcome no-verdict\\n"
            with self.subTest(separator=separator), tempfile.TemporaryDirectory() as d:
                r = self.launch(Path(d), ROOT, input=b"book bytes", locale={"GUEST_REPORT": guest})
                report = r.stderr.decode().split("\n")
                self.assertEqual((r.returncode, r.stdout), (2, b""))
                self.assertIn(f"guest diagnostic{separator}outcome complete", report)
                self.assertEqual(report[-4:], ["cause guest-incomplete", "cause guest-status-inconsistent",
                                               "outcome no-verdict", ""])

    def test_guest_report_has_exactly_one_outcome(self) -> None:
        # The guest's report has one outcome line, as the dispatcher requires of any report,
        # whatever the guest's exit status says. The stand-in exits 0 with each of these reports.
        for outcomes in ("outcome complete\\noutcome no-verdict", "outcome no-verdict\\noutcome complete",
                         "outcome complete\\noutcome complete", "outcome completed", "outcome", ""):
            guest = f"arta-launch 1\\n{outcomes}\\n"
            with self.subTest(outcomes=outcomes), tempfile.TemporaryDirectory() as d:
                r = self.launch(Path(d), ROOT, input=b"book bytes", locale={"GUEST_REPORT": guest})
                report = r.stderr.decode().split("\n")
                self.assertEqual((r.returncode, r.stdout), (2, b""))
                self.assertIn("cause guest-report-malformed", report)
                self.assertEqual(report[-2:], ["outcome no-verdict", ""])

    def test_guest_cause_gives_no_verdict(self) -> None:
        # A cause in the guest's report costs the verdict, as it does in any report the dispatcher
        # reads, even beside one `outcome complete` and an exit status of 0: a diagnostic that arta-launch
        # copied could supply it if the worker inherited a report descriptor.
        for causes in ("cause worker-forged", "cause"):
            guest = f"{causes}\\narta-launch 1\\noutcome complete\\n"
            with self.subTest(causes=causes), tempfile.TemporaryDirectory() as d:
                r = self.launch(Path(d), ROOT, input=b"book bytes", locale={"GUEST_REPORT": guest})
                report = r.stderr.decode().split("\n")
                self.assertEqual((r.returncode, r.stdout), (2, b""))
                self.assertEqual(report[-4:], ["cause guest-incomplete", "cause guest-status-inconsistent",
                                               "outcome no-verdict", ""])

    def test_report_survives_any_locale(self) -> None:
        # A share whose path is not ASCII, under locales that cannot encode it. The report is
        # UTF-8 and shows the path in the kernel's escapes, so it always ends in its outcome.
        for locale in ({"LC_ALL": "en_US.ISO8859-1"}, {"PYTHONIOENCODING": "ascii"}):
            with tempfile.TemporaryDirectory() as d:
                r = self.launch(Path(d), ROOT + "virtiofs0 /run/host_virtiofs/Volumes/資料 virtiofs rw 0 0\n",
                                input=b"book bytes", locale=locale)
            self.assertEqual(r.returncode, 2, r.stderr)
            report = r.stderr.decode().splitlines()
            self.assertIn("share-violation virtiofs at /run/host_virtiofs/Volumes/\\350\\263\\207\\346\\226\\231"
                          " (host /Volumes/\\350\\263\\207\\346\\226\\231)", report)
            self.assertEqual(report[-2:], ["cause vm-shares-host-files", "outcome no-verdict"], locale)
            # A complete run whose guest report is not ASCII: its lines reach the report as UTF-8.
            with tempfile.TemporaryDirectory() as d:
                r = self.launch(Path(d), ROOT, input=b"book bytes",
                                locale={**locale, "GUEST_REPORT": "arta-launch 1\\nnote 資料 →\\noutcome complete\\n"})
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(r.stdout, b"book bytes")
            report = r.stderr.decode().splitlines()
            self.assertIn("guest note 資料 →", report)
            self.assertEqual(report[-1], "outcome complete", locale)


class FrameLimits(unittest.TestCase):
    """The launcher bounds the request by the table's request limit and the reply by its
    reply limit. Measured at each limit and one byte past it, on a copy of the launcher whose table
    sets the two apart, against the stand-in, whose guest replies with the request."""

    def test_each_direction_has_its_own_bound(self) -> None:
        repo = Path(__file__).resolve().parents[3]
        table = frame_limits.Limits(request=2000, reply=1000)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for rel in (Path("engine/closer/macos/launch_macos.py"), Path("engine/closer/limits.py")):
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(repo / rel, root / rel)
            (root / frame_limits.TABLE).parent.mkdir(parents=True)
            (root / frame_limits.TABLE).write_text(frame_limits.render_c(table), encoding="utf-8")
            fake = root / "docker"
            fake.write_text(STAND_IN)
            fake.chmod(0o755)
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "MOUNTS": ROOT,
                   "PYTHONDONTWRITEBYTECODE": "1"}
            for size, cause in ((1000, None), (1001, "guest-incomplete"), (2000, "guest-incomplete"),
                                (2001, "request-too-large")):
                with self.subTest(size=size):
                    request = b"x" * size
                    r = subprocess.run([sys.executable, str(root / "engine/closer/macos/launch_macos.py"),
                                        "--image-ref", "arta@sha256:" + "0" * 64, "--closer-digest", "0" * 64,
                                        "--program", "arta-worker", "--request", "-", "--reply", "-"],
                                       env=env, capture_output=True, timeout=60, input=request)
                    report = r.stderr.decode()
                    if cause is None:
                        self.assertEqual((r.returncode, r.stdout), (0, request), report)
                    else:
                        self.assertEqual((r.returncode, r.stdout), (2, b""), report)
                        self.assertEqual(report_values(report.splitlines(), "cause"), [cause], report)


def full_pipe() -> tuple[int, int]:
    """A pipe whose buffer is full: its read end, which the caller keeps and never reads, and its
    write end, blocking again, for a child's stdout."""
    read_end, write_end = os.pipe()
    os.set_blocking(write_end, False)
    for size in (65536, 4096, 1):
        try:
            while True:
                os.write(write_end, b"x" * size)
        except BlockingIOError:
            pass
    os.set_blocking(write_end, True)
    return read_end, write_end


class Deadlines(unittest.TestCase):
    """Exercise deadlines and signals with a stand-in for Docker. The launcher writes the reply
    to a file and the report to stdout."""

    def start(self, d: Path, args: list[str], stdin: int = subprocess.DEVNULL, stdout: int = subprocess.PIPE,
              environment: dict[str, str] | None = None, stand_in: str = STAND_IN) -> "subprocess.Popen[bytes]":
        fake = d / "docker"
        fake.write_text(stand_in)
        fake.chmod(0o755)
        environ = {**os.environ, "PATH": f"{d}:{os.environ['PATH']}", "MOUNTS": ROOT, "PROBED": str(d / "probed"),
                   **(environment or {})}
        here = Path(__file__).resolve().parent
        return subprocess.Popen([sys.executable, str(here / "launch_macos.py"),
                                 "--image-ref", "arta@sha256:" + "0" * 64, "--closer-digest", "0" * 64,
                                 "--program", "arta-worker", *args],
                                env=environ, stdin=stdin, stdout=stdout, start_new_session=True,
                                stderr=subprocess.PIPE if stdout == subprocess.PIPE else subprocess.DEVNULL)

    def finish(self, launcher: "subprocess.Popen[bytes]", within: float) -> tuple[int, list[str]]:
        """The launcher's status and report, if it exits within `within` seconds; otherwise the test
        fails and the launcher is killed."""
        try:
            out, err = launcher.communicate(timeout=within)
        except subprocess.TimeoutExpired:
            launcher.kill()
            launcher.communicate()
            self.fail(f"the launcher was still running after {within} s")
        return launcher.returncode, out.decode(errors="replace").splitlines() + [err.decode(errors="replace")]

    def probed(self, d: Path) -> None:
        """Waits until the profile probe has run: the launcher has installed its handlers and is
        about to read the request."""
        for _ in range(3000):
            if (d / "probed").exists():
                return
            time.sleep(0.01)
        self.fail("the launcher never ran the profile probe")

    def test_the_request_wait_ends_at_the_deadline(self) -> None:
        # A request FIFO that no writer opens, and a stdin held open with nothing written.
        for source in ("fifo", "stdin"):
            with self.subTest(source=source), tempfile.TemporaryDirectory() as name:
                d = Path(name)
                args = ["--reply", str(d / "reply"), "--deadline-ms", "1000"]
                if source == "fifo":
                    os.mkfifo(d / "request")
                    code, report = self.finish(self.start(d, ["--request", str(d / "request"), *args]), 10)
                else:
                    read_end, write_end = os.pipe()
                    try:
                        launcher = self.start(d, ["--request", "-", *args], stdin=read_end)
                        os.close(read_end)
                        code, report = self.finish(launcher, 10)
                    finally:
                        os.close(write_end)
                self.assertEqual(code, 2, report)
                self.assertEqual(report[-4:-1], ["request-read no", "cause deadline", "outcome no-verdict"])
                self.assertFalse((d / "reply").exists())

    def test_a_signal_ends_the_request_wait(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            os.mkfifo(d / "request")
            launcher = self.start(d, ["--request", str(d / "request"), "--reply", str(d / "reply")])
            self.probed(d)
            launcher.send_signal(signal.SIGTERM)
            code, report = self.finish(launcher, 10)
        self.assertEqual(code, 2, report)
        self.assertEqual(report[-4:-1], ["request-read no", "cause cancelled", "outcome no-verdict"])

    def test_a_second_signal_leaves_one_report(self) -> None:
        # The second signal comes while the first is being handled: it is recorded, not raised.
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            os.mkfifo(d / "request")
            launcher = self.start(d, ["--request", str(d / "request"), "--reply", str(d / "reply")])
            self.probed(d)
            launcher.send_signal(signal.SIGHUP)
            launcher.send_signal(signal.SIGTERM)
            code, report = self.finish(launcher, 10)
        self.assertEqual(code, 2, report)
        self.assertEqual(report_values(report, "outcome"), ["no-verdict"], report)
        self.assertEqual(report_values(report, "cause"), ["cancelled"], report)
        self.assertNotIn("Traceback", report[-1])

    def test_the_reply_wait_ends_after_the_output_grace(self) -> None:
        # A reply FIFO that no reader opens, after a complete guest run: given up 10 s past the deadline.
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            os.mkfifo(d / "reply")
            (d / "request").write_bytes(b"book bytes")
            started = time.monotonic()
            code, report = self.finish(self.start(d, ["--request", str(d / "request"), "--reply", str(d / "reply"),
                                                      "--deadline-ms", "1000"]), 30)
            took = time.monotonic() - started
        self.assertEqual(code, 2, report)
        self.assertIn("cause reply-unwritable", report)
        self.assertIn("cause deadline", report)
        self.assertEqual(report[-2], "outcome no-verdict")
        self.assertLess(took, 25)

    def test_an_unread_report_ends_within_its_grace(self) -> None:
        # The report goes to fd 1 (the reply goes to a file), a pipe already full that is never read.
        # After a stop at the deadline, and after a guest report with a cause, the report's write is
        # given up 10 s after it starts, and the launcher exits 2 (review R2-F1).
        for case in ("request-deadline", "guest-cause"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as name:
                d = Path(name)
                env: dict[str, str] = {}
                if case == "request-deadline":
                    os.mkfifo(d / "request")
                else:
                    (d / "request").write_bytes(b"book bytes")
                    env["GUEST_REPORT"] = "arta-launch 1\\ncause no-readiness\\noutcome no-verdict\\n"
                read_end, write_end = full_pipe()
                try:
                    started = time.monotonic()
                    launcher = self.start(d, ["--request", str(d / "request"), "--reply", str(d / "reply"),
                                              "--deadline-ms", "1000"], stdout=write_end, environment=env)
                    try:
                        code = launcher.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        launcher.kill()
                        launcher.wait()
                        self.fail("the launcher was still running after 30 s")
                    took = time.monotonic() - started
                finally:
                    os.close(read_end)
                    os.close(write_end)
                self.assertEqual(code, 2)
                self.assertLess(took, 25)

    def test_group_signals_during_cleanup(self) -> None:
        # Each cleanup command sends TERM to the launcher's private group before recording
        # completion. A command in that group dies before it can write its marker.
        stand_in = f"""#!{sys.executable}
import os, signal, sys
from pathlib import Path
args = sys.argv[1:]
parent = os.getppid()
root = Path(__file__).parent
if args[0] == 'info':
    print('{{}}')
elif args[0] == 'run':
    if '--privileged' in args:
        print({ROOT!r}, end='')
    else:
        (root / 'guest').write_text(args[args.index('--name') + 1])
        os.kill(parent, signal.SIGHUP)
        signal.alarm(5)
        signal.pause()
elif args[0] in ('rm', 'container'):
    assert os.getpgid(parent) == parent
    os.killpg(parent, signal.SIGTERM)
    (root / args[0]).write_text(args[-1])
    if args[0] == 'container':
        print('Error response from daemon: No such container:', args[-1], file=sys.stderr)
        sys.exit(1)
    print(args[-1])
"""
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            launcher = self.start(d, ["--request", "-", "--reply", str(d / "reply")], stand_in=stand_in)
            code, report = self.finish(launcher, 15)
            self.assertEqual(code, 2, report)
            self.assertEqual(report_values(report, "cause"), ["cancelled"], report)
            for command in ("rm", "container"):
                with self.subTest(command=command):
                    self.assertTrue((d / command).exists(), report)
                    self.assertEqual((d / command).read_text(), (d / "guest").read_text())
            self.assertIn("container-removed yes", report)

    def test_alarm_during_cleanup(self) -> None:
        stand_in = """#!/bin/sh
case "$1" in
  info) echo '{}' ;;
  run) exit 125 ;;
  rm|container) kill -ALRM "$PPID" ;;
esac
"""
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            launcher = self.start(d, ["--request", "-", "--reply", str(d / "reply")], stand_in=stand_in)
            code, report = self.finish(launcher, 10)
            self.assertEqual(code, 2, report)
            self.assertIn("container-removed no", report)
            self.assertEqual(report[-3:], ["cause isolation-profile-unverifiable", "outcome no-verdict", ""])

    def stopped_call(self, *responses: subprocess.CompletedProcess[bytes] | Exception
                     ) -> tuple[list[str], list[list[str]]]:
        """The report and Docker argv for a failed call with the given CLI responses."""
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            request = d / "request"
            request.write_bytes(b"request")
            argv = ["launcher", "--request", str(request), "--reply", str(d / "reply"),
                    "--image-ref", "arta@sha256:" + "0" * 64, "--closer-digest", "0" * 64,
                    "--program", "arta-worker"]
            with (patch.object(launch_macos, "docker", side_effect=responses) as cli,
                  patch.object(sys, "argv", argv), patch.object(signal, "signal"),
                  patch.object(signal, "setitimer"), tempfile.TemporaryFile(mode="w+") as report,
                  patch.object(sys, "stdout", report)):
                self.assertEqual(launch_macos.main(), 2)
                report.seek(0)
                return report.read().splitlines(), [c.args[0] for c in cli.call_args_list]

    def test_stop_escaping_run_still_reports(self) -> None:
        absent = subprocess.CompletedProcess(["docker"], 1, b"", b"")
        with patch.object(launch_macos, "run", side_effect=launch_macos.Cancelled()):
            lines, calls = self.stopped_call(absent, absent)
        self.assertEqual((calls, report_values(lines, "container-removed")), ([], []))
        self.assertEqual(lines[-2:], ["cause cancelled", "outcome no-verdict"])

    def test_stop_escaping_run_after_spawn_with_absent_container(self) -> None:
        info = subprocess.CompletedProcess(["docker"], 0, b"{}", b"")
        name = "arta-closer-" + "0" * 32
        missing = f"Error response from daemon: No such container: {name}\n".encode()
        removal = subprocess.CompletedProcess(["docker"], 0, b"", missing)
        inspection = subprocess.CompletedProcess(["docker"], 1, b"", missing)
        alarm = PropertyMock(side_effect=launch_macos.DeadlineReached)
        with (patch.object(uuid, "uuid4", return_value=uuid.UUID(int=0)),
              patch.object(launch_macos.Cancelled, "cause", alarm)):
            lines, calls = self.stopped_call(info, info, launch_macos.Cancelled(), removal, inspection)
        self.assertEqual(calls[2][0], "run")
        self.assertEqual(calls[2][calls[2].index("--name") + 1], name)
        self.assertEqual(calls[3:], [["rm", "-f", name], ["container", "inspect", name]])
        self.assertEqual(lines[-3:], ["container-removed unknown", "cause deadline", "outcome no-verdict"])

    def test_alarm_inside_cancellation_handler_keeps_the_container(self) -> None:
        info = subprocess.CompletedProcess(["docker"], 0, b"{}", b"")
        mounts = subprocess.CompletedProcess(["docker"], 0, ROOT.encode(), b"")
        for phase, before in (("probe", [info, info]), ("guest", [info, info, mounts])):
            # Reading stop.cause in run's outer handler delivers the pending alarm.
            alarm = PropertyMock(side_effect=launch_macos.DeadlineReached)
            with self.subTest(phase=phase), patch.object(launch_macos.Cancelled, "cause", alarm):
                lines, calls = self.stopped_call(*before, launch_macos.Cancelled(), info, info)
                alarm.assert_called_once_with()
                stopped = calls[len(before)]
                name = stopped[stopped.index("--name") + 1]
                self.assertEqual(calls[len(before) + 1:], [["rm", "-f", name], ["container", "inspect", name]])
                self.assertEqual(lines[-3:], ["container-removed no", "cause deadline", "outcome no-verdict"])

    def test_failed_guest_cli_keeps_the_container(self) -> None:
        info = subprocess.CompletedProcess(["docker"], 0, b"{}", b"")
        mounts = subprocess.CompletedProcess(["docker"], 0, ROOT.encode(), b"")
        for code in (125, -signal.SIGKILL):
            with self.subTest(code=code):
                guest = subprocess.CompletedProcess(["docker"], code, b"", b"")
                lines, calls = self.stopped_call(info, info, mounts, guest, info, info)
                name = calls[3][calls[3].index("--name") + 1]
                self.assertEqual(calls[4:], [["rm", "-f", name], ["container", "inspect", name]])
                self.assertIn(f"container-exit {code}", lines)
                self.assertIn("container-removed no", lines)
                self.assertEqual(lines[-1], "outcome no-verdict")

    def test_absence_alone_cannot_confirm_removal(self) -> None:
        # A create request may still be in flight. Docker rm -f can exit zero on a miss.
        name = "arta-closer-test"
        missing = f"Error response from daemon: No such container: {name}\n".encode()
        acknowledged = f"{name}\n".encode()
        for status, stdout, stderr, diagnostic, expected in (
            (0, b"", missing, missing, "unknown"), (1, b"", missing, missing, "unknown"),
            (0, b"other\n", b"", missing, "unknown"), (0, b"other\n" + acknowledged, b"", missing, "unknown"),
            (0, acknowledged, b"", b"Error: No such container: other", "unknown"),
            (0, acknowledged, b"", b"cannot connect to daemon", "unknown"),
            (0, acknowledged, b"", missing, "yes"),
        ):
            removal = subprocess.CompletedProcess(["docker"], status, stdout, stderr)
            inspection = subprocess.CompletedProcess(["docker"], 1, b"", diagnostic)
            with (self.subTest(removal=removal, inspection=inspection),
                  patch.object(launch_macos, "docker", side_effect=[removal, inspection])):
                self.assertEqual(launch_macos.remove_container(name), expected)

    def test_container_stops(self) -> None:
        info = subprocess.CompletedProcess(["docker"], 0, b"{}", b"")
        mounts = subprocess.CompletedProcess(["docker"], 0, ROOT.encode(), b"")
        timeout = subprocess.TimeoutExpired(["docker", "run"], 60)
        for phase, error, cause in (
            ("probe", launch_macos.Cancelled(), "cancelled"),
            ("probe", launch_macos.DeadlineReached(), "deadline"),
            ("probe", timeout, "isolation-profile-unverifiable"),
            ("guest", OSError("unavailable"), "container-unavailable"),
        ):
            with self.subTest(phase=phase, error=type(error)):
                before = [info, info] if phase == "probe" else [info, info, mounts]
                lines, calls = self.stopped_call(*before, error, info, info)
                self.assertEqual(lines[-2:], [f"cause {cause}", "outcome no-verdict"])
                stopped = calls[len(before)]
                self.assertIn("--name", stopped)
                container = stopped[stopped.index("--name") + 1]
                self.assertEqual(calls[len(before) + 1:], [["rm", "-f", container], ["container", "inspect", container]])
                self.assertIn("container-removed no", lines)
                if phase == "probe":
                    self.assertIn("request-read no", lines)
                    self.assertIn("--privileged", stopped)

    def test_unconfirmed_removal_still_reports_the_stop(self) -> None:
        guest_timeout = subprocess.TimeoutExpired(["docker", "run"], 1)
        info = subprocess.CompletedProcess(["docker"], 0, b"{}", b"")
        mounts = subprocess.CompletedProcess(["docker"], 0, ROOT.encode(), b"")
        for error in (OSError("unavailable"), subprocess.TimeoutExpired(["docker"], 60),
                      subprocess.CompletedProcess(["docker"], -signal.SIGTERM, b"", b""),
                      subprocess.CompletedProcess(["docker"], 1, b"", b"cannot connect to daemon"),
                      subprocess.CompletedProcess(["docker"], 1, b"", b"Error: No such container: other")):
            for removal, inspection in ((error, info), (info, error), (error, error)):
                with self.subTest(removal=removal, inspection=inspection):
                    lines, calls = self.stopped_call(info, info, mounts, guest_timeout, removal, inspection)
                    self.assertEqual([c[0] for c in calls[-2:]], ["rm", "container"])
                    expected = "no" if inspection is info else "unknown"
                    self.assertIn(f"container-removed {expected}", lines)
                    self.assertEqual(lines[-2:], ["cause deadline", "outcome no-verdict"])

    def test_large_deadline_fits_the_timer(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            launcher = self.start(d, ["--request", "-", "--reply", str(d / "reply"),
                                      "--deadline-ms", str(2**63 - 1)])
            code, report = self.finish(launcher, 10)
            self.assertEqual(code, 0, report)
            self.assertIn("outcome complete", report)

    def test_the_guest_gets_the_time_left(self) -> None:
        # The guest's deadline is what remains of the launcher's, not the whole of it again.
        with tempfile.TemporaryDirectory() as name:
            d = Path(name)
            (d / "request").write_bytes(b"book bytes")
            launcher = self.start(d, ["--request", str(d / "request"), "--reply", str(d / "reply"),
                                      "--deadline-ms", "600000"], environment={"ARGV_LOG": str(d / "argv")})
            code, report = self.finish(launcher, 30)
            words = (d / "argv").read_text().split()
            self.assertEqual((d / "reply").stat().st_mode & 0o077, 0)
        self.assertEqual(code, 0, report)
        guest = int(words[words.index("--deadline-ms") + 1])
        self.assertTrue(0 < guest < 600000, guest)


if __name__ == "__main__":
    unittest.main()
