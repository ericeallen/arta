"""Check the Linux link-map grammar and the exact path and content pins on either host."""

import hashlib
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from engine.kernel import check_link
from engine.kernel.check_link import audit, linux_pins, lld_inputs, verify_agua, verify_linux_inputs


def reject_export_parser(objdir: Path, sysroot: Path) -> None:
    """Add the distribution parser to an otherwise accepted native comparator link map."""
    original = (objdir / "kernel.map").read_text()
    archive = sysroot / "lib/lean/libLeanExport.a"
    if platform.system() == "Darwin":
        header = "# Object files:\n"
        changed = original.replace(header, header + f"[99999] {archive}(Parse.o)\n", 1)
    else:
        header = original.splitlines()[0]
        changed = original + " " * header.index("In") + f"{archive}(Parse.o):(.text)\n"
    with tempfile.TemporaryDirectory() as work:
        altered = Path(work) / "kernel.map"
        altered.write_text(changed)
        try:
            audit(objdir, sysroot, link_map=altered)
        except ValueError as error:
            if str(archive) not in str(error):
                raise
        else:
            raise AssertionError("the comparator link admitted the export parser")
    print("Comparator link refused the distribution export parser.")


class LinuxLink(unittest.TestCase):
    def test_input_column(self) -> None:
        link_map = """             VMA              LMA     Size Align Out     In      Symbol
           68904            68904       c0     4 .rodata
           68904            68904       c0     4         /opt/lean/libc++.a(hash.cpp.o):(.rodata)
           68904            68904       c0     1                 std::__1::(anonymous namespace)::small_primes
           689c4            689c4       20     8         <internal>:(.rodata)
           689e4            689e4        4     4         /pilot/Main.o:(.text)
"""
        self.assertEqual(lld_inputs(link_map), {Path("/opt/lean/libc++.a"), Path("/pilot/Main.o")})
        with self.assertRaisesRegex(ValueError, "unrecognized lld input"):
            lld_inputs(link_map.replace("Main.o:(.text)", "Main.o"))

    def test_archive_identity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "libc++.a"
            contents = b"pinned archive"
            archive.write_bytes(contents)
            pins = {archive: hashlib.sha256(contents).hexdigest()}
            verify_linux_inputs({archive}, pins)
            other = Path(tmp) / "other" / archive.name
            other.parent.mkdir()
            other.write_bytes(contents)
            with self.assertRaisesRegex(ValueError, "unlisted Linux link input"):
                verify_linux_inputs({other}, pins)
            archive.write_bytes(contents + b"!")
            with self.assertRaisesRegex(ValueError, "changed Linux link input"):
                verify_linux_inputs({archive}, pins)

    def test_image_pins(self) -> None:
        archive = Path("/opt/lean-4.36.0-rc1/lib/libc++.a")
        self.assertNotEqual(linux_pins("aarch64")[archive], linux_pins("x86_64")[archive])


class AguaPin(unittest.TestCase):
    """Each host family accepts exactly the con-agua executables AGUA_SHA256 lists for it."""

    def test_each_host_family_accepts_only_its_own_executables(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mac, linux = Path(tmp) / "mac", Path(tmp) / "linux"
            mac.write_bytes(b"mach-o harness")
            linux.write_bytes(b"elf harness")
            digest = {path: hashlib.sha256(path.read_bytes()).hexdigest() for path in (mac, linux)}
            with patch.dict(check_link.AGUA_SHA256, {"Darwin": (digest[mac],), "Linux": (digest[linux],)}):
                verify_agua(mac, "Darwin")
                verify_agua(linux, "Linux")
                verify_agua(linux, "FreeBSD")  # every other host uses the Linux list, as the installer does
                for path, system in ((mac, "Linux"), (mac, "FreeBSD"), (linux, "Darwin")):
                    with self.subTest(path=path.name, system=system):
                        with self.assertRaisesRegex(ValueError, f"unrecognized con-agua executable: {digest[path]}"):
                            verify_agua(path, system)

    def test_the_command_refuses_an_unlisted_executable(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            other = Path(tmp) / "other"
            other.write_bytes(b"not a measured harness")
            run = subprocess.run([sys.executable, check_link.__file__, "--agua", str(other)],
                                 capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 1)
        self.assertEqual(run.stderr.strip(),
                         "unrecognized con-agua executable: " + hashlib.sha256(b"not a measured harness").hexdigest())


if __name__ == "__main__":
    if sys.argv[1:2] == ["--reject-parser"]:
        reject_export_parser(Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
    else:
        unittest.main()
