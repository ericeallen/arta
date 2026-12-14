"""Structural headings and Lake-free checker runs on an isolated kernel installation."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_verdict import ROOT, check, installation


class LakeTargets(unittest.TestCase):
    package = ROOT / ".cache/arta-kernel"
    binary = package / "bin/arta-kernel"
    fixtures = package / "fixtures"

    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.headings = self.work / "headings.json"

    def test_no_lake(self) -> None:
        self.headings.write_text('[{"theorem":["KernelTest","first"]}]')
        book = self.fixtures / "valid.ndjson"
        for profile in ("con-ron", "con-leche"):
            with self.subTest(profile=profile):
                root = self.work / profile
                binary = installation(root, self.binary, profile)
                tools = root / "toolchain"
                tools.unlink()  # Replace this test installation's symlink with its own toolchain.
                (tools / "bin").mkdir(parents=True)
                lake = tools / "bin/lake"
                starts = lake.with_name("lake.starts")
                # The driver's Linux mount is read-only. Every child start also has a
                # progress line, and this stub reports its invocation on its error pipe.
                lake.write_text('#!/bin/sh\necho "unexpected Lake start $*" >&2\n'
                                'echo "$*" >> "${0%/*}/lake.starts"\nexit 79\n')
                lake.chmod(0o755)
                probe = subprocess.run([lake, "control"], capture_output=True, timeout=5)
                self.assertEqual((probe.returncode, starts.read_text()), (79, "control\n"))
                self.assertIn(b"unexpected Lake start control", probe.stderr)
                starts.write_text("")
                report = check(binary, [self.headings, book, book], 0, f"Lake-free {profile}")
                self.assertEqual(starts.read_text(), "")
                self.assertNotIn(b"unexpected Lake start", report)
                self.assertNotIn(b"Checking Lake comparator\n", report)
                self.assertNotIn(b"Checking paranoid replay\n", report)
                self.assertIn(b"Checking con-agua\n", report)
                self.assertIn(f"Checking {profile}\n".encode(), report)

    def test_definition_value(self) -> None:
        self.headings.write_text('[{"definition":["KernelTest","flag"]}]')
        challenge = self.fixtures / "ref-flag.ndjson"
        for profile in ("con-ron", "con-leche"):
            binary = installation(self.work / profile, self.binary, profile)
            for case_id, solution, code, reason in (
                ("KERNEL-DEFINITION-ONLY", challenge, 0, ""),
                ("KERNEL-WRONG-DEFINITION", self.fixtures / "other-flag.ndjson", 1,
                 "statement or interface record differs: KernelTest.flag"),
            ):
                with self.subTest(profile=profile, case=case_id):
                    report = check(binary, [self.headings, challenge, solution], code, f"{case_id} {profile}", reason)
                    self.assertIn(b"Checking con-agua\n", report)
                    self.assertIn(f"{profile}: accepted ".encode(), report)
                    print(f"PASS {case_id} {profile}", flush=True)

    def test_unrepresentable_theorem(self) -> None:
        # One interned name supplies the theorem and every reference to it in each export.
        def renamed(source: str) -> Path:
            original = (self.fixtures / source).read_bytes()
            old = b'"str":"second"'
            self.assertEqual(original.count(old), 1)
            output = self.work / source
            output.write_bytes(original.replace(old, '"str":"bad»name"'.encode()))
            return output

        book, changed = renamed("valid.ndjson"), renamed("other.ndjson")
        self.headings.write_text(json.dumps([{"theorem": ["KernelTest", n]} for n in ("first", "bad»name")]))
        for mode, inventory in (("combined", []), ("separate", [book])):
            with self.subTest(mode=mode):
                check(self.binary, [self.headings, book, book, *inventory], 0, f"{mode} structural name")
                check(self.binary, [self.headings, book, changed, *inventory], 1,
                      f"{mode} changed statement under the same structural name", "bad»name")
                print(f"PASS KERNEL-UNREPRESENTABLE-NAME {mode}", flush=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
