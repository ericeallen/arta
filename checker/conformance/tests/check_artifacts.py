# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Integration controls using genuine Lake artifacts from two builds.

Run from checker/conformance with python3 -m tests.check_artifacts.
"""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from conformance import run as runner
from conformance.cases import Pin, parse_pin
from conformance.codec import Refusal
from conformance.judge import RELEASE
from conformance.record import Side
from scripts.frozen_corpus import INDEX, OUTPUT
from tests.test_cases import ROOT, arta_lean_pin, list_cases, run, sample
from tests.test_record import at, encode


class Artifacts(unittest.TestCase):
    def test_old_module_and_shared_library_beside_current_traces_are_inconclusive(self) -> None:
        cache = ROOT.parent / ".cache"
        cache.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="arta-artifact-control-", dir=cache) as scratch:
            self.check_swap(Path(scratch).resolve())

    def check_swap(self, work: Path) -> None:
        checker = work / "checker"
        checker.mkdir()
        (checker / "lakefile.toml").write_text(
            'name = "artifact_control"\ndefaultTargets = ["Book"]\n\n[[lean_lib]]\nname = "Book"\n'
            'precompileModules = true\ndefaultFacets = ["leanArts", "shared"]\n')
        toolchain = (ROOT.parent / "lean-toolchain").read_text()
        (checker / "lean-toolchain").write_text(toolchain)
        (checker / ".gitignore").write_text(".lake/\n")
        # The pin holds the digests of these two. Neither has a part in this control.
        for file in (OUTPUT, INDEX):
            (checker / file).parent.mkdir(parents=True, exist_ok=True)
            (checker / file).write_text(f"{file}\n")
        source = checker / "Book.lean"
        source.write_text("def answer : Nat := 1\n")
        self.build(checker)
        lib = checker / ".lake/build/lib"
        shared = sorted(path for path in lib.rglob("*") if path.suffix in {".dylib", ".so", ".dll"})
        self.assertTrue(any(path.parent == lib for path in shared), shared)
        artifacts = [lib / "lean/Book.olean", *shared]
        old = {path: path.read_bytes() for path in artifacts}
        source.write_text("def answer : Nat := 2\n")
        self.build(checker)

        case = sample()
        case["runs"] = [run(case, 0)]
        authored = checker / str(case["text"])
        authored.parent.mkdir(parents=True)
        authored.write_bytes((ROOT.parent / str(case["text"])).read_bytes())
        case_file = work / "cases" / str(case["id"]) / "case.json"
        case_file.parent.mkdir(parents=True)
        case_file.write_bytes(encode(case))
        list_cases(work / "cases", str(case["id"]))
        runner._git(checker, "init", "--quiet")
        runner._git(checker, "add", ".")
        runner._git(checker, "-c", "user.name=Artifact Control", "-c", "user.email=control@example.invalid",
                    "commit", "--quiet", "-m", "Pin the current version of the book")

        executable = checker / ".lake/build/bin/arta-lean"
        executable.parent.mkdir(exist_ok=True)
        called = work / "called"
        adapter = work / "adapter"
        for script in (executable, adapter):
            script.write_text(f"#!{sys.executable}\nfrom pathlib import Path\n"
                              f"Path({str(called)!r}).touch()\nraise SystemExit(1)\n")
            script.chmod(0o700)
        pin_file = work / "pin.json"
        digests = {field: hashlib.sha256((checker / file).read_bytes()).hexdigest() for field, file in
                   (("lakeManifestSha256", "lake-manifest.json"), ("bookDataSha256", OUTPUT),
                    ("signatureSha256", INDEX))}
        pin_bytes = encode({
            **arta_lean_pin(), "checkerDirectory": str(checker),
            "sourceCommit": runner._git(checker, "rev-parse", "HEAD"),
            "leanToolchain": toolchain.strip(),
            **digests,
            "executables": [{"role": role, "path": str(path),
                             "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
                            for role, path in (("artaLean", executable), ("adapter", adapter))],
        })
        pin_file.write_bytes(pin_bytes)
        pin = parse_pin(pin_bytes)
        assert isinstance(pin, Pin), pin
        pinned = runner.Pinned(pin, pin_file, hashlib.sha256(pin_bytes).hexdigest())
        wrong_checkout = replace(pinned, pin=replace(pin, source_commit="0" * 40))
        with self.assertRaisesRegex(Refusal, "expected source commit"):
            runner._verify_checker(wrong_checkout)

        for artifact in artifacts:
            with self.subTest(artifact=artifact.name):
                self.check_one_swap(artifact, old[artifact], checker, pinned, called, work)
        runner._verify_checker(pinned)

    def check_one_swap(self, artifact: Path, old: bytes, checker: Path, pinned: runner.Pinned,
                       called: Path, work: Path) -> None:
        current = artifact.read_bytes()
        self.assertNotEqual(old, current)
        trace = artifact.with_suffix(".trace" if artifact.suffix == ".olean" else artifact.suffix + ".trace")
        cached_hash = artifact.with_suffix(artifact.suffix + ".hash")
        metadata = (trace.read_bytes(), cached_hash.read_bytes())
        artifact.write_bytes(old)
        try:
            self.assertEqual((trace.read_bytes(), cached_hash.read_bytes()), metadata)
            self.build(checker, "--no-build")
            self.assertEqual(artifact.read_bytes(), old)
            self.assertEqual((trace.read_bytes(), cached_hash.read_bytes()), metadata)
            print(f"Lake accepted the swapped {artifact.name} with current metadata", flush=True)

            output = io.StringIO()
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(io.StringIO()):
                status = runner._run_cases(runner.Pair({Side.ARTA_LEAN: pinned}, (), {}), work / "cases",
                                           RELEASE.parse("0.4.0", "$"), None, work)
            result = json.loads(output.getvalue())
            self.assertEqual((status, result["decision"]), (1, "inconclusive"), result)
            cause = str(at(result, "runs", 0, "cause"))
            self.assertIn("artifact differs from the Lake trace", cause)
            self.assertIn(artifact.name, cause)
            self.assertFalse(called.exists())
        finally:
            artifact.write_bytes(current)

    def build(self, checker: Path, *options: str) -> None:
        result = runner._command(["lake", "build", *options], checker)
        runner._require_success(result, "Lake control build")
        message = b"All targets up-to-date" if "--no-build" in options else b"completed successfully"
        self.assertIn(message, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
