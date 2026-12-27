# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Exercise the runner with real subprocesses and disposable staged inputs."""
from __future__ import annotations

import contextlib
import copy
import gzip
import hashlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from typing import Final
from unittest.mock import patch

from conformance import run as runner
from conformance.cases import CASE_LIST, Case, Edition, Pin, parse_case, parse_pin
from conformance.codec import JSON, Refusal
from conformance.compare import DIFFERENCE
from conformance.judge import RELEASE, Allowance, Decision, Observed, judge, run_key
from conformance.periods import ENGINE_PAGE, CaseTexts, case_texts
from conformance.record import InputRole, Record, Side, parse_record
from fixtures.native import captured_run
from scripts.frozen_corpus import DEFINITION_COMMIT, OUTPUT
from tests.test_cases import PIN, ROOT, SAMPLE, arta_lean_pin, list_cases, sample
from tests.test_record import FIXTURE, at, encode, engine_refusal, put, wrap_capture

ARGS: Final = ("--theorem", "Corpus.Axler.zero_smul", "--proof")


class Runner(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.cases = self.root / "cases"
        self.case_file = self.cases / "zero_smul-statement/case.json"
        self.case_file.parent.mkdir(parents=True)
        list_cases(self.cases, "zero_smul-statement")
        self.work = self.root / "work"
        self.work.mkdir()
        self.reader = self.root / "arta"
        self.observer = self.root / "observer"
        self.adapter = self.root / "adapter"
        self.pin_file = self.root / "pin.json"
        self.replayed = self.root / "replayed.json"
        self.supplied = self.root / "supplied.json"
        self.actual = self.root / "actual.json"
        self.page_bytes = self.root / "page"
        self.operand_bytes = self.root / "operand"

        document = sample()
        document["expected"] = {"reading": {"statement": None, "proof": None}}
        refusal = engine_refusal()
        document["runs"] = [{
            "side": "engine", "invocation": refusal["invocation"],
            "pageForm": "earlyProofRejection", "outcome": "defective",
            "stages": [{"name": "arguments", "status": "stopped"}],
            "diagnostics": refusal["diagnostics"], "lastGoodPrefix": None,
        }]
        self.case_file.write_bytes(encode(document))
        stage = b"the staged page"
        proof = (ROOT.parent / str(document["text"])).read_bytes()
        digest = hashlib.sha256(stage).hexdigest()
        refusal.update(case=document["id"], theorem=document["theorem"], inputs=[
            {"role": "page", "path": "page.arta", "sha256": digest, "observed": None},
            {"role": "proof", "path": "proof.arta", "sha256": hashlib.sha256(proof).hexdigest(),
             "observed": None},
        ])
        put(refusal, ("observerEvidence", "inputDigests"), {
            "page": digest, "proof": hashlib.sha256(proof).hexdigest(),
        })
        self.supplied.write_bytes(encode(refusal))
        self.actual.write_bytes(encode(at(refusal, "native", "engine", "record")))
        self.page_bytes.write_bytes(stage)
        self.operand_bytes.write_bytes(proof)
        peer = captured_run("engine", "malformed")
        install = peer.record["installation"]
        assert isinstance(install, dict)
        self.script(self.reader, f"""
import json, os, sys
from pathlib import Path
Path({str(self.replayed)!r}).write_text(json.dumps(sys.argv[1:]))
if os.environ.get("R3_RUN_FAULT") == "replay":
    record = json.loads({json.dumps(peer.record)!r})
else:
    record = json.loads(Path({str(self.actual)!r}).read_bytes())
print(json.dumps(record))
sys.exit(record["exitCode"])
""")
        self.script(self.observer, "")
        self.script(self.adapter, f"""
import hashlib, json, os, sys, time
from pathlib import Path
args = dict(zip(sys.argv[1::2], sys.argv[2::2], strict=True))
work, output = Path(args["--work"]), Path(args["--out"])
fault = os.environ.get("R3_RUN_FAULT")
while fault == "timeout":
    time.sleep(60)
if fault == "exit":
    sys.exit(1)
if fault == "absent":
    sys.exit(0)
if fault == "invalid":
    output.write_text("invalid")
    sys.exit(0)
record = json.loads(Path({str(self.supplied)!r}).read_bytes())
page, operand = (work / item["path"] for item in record["inputs"])
page.write_bytes(Path({str(self.page_bytes)!r}).read_bytes())
operand.write_bytes(Path({str(self.operand_bytes)!r}).read_bytes())
record["pin"] = hashlib.sha256(Path(args["--pin"]).read_bytes()).hexdigest()
output.write_text(json.dumps(record))
if fault == "input":
    operand.write_bytes(b"changed")
if fault == "executable":
    with Path({str(self.reader)!r}).open("a") as stream:
        stream.write("\\n# changed\\n")
""")
        adapter_files: list[JSON] = []
        for name in ("engine_adapter.py", "engine_observation.py", "engine-v030-book.json"):
            asset = self.root / name
            asset.write_bytes(name.encode())
            adapter_files.append({"path": str(asset), "sha256": hashlib.sha256(asset.read_bytes()).hexdigest()})
        self.pin: dict[str, JSON] = {
            **PIN, "bookDataSha256": install["bookManifestSha256"], "executables": [
                {"role": role, "path": str(path), "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
                for role, path in (("engine", self.reader), ("engineReader", self.observer),
                                   ("adapter", self.adapter))
            ],
            "adapterFiles": adapter_files,
        }

    def script(self, path: Path, body: str) -> None:
        path.write_text(f"#!{sys.executable}\n{body}")
        path.chmod(0o700)

    def evaluate(self, fault: str = "", reference_pin: runner.Pinned | None = None,
                 allowances: tuple[Allowance, ...] = ()) -> tuple[int, dict[str, JSON]]:
        self.replayed.unlink(missing_ok=True)
        raw = encode(self.pin)
        self.pin_file.write_bytes(raw)
        pin = parse_pin(raw)
        assert isinstance(pin, Pin), pin
        pinned = runner.Pinned(pin, self.pin_file, hashlib.sha256(raw).hexdigest())
        pins = {Side.ENGINE: pinned}
        if reference_pin is not None:
            pins[Side.ARTA_LEAN] = reference_pin
        stdout = io.StringIO()
        kept = self.work / "run-evidence"
        kept.mkdir(exist_ok=True)
        # Only the program that never ends meets its limit. The others keep the runner's own, which they do
        # not reach however slowly a busy machine starts them.
        limit = 1 if fault == "timeout" else runner.RUN_SECONDS
        with (patch.dict(os.environ, {"R3_RUN_FAULT": fault}), patch.object(runner, "RUN_SECONDS", limit),
              contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(io.StringIO())):
            status = runner._run_cases(runner.Pair(pins, allowances, {}), self.cases,
                                       RELEASE.parse("0.4.0", "$"), None, kept)
        result = json.loads(stdout.getvalue())
        assert isinstance(result, dict)
        return status, result

    def test_early_rejection_uses_executable_pins_and_the_real_replay(self) -> None:
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (0, "pass"), result)
        expected = json.loads(self.replayed.read_text())
        self.assertEqual(expected[0], "check")
        self.assertEqual(tuple(expected[2:5]), ARGS)
        self.assertEqual(Path(expected[-1]).name, "proof.arta")
        self.assertIsNone(at(result, "runs", 0, "evidence", "untouched", "engine", "record",
                             "installation"))

    def test_a_run_looks_at_each_listed_case_and_at_no_other(self) -> None:
        elsewhere = self.root / "elsewhere"
        renamed = self.case_file.with_name("case.json.bak")
        another = self.cases / "another-statement"
        empty = self.cases / "empty"
        for name, change, undo, reason in (
            ("absent", lambda: self.case_file.rename(renamed), lambda: renamed.rename(self.case_file),
             "absent: zero_smul-statement/case.json"),
            ("one level up", lambda: shutil.copy(self.case_file, self.cases / "case.json"),
             lambda: (self.cases / "case.json").unlink(), "not listed: case.json"),
            ("a folder", lambda: shutil.copytree(self.case_file.parent, another),
             lambda: another.rename(elsewhere), "not listed: another-statement"),
            ("a folder without a case", empty.mkdir, empty.rmdir, "not listed: empty"),
        ):
            with self.subTest(name):
                self.assertEqual(self.evaluate()[0], 0)
                change()
                with self.assertRaisesRegex(Refusal, reason):
                    self.evaluate()
                undo()
        (self.cases / CASE_LIST).unlink()
        with self.assertRaises(FileNotFoundError):
            self.evaluate()

    def test_a_case_has_the_name_of_its_folder(self) -> None:
        self.case_file.parent.rename(self.cases / "another-statement")
        list_cases(self.cases, "another-statement")
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("zero_smul-statement", str(result["cause"]))

    def test_an_allowance_for_a_case_that_is_not_listed_is_refused(self) -> None:
        run = parse_case(self.case_file.read_bytes())
        assert isinstance(run, Case), run
        allowance = Allowance("zero_smul-statement", Side.ENGINE, run.runs[0].invocation, "0" * 64, (),
                              "7-books-and-modules.md[^clauses]", "engine", RELEASE.parse("0.5.0", "$"))
        self.evaluate(allowances=(allowance,))
        with self.assertRaisesRegex(Refusal, "zero_smul-statment"):
            self.evaluate(allowances=(replace(allowance, case="zero_smul-statment"),))

    def test_adapter_and_replay_faults_are_inconclusive(self) -> None:
        for fault, reason in (
            ("exit", "adapter: exit 1"), ("absent", "record.json"),
            ("invalid", "JSON"), ("input", "staged bytes"),
            ("replay", "outcome or stages differ"), ("timeout", "timed out"),
            ("executable", "executable differs from its pin"),
        ):
            with self.subTest(fault=fault):
                status, result = self.evaluate(fault)
                self.assertEqual((status, result["decision"]), (1, "inconclusive"))
                cause = at(result, "runs", 0, "cause")
                assert isinstance(cause, str)
                self.assertIn(reason, cause)
                self.assertEqual(self.replayed.exists(), fault == "replay")
                if fault == "replay":
                    evidence = at(result, "runs", 0, "evidence")
                    self.assertEqual(at(evidence, "native", "engine", "record", "stage"), "arguments")
                    self.assertEqual(at(evidence, "untouched", "engine", "record", "stage"),
                                     "statement shaping")

    def test_preflight_refuses_a_mispinned_executable_before_the_adapter(self) -> None:
        put(self.pin, ("executables", 0, "sha256"), "0" * 64)
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("executable differs from its pin", str(at(result, "runs", 0, "cause")))
        self.assertFalse(self.replayed.exists())

    def test_preflight_refuses_a_mispinned_adapter_file_before_the_adapter(self) -> None:
        put(self.pin, ("adapterFiles", 2, "sha256"), "0" * 64)
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("engine-v030-book.json differs from its pin", str(at(result, "runs", 0, "cause")))
        self.assertFalse(self.replayed.exists())

    def setup_shaping_stop(self) -> tuple[dict[str, JSON], dict[str, JSON]]:
        """Stage real case bytes around a captured engine result, then vary only the evidence."""
        case = sample()
        case["expected"] = {"reading": {"statement": None, "proof": None}}
        runs = case["runs"]
        assert isinstance(runs, list) and isinstance(runs[1], dict)
        case["runs"] = [runs[1]]
        runs[1]["pageForm"] = "authoredPage"
        self.case_file.write_bytes(encode(case))
        record = wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))
        record["case"] = case["id"]
        return self.stage_page(record, (ROOT.parent / str(case["text"])).read_bytes())

    def stage_page(self, record: dict[str, JSON], page: bytes) -> tuple[dict[str, JSON], dict[str, JSON]]:
        self.page_bytes.write_bytes(page)
        for index, role, data in ((0, "page", page), (1, "export", self.operand_bytes.read_bytes())):
            digest = hashlib.sha256(data).hexdigest()
            put(record, ("inputs", index, "sha256"), digest)
            put(record, ("observerEvidence", "inputDigests", role), digest)
            if role == "page":
                put(record, ("inputs", index, "observed"), digest)
                for prefix in (("native", "engine"), ("observerEvidence",)):
                    put(record, (*prefix, "record", "inputs", index, "observedSha256"), digest)
        native = at(record, "native", "engine", "record")
        assert isinstance(native, dict)
        self.supplied.write_bytes(encode(record))
        self.actual.write_bytes(encode(native))
        return record, native

    def test_an_engine_run_of_a_pair_is_judged_in_the_manuscripts_offsets(self) -> None:
        record, _ = self.setup_shaping_stop()
        case = sample()
        case["expected"] = {"reading": {"statement": None, "proof": None}}
        self.case_file.write_bytes(encode(case))
        page = SAMPLE.with_name(ENGINE_PAGE).read_bytes()
        self.case_file.with_name(ENGINE_PAGE).write_bytes(page)
        # On the page the sentence ends after its period, at 84; the case names the manuscript's 83.
        put(record, ("diagnostics", 0, "span"), {"start": 55, "end": 84})
        self.stage_page(record, b"context\n" + page + b"end\n")
        _, result = self.evaluate()
        self.assertEqual(at(result, "runs", 0, "cause"), "no pin for artaLean")
        self.assertEqual(at(result, "runs", 1, "decision"), "pass", at(result, "runs", 1))

    def test_replay_checks_the_cause_target_and_observed_digests(self) -> None:
        _, native = self.setup_shaping_stop()
        self.assertEqual(self.evaluate()[0], 0)
        for path, value, reason in (
            (("cause",), "unavailable standing noun: foo", "cause"),
            (("target",), "Corpus.Axler.other", "target"),
            (("inputs", 0, "observedSha256"), "e" * 64, "observed page digest"),
            (("inputs", 1, "observedSha256"), hashlib.sha256(self.operand_bytes.read_bytes()).hexdigest(),
             "observed input digests differ"),
            (("installation", "bookManifestSha256"), "f" * 64, "bookManifestSha256"),
            (("installation", "reader", "executionProfile"), "v4.36.0-Darwin-arm64-O2-minimal", "toolchain"),
        ):
            with self.subTest(path=path):
                changed = copy.deepcopy(native)
                put(changed, path, value)
                self.actual.write_bytes(encode(changed))
                status, result = self.evaluate()
                self.assertEqual((status, result["decision"]), (1, "inconclusive"))
                self.assertIn(reason, str(at(result, "runs", 0, "cause")))

    def test_observer_must_report_the_pinned_book_manifest(self) -> None:
        record, _ = self.setup_shaping_stop()
        self.assertEqual(self.evaluate()[0], 0)
        put(record, ("observerEvidence", "record", "installation", "bookManifestSha256"), "f" * 64)
        self.supplied.write_bytes(encode(record))
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("bookManifestSha256", str(at(result, "runs", 0, "cause")))

    def test_engine_nonnull_target_must_be_the_case_theorem(self) -> None:
        record, native = self.setup_shaping_stop()
        put(record, ("observerEvidence", "record", "target"), "Corpus.Axler.other")
        native["target"] = "Corpus.Axler.other"
        self.supplied.write_bytes(encode(record))
        self.actual.write_bytes(encode(native))
        status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("target", str(at(result, "runs", 0, "cause")))

    def test_corrupt_frozen_reference_is_inconclusive(self) -> None:
        case = json.loads(self.case_file.read_bytes())
        case["expected"] = {"frozenReference": "reading.gz"}
        self.case_file.write_bytes(encode(case))
        reference = self.root / "reading.gz"
        reference.write_bytes(b"\x1f\x8b\x08\x00" + bytes(6) + b"\xff" * 12)
        with patch.object(runner, "CONFORMANCE", self.root):
            status, result = self.evaluate()
        self.assertEqual((status, result["decision"]), (1, "inconclusive"))
        self.assertIn("frozen", str(result.get("cause")))

    def test_frozen_reference_is_bound_to_source_outcome_and_pin(self) -> None:
        case = json.loads(self.case_file.read_bytes())
        case["expected"] = {"frozenReference": "reading.gz"}
        self.case_file.write_bytes(encode(case))
        document = wrap_capture("artaLean", captured_run("artaLean", "book accepted"))
        document.update(case=case["id"], theorem=case["theorem"], inputs=[
            {"role": "source", "path": case["text"], "sha256": case["textSha256"], "observed": None},
        ])
        raw = encode({**arta_lean_pin(), "checkerDirectory": str(ROOT.parent),
                      "executables": [{"role": role, "path": str(path), "sha256": "a" * 64}
                                      for role, path in (("artaLean", ROOT.parent / ".lake/build/bin/arta-lean"),
                                                         ("adapter", self.adapter))]})
        pin = parse_pin(raw)
        assert isinstance(pin, Pin), pin
        pinned = runner.Pinned(pin, self.root / "reference-pin.json", hashlib.sha256(raw).hexdigest())
        document["pin"] = pinned.digest
        reference = self.root / "reading.gz"
        reference.write_bytes(gzip.compress(encode(document)))
        with patch.object(runner, "CONFORMANCE", self.root):
            self.assertEqual(self.evaluate(reference_pin=pinned)[0], 0)
        for change, reason in ((("inputs", 0, "sha256"), "source digest"),
                               (("native", "artaLean", "record", "status"), "inconclusive"),
                               (("pin",), "pin")):
            with self.subTest(change=change):
                invalid = copy.deepcopy(document)
                if change == ("native", "artaLean", "record", "status"):
                    put(invalid, change, "inconclusive")
                    put(invalid, ("native", "artaLean", "exitCode"), 3)
                else:
                    put(invalid, change, "f" * 64)
                reference.write_bytes(gzip.compress(encode(invalid)))
                with patch.object(runner, "CONFORMANCE", self.root):
                    status, result = self.evaluate(reference_pin=pinned)
                self.assertEqual((status, result["decision"]), (1, "inconclusive"))
                self.assertIn(reason, str(result.get("cause")))

    def test_proof_text_checks_the_authored_proof_operand(self) -> None:
        document = sample()
        authored = (ROOT.parent / str(document["text"])).read_bytes()
        texts = CaseTexts(authored, authored, ())
        put(document, ("runs", 1, "invocation", "kind"), "proofText")
        put(document, ("proofRegion",), {"start": 84, "end": len(authored)})
        case = parse_case(encode(document))
        assert isinstance(case, Case), case
        self.page_bytes.write_bytes(authored[:84])
        self.operand_bytes.write_bytes(b"fake proof unrelated to the authored text")
        staged = runner.Staged({InputRole.PAGE: self.page_bytes, InputRole.PROOF: self.operand_bytes}, {})
        with self.assertRaisesRegex(Refusal, "proof.*authored bytes"):
            runner._check_authored(case, case.runs[1], staged, texts)
        self.operand_bytes.write_bytes(authored[84:])
        runner._check_authored(case, case.runs[1], staged, texts)

    def test_frozen_reference_supplies_the_authored_heading_span(self) -> None:
        document = sample()
        document["expected"] = {"frozenReference": "reading.gz"}
        case = parse_case(encode(document))
        record = parse_record(FIXTURE.read_bytes())
        assert isinstance(case, Case) and isinstance(record, Record) and record.statement is not None
        authored = (ROOT.parent / case.text).read_bytes()
        span = record.statement.span
        self.page_bytes.write_bytes(authored[span.start:span.end])
        staged = runner.Staged({InputRole.PAGE: self.page_bytes}, {})
        runner._check_authored(case, case.runs[1], staged, CaseTexts(authored, authored, ()), record)

    def test_a_case_for_both_sides_checks_each_sides_own_text(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        assert isinstance(case, Case), case
        manuscript = (ROOT.parent / case.text).read_bytes()
        texts = case_texts(case, SAMPLE, manuscript)
        for run, role, own, other in (
            (case.runs[0], InputRole.MANUSCRIPT, manuscript, texts.engine_page),
            (case.runs[1], InputRole.PAGE, b"context\n" + texts.engine_page + b"end\n", manuscript),
        ):
            with self.subTest(run.side):
                staged = runner.Staged({role: self.page_bytes}, {})
                self.page_bytes.write_bytes(own)
                runner._check_authored(case, run, staged, texts)
                self.page_bytes.write_bytes(other)
                with self.assertRaisesRegex(Refusal, "authored bytes"):
                    runner._check_authored(case, run, staged, texts)

    def _write_pair(self, footnote: str, *, definition_commit: str | None = None,
                    differences: list[JSON] | None = None) -> Path:
        pin = copy.deepcopy(self.pin)
        if definition_commit is not None:
            put(pin, ("edition", "definitionCommit"), definition_commit)
        raw_pin = encode(pin)
        self.pin_file.write_bytes(raw_pin)
        pin_digest = hashlib.sha256(raw_pin).hexdigest()
        pair_file = self.root / "pair.json"
        pair_file.write_bytes(encode({
            "schema": "arta-pair/1",
            "comparatorCommit": "0123456789abcdef0123456789abcdef01234567",
            "pins": [self.pin_file.name],
            "allowances": [{
                "case": "zero_smul-statement",
                "side": "engine",
                "invocation": {"kind": "export", "junk": None, "proseStrict": None},
                "pin": pin_digest,
                "differences": differences if differences is not None else [{
                    "path": "$", "field": "statement", "span": None,
                    "expected": None, "observed": None,
                }],
                "footnote": footnote,
                "owner": "engine",
                "expires": "0.5.0",
            }],
            "renamedConstants": {},
        }))
        return pair_file

    def test_every_file_that_an_arta_lean_pin_fixes_is_compared(self) -> None:
        checker = self.root / "checker"
        fixed = {"leanToolchain": "lean-toolchain", "lakeManifestSha256": "lake-manifest.json",
                 "bookDataSha256": "frozen-corpus-manifest.json",
                 "signatureSha256": "ArtaCore/Examples/release-theorems.tsv"}
        (checker / "ArtaCore/Examples").mkdir(parents=True)
        for file in fixed.values():
            (checker / file).write_text(f"the text of {file}\n")
        for arguments in (("init", "--quiet"), ("add", "."),
                          ("-c", "user.name=Control", "-c", "user.email=control@example.invalid",
                           "commit", "--quiet", "-m", "A checker")):
            runner._git(checker, *arguments)
        tools = self.root / "tools"
        tools.mkdir()
        self.script(tools / "lake", 'print("1")')
        right = arta_lean_pin() | {
            "checkerDirectory": str(checker), "sourceCommit": runner._git(checker, "rev-parse", "HEAD"),
            "leanToolchain": (checker / "lean-toolchain").read_text().strip(),
            **{field: hashlib.sha256((checker / file).read_bytes()).hexdigest()
               for field, file in fixed.items() if field != "leanToolchain"}}
        executables = right["executables"]
        assert isinstance(executables, list) and isinstance(executables[0], dict)
        executables[0]["path"] = str(checker / ".lake/build/bin/arta-lean")

        def verify(document: dict[str, JSON]) -> None:
            pin = parse_pin(encode(document))
            assert isinstance(pin, Pin), pin
            runner._verify_checker(runner.Pinned(pin, self.pin_file, "0" * 64))

        with patch.dict(os.environ, {"PATH": f"{tools}{os.pathsep}{os.environ['PATH']}"}):
            verify(right)
            for field, file in fixed.items():
                with self.subTest(field), self.assertRaisesRegex(Refusal, file):
                    verify({**right, field: "a" * 64})

    def test_every_case_names_the_edition_the_checker_ships(self) -> None:
        manifest = json.loads((ROOT.parent / OUTPUT).read_bytes())
        shipped = Edition(DEFINITION_COMMIT, manifest["editionChange"]["languageEdition"])
        for case_file in runner.listed_cases(ROOT / "cases"):
            with self.subTest(case=case_file.parent.name):
                case = parse_case(case_file.read_bytes())
                assert isinstance(case, Case), case
                self.assertEqual(case.edition, shipped)

    def test_load_pair_resolves_allowance_definition_footnote(self) -> None:
        fake_head = "0123456789abcdef0123456789abcdef01234567"
        real_clean = runner._require_clean
        real_git = runner._git

        def clean_except_conformance(cwd: Path, paths: tuple[str, ...]) -> None:
            if cwd != runner.CONFORMANCE:
                real_clean(cwd, paths)

        def git_except_conformance(cwd: Path, *args: str) -> str:
            if cwd == runner.CONFORMANCE:
                return fake_head
            return real_git(cwd, *args)

        with (patch.object(runner, "_require_clean", side_effect=clean_except_conformance),
              patch.object(runner, "_git", side_effect=git_except_conformance)):
            for definition_commit in (DEFINITION_COMMIT, DEFINITION_COMMIT[:7]):
                with self.subTest(definition_commit=definition_commit):
                    valid_pair = self._write_pair("7-books-and-modules.md[^clauses]",
                                                  definition_commit=definition_commit)
                    loaded = runner._load_pair(valid_pair)
                    self.assertEqual(loaded.allowances[0].footnote, "7-books-and-modules.md[^clauses]")

            for footnote, reason in (
                ("7-BOOKS-and-modules.md[^clauses]", "7-BOOKS-and-modules.md"),
                ("7-books-and-modules.md[^typo]", "typo"),
                ("missing.md[^absent]", "missing.md"),
            ):
                with self.subTest(footnote=footnote):
                    bad_pair = self._write_pair(footnote)
                    with self.assertRaisesRegex(Refusal, reason):
                        runner._load_pair(bad_pair)

            # Another edition's Definition (v0.4.0's is 3d5140cba) or wrong trailing digits must refuse.
            for bad_commit in ("deadbeef1", "3d5140cba", DEFINITION_COMMIT.ljust(40, "0")):
                with self.subTest(bad_commit=bad_commit):
                    other_edition_pair = self._write_pair("7-books-and-modules.md[^clauses]",
                                                          definition_commit=bad_commit)
                    with self.assertRaisesRegex(Refusal, bad_commit):
                        runner._load_pair(other_edition_pair)

    def test_load_pair_resolves_allowance_against_pinned_definition_checkout(self) -> None:
        fake_head = "0123456789abcdef0123456789abcdef01234567"
        definition_repo = self.root / "definition"
        definition_repo.mkdir()
        (definition_repo / ".gitignore").write_text("local-draft.md\n", encoding="utf-8")
        (definition_repo / "7-books-and-modules.md").write_text(
            "# Chapter 7\n\n"
            "Prose citing[^clauses] and[^gone].\n\n"
            "<!--\n"
            "[^gone]: Withdrawn.\n"
            "-->\n\n"
            "[^clauses]: Known nonconformance.\n",
            encoding="utf-8",
        )
        (definition_repo / "linked.md").symlink_to("7-books-and-modules.md")
        runner._git(definition_repo, "init")
        runner._git(definition_repo, "config", "user.email", "test@example.com")
        runner._git(definition_repo, "config", "user.name", "Test")
        runner._git(definition_repo, "add", ".gitignore", "7-books-and-modules.md", "linked.md")
        runner._git(definition_repo, "commit", "-m", "Definition fixture")
        def_commit = runner._git(definition_repo, "rev-parse", "HEAD")

        # An ignored local file leaves `git status` empty but is not part of the committed tree.
        (definition_repo / "local-draft.md").write_text("[^absent]: Ignored local draft.\n", encoding="utf-8")
        self.assertEqual(runner._git(definition_repo, "status", "--porcelain", "--untracked-files=all"), "")

        real_clean = runner._require_clean
        real_git = runner._git

        def clean_except_conformance(cwd: Path, paths: tuple[str, ...]) -> None:
            if cwd != runner.CONFORMANCE:
                real_clean(cwd, paths)

        def git_for_path(cwd: Path, *args: str) -> str:
            if cwd == runner.CONFORMANCE:
                return fake_head
            return real_git(cwd, *args)

        pair_file = self._write_pair("7-books-and-modules.md[^clauses]",
                                     definition_commit=def_commit[:9])
        with (patch.object(runner, "_require_clean", side_effect=clean_except_conformance),
              patch.object(runner, "_git", side_effect=git_for_path)):
            loaded = runner._load_pair(pair_file, definition_repo)
            self.assertEqual(loaded.allowances[0].footnote, "7-books-and-modules.md[^clauses]")

            for footnote, reason in (
                ("7-BOOKS-and-modules.md[^clauses]", "7-BOOKS-and-modules.md"),
                ("local-draft.md[^absent]", "local-draft.md"),
                ("linked.md[^clauses]", "linked.md"),
                ("7-books-and-modules.md[^gone]", "gone"),
                ("7-books-and-modules.md[^typo]", "typo"),
                ("missing.md[^absent]", "missing.md"),
            ):
                with self.subTest(footnote=footnote):
                    mutated = self._write_pair(footnote, definition_commit=def_commit[:9])
                    with self.assertRaisesRegex(Refusal, reason):
                        runner._load_pair(mutated, definition_repo)

            wrong_commit_pair = self._write_pair("7-books-and-modules.md[^clauses]",
                                                 definition_commit="deadbeef1")
            with self.assertRaisesRegex(Refusal, "deadbeef1"):
                runner._load_pair(wrong_commit_pair, definition_repo)

            (definition_repo / "7-books-and-modules.md").write_text(
                "# Chapter 7\n\n[^clauses]: Known nonconformance.\n[^typo]: Local edit.\n",
                encoding="utf-8",
            )
            dirty_pair = self._write_pair("7-books-and-modules.md[^typo]",
                                          definition_commit=def_commit[:9])
            with self.assertRaisesRegex(Refusal, "uncommitted"):
                runner._load_pair(dirty_pair, definition_repo)

    def test_load_pair_rejects_list_commented_and_fenced_footnotes(self) -> None:
        fake_head = "0123456789abcdef0123456789abcdef01234567"
        definition_repo = self.root / "definition-list-control"
        definition_repo.mkdir()
        (definition_repo / "7-books-and-modules.md").write_text(
            "See[^gone], [^fenced] and [^ok].\n\n"
            "- <!--\n"
            "  [^gone]: Withdrawn.\n"
            "  -->\n\n"
            "- ```text\n"
            "  [^fenced]: Example.\n"
            "  ```\n\n"
            "[^ok]: Active.\n",
            encoding="utf-8",
        )
        runner._git(definition_repo, "init")
        runner._git(definition_repo, "config", "user.email", "test@example.com")
        runner._git(definition_repo, "config", "user.name", "Test")
        runner._git(definition_repo, "add", "7-books-and-modules.md")
        runner._git(definition_repo, "commit", "-m", "Footnotes inside list items")
        def_commit = runner._git(definition_repo, "rev-parse", "HEAD")

        real_clean = runner._require_clean
        real_git = runner._git

        def clean_except_conformance(cwd: Path, paths: tuple[str, ...]) -> None:
            if cwd != runner.CONFORMANCE:
                real_clean(cwd, paths)

        def git_for_path(cwd: Path, *args: str) -> str:
            if cwd == runner.CONFORMANCE:
                return fake_head
            return real_git(cwd, *args)

        with (patch.object(runner, "_require_clean", side_effect=clean_except_conformance),
              patch.object(runner, "_git", side_effect=git_for_path)):
            for footnote, reason in (
                ("7-books-and-modules.md[^gone]", "gone"),
                ("7-books-and-modules.md[^fenced]", "fenced"),
            ):
                with self.subTest(footnote=footnote):
                    bad_pair = self._write_pair(footnote, definition_commit=def_commit)
                    with self.assertRaisesRegex(Refusal, reason):
                        runner._load_pair(bad_pair, definition_repo)

            with self.subTest(footnote="7-books-and-modules.md[^ok]"):
                ok_pair = self._write_pair("7-books-and-modules.md[^ok]",
                                           definition_commit=def_commit)
                loaded = runner._load_pair(ok_pair, definition_repo)
                self.assertEqual(loaded.allowances[0].footnote, "7-books-and-modules.md[^ok]")

    def test_load_pair_rejects_ordered_list_commented_and_fenced_footnotes(self) -> None:
        fake_head = "0123456789abcdef0123456789abcdef01234567"
        definition_repo = self.root / "definition-ordered-list-control"
        definition_repo.mkdir()
        (definition_repo / "7-books-and-modules.md").write_text(
            "See[^gone], [^fenced] and [^ok].\n\n"
            "1. first\n"
            "2. <!--\n"
            "   [^gone]: Withdrawn.\n"
            "   -->\n\n"
            "1. first\n"
            "2. ~~~\n"
            "   [^fenced]: Example.\n"
            "   ~~~\n\n"
            "[^ok]: Active.\n",
            encoding="utf-8",
        )
        runner._git(definition_repo, "init")
        runner._git(definition_repo, "config", "user.email", "test@example.com")
        runner._git(definition_repo, "config", "user.name", "Test")
        runner._git(definition_repo, "add", "7-books-and-modules.md")
        runner._git(definition_repo, "commit", "-m", "Ordered list footnote control fixture")
        def_commit = runner._git(definition_repo, "rev-parse", "HEAD")

        real_clean = runner._require_clean
        real_git = runner._git

        def clean_except_conformance(cwd: Path, paths: tuple[str, ...]) -> None:
            if cwd != runner.CONFORMANCE:
                real_clean(cwd, paths)

        def git_for_path(cwd: Path, *args: str) -> str:
            if cwd == runner.CONFORMANCE:
                return fake_head
            return real_git(cwd, *args)

        case = parse_case(SAMPLE.read_bytes())
        record = parse_record(encode(wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))))
        assert isinstance(case, Case) and isinstance(record, Record)
        engine_run = case.runs[1]
        text = (ROOT.parent / case.text).read_bytes()
        engine_case = replace(case, runs=(engine_run,))
        unallowed = judge(engine_case, {run_key(engine_run): Observed(record, record.native, {}, ())},
                          (), RELEASE.parse("0.4.0", "$"), text=text)
        self.assertIs(unallowed.decision, Decision.RED)
        (statement_diff,) = unallowed.runs[0].differences
        rendered_diff = [DIFFERENCE.render(statement_diff)]

        with (patch.object(runner, "_require_clean", side_effect=clean_except_conformance),
              patch.object(runner, "_git", side_effect=git_for_path)):
            for footnote, reason in (
                ("7-books-and-modules.md[^gone]", "gone"),
                ("7-books-and-modules.md[^fenced]", "fenced"),
                ("7-books-and-modules.md[^missing]", "missing"),
            ):
                with self.subTest(footnote=footnote):
                    bad_pair = self._write_pair(footnote, definition_commit=def_commit,
                                                differences=rendered_diff)
                    with self.assertRaisesRegex(Refusal, reason):
                        runner._load_pair(bad_pair, definition_repo)

            with self.subTest(footnote="7-books-and-modules.md[^ok]"):
                ok_pair = self._write_pair("7-books-and-modules.md[^ok]",
                                           definition_commit=def_commit,
                                           differences=rendered_diff)
                loaded = runner._load_pair(ok_pair, definition_repo)
                self.assertEqual(loaded.allowances[0].footnote, "7-books-and-modules.md[^ok]")
                pin_digest = loaded.allowances[0].pin
                pinned_record = replace(record, pin=pin_digest)
                observations = {run_key(engine_run): Observed(pinned_record, pinned_record.native, {}, ())}
                self.assertIs(
                    judge(engine_case, observations, (), RELEASE.parse("0.4.0", "$"), text=text).decision,
                    Decision.RED,
                )
                self.assertIs(
                    judge(engine_case, observations, loaded.allowances, RELEASE.parse("0.4.0", "$"), text=text).decision,
                    Decision.ALLOWED,
                )
                self.assertIs(
                    judge(engine_case, observations, loaded.allowances, RELEASE.parse("0.5.0", "$"), text=text).decision,
                    Decision.RED,
                )
