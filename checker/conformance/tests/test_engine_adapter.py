# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Engine adapter boundary controls, with the captured v0.3.0 record shapes."""

import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from conformance import engine_adapter as adapter
from conformance import engine_observation
from conformance.codec import JSON, JSON_OBJECT, FormatError, parse_json
from conformance.periods import ENGINE_PAGE
from conformance.record import (
    App, Implicit, Instance, Local, Outcome, Span, SpanSource, parse_record, read_engine_native,
)

CONFORMANCE = Path(__file__).resolve().parents[1]


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def native_fixture(name: str) -> dict[str, JSON]:
    raw = CONFORMANCE / "fixtures/native/engine.ndjson"
    for line in raw.read_bytes().splitlines():
        foil = JSON_OBJECT.parse(parse_json(line), "$")
        if foil.get("name") == name:
            return JSON_OBJECT.parse(foil["record"], "$.record")
    raise AssertionError(f"no native fixture {name!r}")


def interrupted_record() -> dict[str, JSON]:
    record = native_fixture("parallelogram paired")
    record.update(stage="kernel", verdict="no verdict", exitCode=2, cause="kernel check interrupted")
    return record


class EngineAdapterTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.work = self.root / "work"
        self.work.mkdir()
        self.out = self.work / "record.json"
        self.page = b"Theorem example\n  Then True.\n"
        self.book = b"[]\n"
        self.fixture = native_fixture("proof option")
        self.observation: JSON = None
        self.invalid_sink: str | None = None
        self.mutate_page = False
        self.mutate_export = False
        self.mutate_executable = False
        self.observer_refusal = False
        self.timeout = False
        self.calls: list[tuple[list[str], Path]] = []
        self.case = JSON_OBJECT.parse(parse_json((
            CONFORMANCE / "cases/parallelogram-statement/case.json").read_bytes()), "$")
        self.case.update(text="authored.txt", textSha256=digest(self.page), sharedContext=False)
        self.case_file = self.root / "case.json"
        self.pin_file = self.root / "pin.json"
        self.authored = self.root / "authored.txt"
        self.authored.write_bytes(self.page)
        executables: list[JSON] = []
        manifest = JSON_OBJECT.parse(parse_json(adapter.BOOK_ASSET.read_bytes()), "$")
        engine_revision = manifest["engineRevision"]
        for role, revision in (("engine", engine_revision),
                               ("engineReader", manifest["observerRevision"]),
                               ("adapter", engine_revision)):
            bindir = self.root / role / "bin"
            bindir.mkdir(parents=True)
            executable = bindir / role
            executable.write_bytes(role.encode())
            executable.chmod(0o755)
            sha = digest(executable.read_bytes())
            (bindir / "reader-build.json").write_text(json.dumps({
                "revision": revision, "modifiedSources": False, "sha256": sha,
                "executionProfile": "test",
            }))
            (bindir / "book.json").write_bytes(self.book)
            executables.append({"role": role, "path": str(executable), "sha256": sha})
        adapter_files: list[JSON] = [
            {"path": str(path), "sha256": digest(path.read_bytes())}
            for path in (
                Path(adapter.__file__).resolve(),
                Path(engine_observation.__file__).resolve(),
                adapter.BOOK_ASSET.resolve(),
            )
        ]
        self.pin_file.write_text(json.dumps({
            "schema": "arta-pin/1", "side": "engine", "sourceCommit": engine_revision,
            "edition": self.case["edition"], "recordSchema": "arta-reading/1",
            "leanToolchain": "test", "lakeManifestSha256": "0" * 64,
            "bookDataSha256": digest(self.book), "signatureSha256": "0" * 64,
            "host": "test", "platform": "test", "checkerDirectory": None,
            "executables": executables, "adapterFiles": adapter_files,
        }))
        self.argv = ["--case", str(self.case_file), "--run", "0", "--pin", str(self.pin_file),
                     "--work", str(self.work), "--out", str(self.out)]

    def invoke(self, mode: str = "proofText", *, context: bytes | None = None) -> tuple[int, str]:
        export = mode == "export"
        page_form = "authoredPage" if export else "earlyProofRejection"
        if context is not None:
            page_form = "bookEntryHeading"
        self.case["runs"] = [{
            "side": "engine", "invocation": {"kind": mode, "junk": None, "proseStrict": None},
            "pageForm": page_form,
            "outcome": "inconclusive", "stages": [], "diagnostics": [], "lastGoodPrefix": None,
        }]
        self.case_file.write_text(json.dumps(self.case))
        error = io.StringIO()
        published = [self.page] if context is None else [context, self.page]
        with (contextlib.redirect_stderr(error), patch.object(adapter, "CHECKER", self.root),
              patch.object(adapter, "run_engine", side_effect=self.engine),
              patch.object(adapter, "read_published", side_effect=published)):
            status = adapter.main(self.argv)
        return status, error.getvalue()

    def engine(self, argv: list[str], cwd: Path) -> subprocess.CompletedProcess[bytes]:
        self.calls.append((argv, cwd))
        result = copy.deepcopy(self.fixture)
        page = Path(argv[2])
        operand = Path(argv[-1])
        if result["stage"] != "arguments":
            result["inputs"] = [
                {"kind": "statement", "file": str(page), "observedSha256": digest(page.read_bytes())},
                {"kind": "export", "file": str(operand),
                 "observedSha256": None if result["stage"] == "statement shaping"
                 else digest(operand.read_bytes())},
            ]
        if "engineReader" == Path(argv[0]).name:
            sink = cwd / "observation.json"
            if self.invalid_sink == "directory":
                sink.mkdir()
            elif self.invalid_sink == "symlink":
                sink.symlink_to(self.authored)
            elif self.invalid_sink == "malformed":
                sink.write_text("{")
            elif self.observation is not None:
                sink.write_text(json.dumps(self.observation))
            if self.mutate_page:
                page.write_bytes(b"changed after the processes read")
            if self.mutate_export:
                operand.write_bytes(b"changed after the processes read")
            if self.mutate_executable:
                Path(argv[0]).write_bytes(b"changed after the processes ran")
            if self.observer_refusal:
                result["stage"] = "kernel"
                result["verdict"] = "no verdict"
                result["exitCode"] = 2
                result["cause"] = "kernel check interrupted"
        exit_code = result["exitCode"]
        assert isinstance(exit_code, int)
        raw = json.dumps(result).encode()
        (cwd / "stdout.json").write_bytes(raw)
        (cwd / "stderr.txt").write_bytes(b"")
        if self.timeout:
            raise subprocess.TimeoutExpired(argv, 300, raw)
        return subprocess.CompletedProcess(argv, exit_code, raw, b"")

    def test_early_proof_has_both_staged_digests_without_observed_digests(self) -> None:
        self.assertEqual(self.invoke(), (0, ""))
        result = parse_record(self.out.read_bytes())
        assert not isinstance(result, FormatError)
        assert result.observer_evidence is not None
        self.assertEqual(result.outcome, Outcome.DEFECTIVE)
        self.assertIsNone(result.statement)
        self.assertIsNone(result.proof)
        self.assertEqual([i.role.value for i in result.inputs], ["page", "proof"])
        self.assertEqual([i.observed for i in result.inputs], [None, None])
        for item in result.inputs:
            staged = self.work / item.path
            self.assertEqual(item.sha256, digest(staged.read_bytes()))
            self.assertEqual(result.observer_evidence.input_digests[item.role], item.sha256)
        self.assertEqual(self.calls[0][0][1:], self.calls[1][0][1:])
        self.assertNotEqual(self.calls[0][1], self.calls[1][1])
        self.assertEqual(result.native.record, self.fixture)

    def test_missing_required_observations(self) -> None:
        for example, stop in (("parallelogram paired", None), ("zero_smul verbatim", None),
                              ("unavailable noun", None),
                              ("parallelogram paired", "kernel")):
            with self.subTest(example=example, stop=stop):
                self.fixture = native_fixture(example)
                if stop is not None:
                    self.fixture.update(stage=stop, verdict="refused", exitCode=1)
                status, error = self.invoke("export")
                self.assertNotEqual(status, 0)
                self.assertRegex(error, "observation|observer")
                self.assertFalse(self.out.exists())

    def test_invalid_sink_even_at_arguments(self) -> None:
        for invalid in ("directory", "symlink", "malformed", None):
            with self.subTest(invalid=invalid):
                self.invalid_sink = invalid
                self.observation = {"pageSha256": "0" * 64, "heading": None,
                                    "diagnosis": {"startByte": 0, "endByte": 1}}
                status, error = self.invoke()
                self.assertNotEqual(status, 0)
                self.assertFalse(self.out.exists())
                self.assertIn("observation", error)
                if invalid is None:
                    self.assertIn("page digest differs", error)

    def test_heading_observation_requires_a_selected_statement(self) -> None:
        self.observation = {"pageSha256": digest(self.page), "heading": self.heading(),
                            "diagnosis": None}
        status, error = self.invoke()
        self.assertNotEqual(status, 0)
        self.assertIn("a heading observation requires a selected statement", error)
        self.assertFalse(self.out.exists())

    def test_diagnosis_observation_requires_a_shaping_stop(self) -> None:
        self.observation = {"pageSha256": digest(self.page), "heading": None,
                            "diagnosis": {"startByte": 0, "endByte": 7}}
        status, error = self.invoke()
        self.assertNotEqual(status, 0)
        self.assertIn("a diagnosis span requires statement shaping to stop", error)
        self.assertFalse(self.out.exists())

    def test_wrong_executable_digest_stops_before_start(self) -> None:
        (self.root / "engineReader/bin/engineReader").write_bytes(b"different")
        status, error = self.invoke()
        self.assertNotEqual(status, 0)
        self.assertIn("SHA-256", error)
        self.assertEqual(self.calls, [])
        self.assertFalse(self.out.exists())

    def test_wrong_or_decoy_adapter_file_stops_before_start(self) -> None:
        raw_pin = json.loads(self.pin_file.read_text())
        assert isinstance(raw_pin, dict) and isinstance(raw_pin["adapterFiles"], list)
        tampered = copy.deepcopy(raw_pin)
        tampered["adapterFiles"][0]["sha256"] = "0" * 64
        self.pin_file.write_text(json.dumps(tampered))
        status, error = self.invoke()
        self.assertNotEqual(status, 0)
        self.assertIn("adapter file SHA-256 differs", error)
        self.assertEqual(self.calls, [])

        decoy = self.root / "engine_adapter.py"
        decoy.write_bytes(b"# decoy\n")
        swapped = copy.deepcopy(raw_pin)
        swapped["adapterFiles"][0] = {"path": str(decoy), "sha256": digest(decoy.read_bytes())}
        self.pin_file.write_text(json.dumps(swapped))
        status, error = self.invoke()
        self.assertNotEqual(status, 0)
        self.assertIn("does not cover the running adapter sources", error)
        self.assertEqual(self.calls, [])

    def test_changed_executable_after_both_runs_keeps_output_absent(self) -> None:
        self.mutate_executable = True
        status, error = self.invoke()
        self.assertEqual(len(self.calls), 2)
        self.assertNotEqual(status, 0)
        self.assertIn("engineReader: executable SHA-256 differs from the pin", error)
        self.assertFalse(self.out.exists())

    def test_mutation_of_staged_operands_keeps_output_absent(self) -> None:
        for role in ("page", "export"):
            with self.subTest(role=role):
                self.mutate_page = role == "page"
                self.mutate_export = role == "export"
                status, error = self.invoke("export")
                self.assertNotEqual(status, 0)
                self.assertIn(f"staged {role}", error)
                self.assertFalse(self.out.exists())

    def test_unsupported_span_has_observer_provenance(self) -> None:
        self.fixture = native_fixture("zero_smul verbatim")
        self.observation = {"pageSha256": digest(self.page), "heading": None,
                            "diagnosis": {"startByte": 0, "endByte": 7}}
        self.assertEqual(self.invoke("export"), (0, ""))
        result = parse_record(self.out.read_bytes())
        assert not isinstance(result, FormatError)
        self.assertIsNone(result.native.record["occurrence"])
        self.assertEqual(result.outcome, Outcome.UNSUPPORTED)
        self.assertEqual(result.diagnostics[0].span, Span(0, 7))
        self.assertEqual(result.diagnostics[0].span_source, SpanSource.OBSERVER)
        self.assertEqual(result.diagnostics[0].code, "unsupported-heading-conclusion")
        self.assertIsNone(result.inputs[1].observed)

    def test_book_entry_heading_stages_only_heading_and_maps_authored_span(self) -> None:
        self.fixture = native_fixture("zero_smul verbatim")
        self.case["theorem"] = "Corpus.Axler.zero_smul"
        heading = ("Theorem 1.30 zero_smul (the number 0 times a vector)\n"
                   "  For all v ∈ V, 0 • v = 0.\n").encode()
        proof = "Proof\n  Let v ∈ V\n".encode()
        self.authored.write_bytes(heading + proof)
        self.case["textSha256"] = digest(heading + proof)
        context = "namespace Corpus.Axler\n/- λ -/\n".encode()
        page = context + heading + b"end Corpus.Axler\n"
        offset = len(context)
        self.observation = {"pageSha256": digest(page), "heading": None,
                            "diagnosis": {"startByte": offset + 55, "endByte": offset + 83}}

        status, error = self.invoke("export", context=context)
        staged = Path(self.calls[0][0][2])
        self.assertEqual(staged.read_bytes(), page)
        self.assertEqual((status, error), (0, ""))
        qualified = self.out.read_bytes()
        result = parse_record(qualified)
        assert not isinstance(result, FormatError)
        self.assertEqual(result.diagnostics[0].span, Span(55, 83))

        proof_start = offset + len(heading)
        for start_byte, end_byte in (
            (0, offset),
            (offset - 5, offset + 5),
            (proof_start, proof_start + 5),
        ):
            with self.subTest(span=(start_byte, end_byte)):
                self.observation = {"pageSha256": digest(page), "heading": None,
                                    "diagnosis": {"startByte": start_byte, "endByte": end_byte}}
                status, error = self.invoke("export", context=context)
                self.assertNotEqual(status, 0)
                self.assertIn("observation is outside the copied authored bytes", error)
                self.assertEqual(self.out.read_bytes(), qualified)

    def test_a_case_for_both_sides_stages_the_engines_page_with_its_periods(self) -> None:
        self.fixture = native_fixture("zero_smul verbatim")
        case_file = CONFORMANCE / "cases/zero_smul-statement/case.json"
        case = JSON_OBJECT.parse(parse_json(case_file.read_bytes()), "$")
        heading = case_file.with_name(ENGINE_PAGE).read_bytes()
        context = b"namespace Corpus.Axler\n"
        page = context + heading + b"end Corpus.Axler\n"
        self.observation = {"pageSha256": digest(page), "heading": None,
                            "diagnosis": {"startByte": len(context) + 55, "endByte": len(context) + 83}}
        self.argv[1:4:2] = [str(case_file), "1"]
        error = io.StringIO()
        with (contextlib.redirect_stderr(error),
              patch.object(adapter, "run_engine", side_effect=self.engine),
              patch.object(adapter, "read_published", side_effect=[context, self.page])):
            self.assertEqual((adapter.main(self.argv), error.getvalue()), (0, ""))
        self.assertTrue(heading.endswith(b"= 0.\n"))
        self.assertEqual(Path(self.calls[0][0][2]).read_bytes(), page)
        manuscript = (CONFORMANCE.parent / str(case["text"])).read_bytes()
        self.assertNotIn(heading, manuscript)

    def test_timeout_with_valid_native_record_does_not_publish(self) -> None:
        self.fixture = interrupted_record()
        self.timeout = True
        status, error = self.invoke("export")
        self.assertNotEqual(status, 0)
        self.assertIn("deadline", error)
        self.assertFalse(self.out.exists())
        self.assertEqual(len(self.calls), 1)
        raw = (self.calls[0][1] / "stdout.json").read_bytes()
        native = read_engine_native(JSON_OBJECT.parse(parse_json(raw), "$"), 2)
        self.assertEqual(native.record["cause"], "kernel check interrupted")

    def test_process_deadline_keeps_interrupted_stdout(self) -> None:
        record = json.dumps(interrupted_record())
        stub = """\
import signal
import sys

signal.alarm(5)
signal.sigwait({signal.SIGTERM})
print(sys.argv[1], flush=True)
sys.exit(2)
"""
        # The child inherits the mask, so even a deadline before Python starts reaches sigwait.
        mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
        try:
            with (patch.object(adapter, "RUN_SECONDS", 0),
                  patch.object(adapter, "STOP_SECONDS", 5),
                  self.assertRaises(subprocess.TimeoutExpired) as deadline):
                adapter.run_engine([sys.executable, "-I", "-c", stub, record], self.work)
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, mask)
        self.assertEqual(deadline.exception.timeout, 0)
        self.assertEqual((self.work / "stdout.json").read_text(), record + "\n")
        self.assertEqual((self.work / "stderr.txt").read_bytes(), b"")

    def test_process_deadline_sends_sigterm_to_driver_and_kills_group_on_escalation(self) -> None:
        info_file = self.work / "pids.json"
        stub = """\
import json, os, signal, subprocess, sys, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
child = subprocess.Popen(
    [sys.executable, "-I", "-c",
     "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep(30)"],
)
with open(sys.argv[1], "w") as out:
    json.dump({"parent": os.getpid(), "sid": os.getsid(0), "child": child.pid}, out)
time.sleep(30)
"""
        run_dir = self.work / "killpg"
        run_dir.mkdir()
        with (patch.object(adapter, "RUN_SECONDS", 1),
              patch.object(adapter, "STOP_SECONDS", 0.2),
              self.assertRaises(subprocess.TimeoutExpired)):
            adapter.run_engine([sys.executable, "-I", "-c", stub, str(info_file)], run_dir)
        info = json.loads(info_file.read_text())
        self.assertEqual(info["parent"], info["sid"])
        deadline = time.monotonic() + 2.0
        while time.monotonic() < deadline:
            try:
                os.kill(info["child"], 0)
            except ProcessLookupError:
                break
            time.sleep(0.05)
        with self.assertRaises(ProcessLookupError):
            os.kill(info["child"], 0)

    def heading(self) -> dict[str, JSON]:
        """The reader closed over slots 0 and 2, discarding the unused standing slot 1."""
        return {
            "name": "Corpus.Axler.parallelogram", "universes": [["u_1"]],
            "span": {"startByte": 0, "endByte": 28},
            "retainedLocals": [0, 2], "domains": [None, None, 0],
            "closed": {"root": 8, "nodes": [
                ["sort", ["zero"]], ["bvar", 0], ["bvar", 1],
                ["const", ["Eq"], [["param", ["u_1"]]]],
                ["app", 3, 2, "implicit"], ["app", 4, 1, "instance"],
                ["app", 5, 1, "explicit"], ["forall", ["v"], "explicit", 1, 6],
                ["forall", ["F"], "implicit", 0, 7],
            ]},
            "readings": [
                {"span": {"startByte": 8, "endByte": 15}, "localCount": 2, "expected": None,
                 "term": {"root": 0, "nodes": [["local", 0]]}},
                {"span": {"startByte": 22, "endByte": 26}, "localCount": 3,
                 "expected": {"root": 0, "nodes": [["sort", ["zero"]]]},
                 "term": {"root": 5, "nodes": [
                     ["const", ["Eq"], [["param", ["u_1"]]]], ["local", 0], ["local", 2],
                     ["app", 0, 1, "implicit"], ["app", 3, 2, "instance"], ["app", 4, 2, "explicit"],
                 ]}},
            ],
        }

    def test_selected_heading_uses_closed_slots_and_typed_spine(self) -> None:
        self.fixture = native_fixture("parallelogram paired")
        self.observation = {"pageSha256": digest(self.page), "heading": self.heading(),
                            "diagnosis": None}
        self.assertEqual(self.invoke("export"), (0, ""))
        result = parse_record(self.out.read_bytes())
        assert not isinstance(result, FormatError) and result.statement is not None
        left, right = result.statement.binders
        self.assertEqual((left.name, right.name, right.type), ("F", "v", Local(left.id)))
        term = result.statement.conclusion
        self.assertIsInstance(term, App)
        assert isinstance(term, App)
        self.assertEqual(term.args, (Implicit(Local(left.id)), Instance(Local(right.id)), Local(right.id)))
        self.assertEqual(term, result.statement.readings[-1].term)

    def test_disagreement_fails_through_the_shared_parser(self) -> None:
        self.fixture = native_fixture("parallelogram paired")
        self.observation = {"pageSha256": digest(self.page), "heading": self.heading(),
                            "diagnosis": None}
        self.observer_refusal = True
        status, error = self.invoke("export")
        self.assertNotEqual(status, 0)
        self.assertIn("$.observerEvidence.record.verdict", error)
        self.assertFalse(self.out.exists())
        self.assertEqual(len(list(self.work.glob("engine-*/*/stdout.json"))), 2)
