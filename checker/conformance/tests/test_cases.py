# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""The case and pin languages: the sample case, a sample pin, and each refusal."""
from __future__ import annotations

import copy
import hashlib
import json
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import Final

from conformance.cases import (
    CASE_LIST, CASE_LIST_SCHEMA, Case, ExpectedReading, PageForm, Pin, parse_case, parse_case_list,
    parse_pin,
)
from conformance.codec import JSON, FormatError
from conformance.record import Side, SpanSource, read_arta_lean_native, read_engine_native
from fixtures.native import captured_run

ROOT: Final = Path(__file__).resolve().parents[1]
SAMPLE: Final = ROOT / "cases/zero_smul-statement/case.json"
DIGEST: Final = "a" * 64

PIN: Final[dict[str, JSON]] = {
    "schema": "arta-pin/2", "side": "engine", "sourceCommit": "592aa6db1",
    "edition": json.loads(SAMPLE.read_bytes())["edition"],
    "recordSchema": "arta-reading/1", "leanToolchain": "leanprover/lean4:v4.36.0-rc1",
    "lakeManifestSha256": None, "bookDataSha256": DIGEST, "signatureSha256": None,
    "checkerDirectory": None,
    "executables": [{"role": "engine", "path": "/opt/arta/bin/arta", "sha256": DIGEST},
                    {"role": "engineReader", "path": "/opt/arta/bin/reader", "sha256": DIGEST},
                    {"role": "adapter", "path": "/opt/arta/bin/adapter", "sha256": DIGEST}],
    "adapterFiles": [{"path": "/opt/arta/conformance/engine_adapter.py", "sha256": DIGEST},
                     {"path": "/opt/arta/conformance/engine_observation.py", "sha256": DIGEST},
                     {"path": "/opt/arta/conformance/engine-v030-book.json", "sha256": DIGEST}]}


def sample() -> dict[str, JSON]:
    value = json.loads(SAMPLE.read_bytes())
    assert isinstance(value, dict)
    return value


def changed(document: dict[str, JSON], change: Callable[[dict[str, JSON]], object]) -> bytes:
    copied = copy.deepcopy(document)
    change(copied)
    return json.dumps(copied, ensure_ascii=False).encode()


def run(document: dict[str, JSON], index: int) -> dict[str, JSON]:
    runs = document["runs"]
    assert isinstance(runs, list)
    value = runs[index]
    assert isinstance(value, dict)
    return value


def arta_lean_pin() -> dict[str, JSON]:
    return {**PIN, "side": "artaLean", "checkerDirectory": "/opt/arta/checker",
            "lakeManifestSha256": DIGEST, "signatureSha256": DIGEST,
            "executables": [{"role": "artaLean", "path": "/opt/arta/checker/.lake/build/bin/arta-lean",
                             "sha256": DIGEST},
                            {"role": "adapter", "path": "/opt/arta/bin/adapter", "sha256": DIGEST}],
            "adapterFiles": []}


def list_cases(directory: Path, *names: str) -> None:
    (directory / CASE_LIST).write_bytes(json.dumps({"schema": CASE_LIST_SCHEMA, "cases": names}).encode())


class Cases(unittest.TestCase):
    def assertRefused(self, raw: bytes, path: str, words: str) -> None:
        error = parse_case(raw)
        self.assertIsInstance(error, FormatError, "the case was accepted")
        assert isinstance(error, FormatError)
        self.assertEqual(error.path, path, error)
        self.assertIn(words, error.message)

    def test_sample_parses(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        assert isinstance(case, Case), case
        self.assertEqual(case.runs[1].page_form, PageForm.BOOK_ENTRY_HEADING)
        self.assertIsInstance(case.expected, ExpectedReading)

    def test_sample_text_digest_is_current(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        assert isinstance(case, Case)
        text = (ROOT.parent / case.text).read_bytes()
        self.assertEqual(hashlib.sha256(text).hexdigest(), case.text_sha256)

    def test_verbatim_zero_smul_refusal_matches_the_capture(self) -> None:
        self.assertPilot("zero_smul-statement", "indexed accepted", "zero_smul verbatim",
                         "unsupported", shared_context=False)
        case = parse_case(SAMPLE.read_bytes())
        assert isinstance(case, Case), case
        (engine,) = (run for run in case.runs if run.side is Side.ENGINE)
        (diagnostic,) = engine.diagnostics
        self.assertIsNotNone(diagnostic.span)
        assert diagnostic.span is not None
        self.assertEqual((diagnostic.span.start, diagnostic.span.end), (55, 83))
        self.assertIs(diagnostic.span_source, SpanSource.OBSERVER)

    def test_published_zero_smul_has_its_own_engine_case(self) -> None:
        self.assertPilot("zero_smul-published-statement", None, "zero_smul published", "accepted",
                         shared_context=False)

    def test_parallelogram_is_accepted_on_both_sides(self) -> None:
        self.assertPilot("parallelogram-statement", "indexed parallelogram", "parallelogram paired",
                         "accepted", shared_context=True)

    def assertPilot(self, case_id: str, arta_lean: str | None, engine: str,
                    engine_outcome: str, *, shared_context: bool) -> None:
        case_file = ROOT / "cases" / case_id / "case.json"
        self.assertTrue(case_file.is_file(), case_file)
        case = parse_case(case_file.read_bytes())
        assert isinstance(case, Case), case
        self.assertEqual(case.id, case_id)
        self.assertIs(case.shared_context, shared_context)
        text = (ROOT.parent / case.text).read_bytes()
        self.assertEqual(hashlib.sha256(text).hexdigest(), case.text_sha256)
        runs = {run.side: run for run in case.runs}
        self.assertEqual(set(runs), {Side.ENGINE, Side.ARTA_LEAN} if arta_lean else {Side.ENGINE})
        self.assertEqual(runs[Side.ENGINE].outcome.value, engine_outcome)
        entry = captured_run("engine", engine)
        native = read_engine_native(entry.record, entry.exit)
        self.assertEqual(runs[Side.ENGINE].outcome, native.outcome)
        self.assertEqual(runs[Side.ENGINE].stages, native.stages)
        self.assertEqual(case.theorem, entry.argv[entry.argv.index("--theorem") + 1])
        self.assertIs(runs[Side.ENGINE].page_form, PageForm.BOOK_ENTRY_HEADING)
        if native.cause_code is not None:
            (diagnostic,) = runs[Side.ENGINE].diagnostics
            self.assertEqual(diagnostic.code, native.cause_code)
            self.assertEqual(diagnostic.stage, native.stages[0].name)
        if arta_lean:
            entry = captured_run("artaLean", arta_lean)
            native_lean = read_arta_lean_native(entry.record, entry.exit)
            self.assertEqual(runs[Side.ARTA_LEAN].outcome, native_lean.outcome)
            self.assertEqual(runs[Side.ARTA_LEAN].stages, native_lean.stages)
            self.assertEqual(case.text, entry.argv[2])

    def test_engine_run_names_its_page_form(self) -> None:
        self.assertRefused(changed(sample(), lambda d: run(d, 1).update(pageForm=None)),
                           "$.runs[1].pageForm", "page form")

    def test_arta_lean_run_has_no_page_form(self) -> None:
        self.assertRefused(changed(sample(), lambda d: run(d, 0).update(pageForm="authoredPage")),
                           "$.runs[0].pageForm", "page form")

    def test_page_form_is_a_closed_set(self) -> None:
        self.assertRefused(changed(sample(), lambda d: run(d, 1).update(pageForm="wrapped")),
                           "$.runs[1].pageForm", "expected one of")

    def test_shared_context_must_be_stated(self) -> None:
        self.assertRefused(changed(sample(), lambda d: d.pop("sharedContext", None)),
                           "$", "missing field 'sharedContext'")

    def test_shared_context_requires_two_runs(self) -> None:
        document = sample()
        document.update(sharedContext=True, runs=[run(document, 0)])
        self.assertRefused(json.dumps(document).encode(), "$.sharedContext", "two runs")

    def test_engine_run_has_no_author_options(self) -> None:
        for field, value in (("junk", "fail"), ("proseStrict", False)):
            with self.subTest(field=field):
                document = sample()
                invocation = run(document, 1)["invocation"]
                assert isinstance(invocation, dict)
                invocation[field] = value
                self.assertRefused(json.dumps(document).encode(), "$.runs[1].invocation",
                                   "only it, states junk and proseStrict")

    def test_missing_invocation_is_refused(self) -> None:
        self.assertRefused(changed(sample(), lambda d: run(d, 0).pop("invocation")),
                           "$.runs[0]", "missing field 'invocation'")

    def test_case_records_no_interface_hash(self) -> None:
        """The hash covers every source of the checker, and the manifest is its one record."""
        for path in sorted((ROOT / "cases").glob("*/case.json")):
            with self.subTest(case=path.parent.name):
                self.assertNotIn("interface", sorted(json.loads(path.read_bytes())))
        document = {**sample(), "interface": "0" * 64}
        self.assertRefused(json.dumps(document).encode(), "$", "unknown field 'interface'")

    def test_negative_run_names_a_diagnostic(self) -> None:
        self.assertRefused(changed(sample(), lambda d: run(d, 0).update(outcome="defective")),
                           "$.runs[0].diagnostics", "names its diagnostic")

    def test_expected_reading_has_the_record_shape(self) -> None:
        def change(document: dict[str, JSON]) -> None:
            expected = document["expected"]
            assert isinstance(expected, dict)
            reading = expected["reading"]
            assert isinstance(reading, dict)
            statement = reading["statement"]
            assert isinstance(statement, dict)
            statement["binders"] = [{"id": "F"}]
        self.assertRefused(changed(sample(), change), "$.expected.reading.statement.binders[0]",
                           "missing field")

    def test_expected_proof_refuses_duplicate_expansion_indices(self) -> None:
        record: JSON = json.loads((ROOT / "fixtures/zero_smul/record.json").read_bytes())
        assert isinstance(record, dict)
        proof = record["proof"]
        assert isinstance(proof, list)
        first, second = proof[2:4]
        assert isinstance(first, dict) and isinstance(second, dict)
        second["expansionIndex"] = first["expansionIndex"]
        self.assertRefused(
            changed(sample(), lambda d: d.update(
                expected={"reading": {"statement": None, "proof": [first, second]}})),
            "$.expected.reading.proof[1].expansionIndex", "strictly increasing",
        )

    def test_read_pattern_holds_a_span(self) -> None:
        def change(document: dict[str, JSON]) -> None:
            expected = document["expected"]
            assert isinstance(expected, dict)
            reading = expected["reading"]
            assert isinstance(reading, dict)
            statement = reading["statement"]
            assert isinstance(statement, dict)
            statement["conclusion"] = {"read": {"start": 3}}
        self.assertRefused(changed(sample(), change),
                           "$.expected.reading.statement.conclusion.read", "missing field 'end'")


class CaseLists(unittest.TestCase):
    def test_a_list_names_each_case_once(self) -> None:
        def raw(*cases: str, schema: str = CASE_LIST_SCHEMA) -> bytes:
            return json.dumps({"schema": schema, "cases": cases}).encode()

        self.assertEqual(parse_case_list(raw("two", "one")), ("one", "two"))
        for refused, path in ((raw(), "$.cases"), (raw("one", "one"), "$.cases"),
                              (raw("one/case"), "$.cases[0]"), (raw("one", schema="arta-case/1"), "$.schema")):
            with self.subTest(refused):
                error = parse_case_list(refused)
                assert isinstance(error, FormatError), "the list was accepted"
                self.assertEqual(error.path, path)


class Pins(unittest.TestCase):
    def test_engine_pin_parses(self) -> None:
        self.assertIsInstance(parse_pin(json.dumps(PIN).encode()), Pin)

    def test_checker_directory_must_be_stated(self) -> None:
        error = parse_pin(changed(PIN, lambda d: d.pop("checkerDirectory")))
        assert isinstance(error, FormatError), "the pin was accepted"
        self.assertEqual(error.path, "$")
        self.assertIn("missing field 'checkerDirectory'", error.message)

    def test_arta_lean_pin_names_the_built_binary(self) -> None:
        document = arta_lean_pin()
        pin = parse_pin(json.dumps(document).encode())
        assert isinstance(pin, Pin), pin
        self.assertEqual(pin.checker_directory, "/opt/arta/checker")

        executables = document["executables"]
        assert isinstance(executables, list) and isinstance(executables[0], dict)
        executables[0]["path"] = "/opt/arta/checker/arta-lean"
        error = parse_pin(json.dumps(document).encode())
        assert isinstance(error, FormatError), "the launcher was accepted"
        self.assertEqual(error.path, "$.executables[0].path")
        self.assertIn("built binary", error.message)

    def test_only_arta_lean_pin_names_a_checker_directory(self) -> None:
        for pin in ({**arta_lean_pin(), "checkerDirectory": None},
                    {**PIN, "checkerDirectory": "/opt/arta/checker"}):
            with self.subTest(side=pin["side"]):
                error = parse_pin(json.dumps(pin).encode())
                assert isinstance(error, FormatError), "the pin was accepted"
                self.assertEqual(error.path, "$.checkerDirectory")
                self.assertIn("only", error.message)

    def test_a_pin_fixes_what_the_runner_can_compare_on_its_side(self) -> None:
        """The engine reports neither its dependencies nor its signatures, so an engine's pin has no word on them."""
        for field in ("lakeManifestSha256", "signatureSha256"):
            for pin in ({**arta_lean_pin(), field: None}, {**PIN, field: DIGEST}):
                with self.subTest(field=field, side=pin["side"]):
                    error = parse_pin(json.dumps(pin).encode())
                    assert isinstance(error, FormatError), "the pin was accepted"
                    self.assertEqual(error.path, f"$.{field}")
                    self.assertIn("only", error.message)

    def test_engine_pin_owns_both_executables(self) -> None:
        document = copy.deepcopy(PIN)
        executables = document["executables"]
        assert isinstance(executables, list)
        del executables[1]
        error = parse_pin(json.dumps(document).encode())
        assert isinstance(error, FormatError)
        self.assertEqual(error.path, "$.executables")
        self.assertIn("engineReader", error.message)

    def test_executable_path_is_absolute(self) -> None:
        document = copy.deepcopy(PIN)
        executables = document["executables"]
        assert isinstance(executables, list) and isinstance(executables[0], dict)
        executables[0]["path"] = "bin/arta"
        error = parse_pin(json.dumps(document).encode())
        assert isinstance(error, FormatError)
        self.assertEqual(error.path, "$.executables[0].path")

    def test_engine_pin_covers_adapter_sources_and_book_asset(self) -> None:
        missing = parse_pin(changed(PIN, lambda d: d.pop("adapterFiles")))
        assert isinstance(missing, FormatError)
        self.assertEqual(missing.path, "$")
        self.assertIn("adapterFiles", missing.message)
        for index, name in enumerate(("engine_adapter.py", "engine_observation.py", "engine-v030-book.json")):
            with self.subTest(omitted=name):
                document = copy.deepcopy(PIN)
                files = document["adapterFiles"]
                assert isinstance(files, list)
                del files[index]
                error = parse_pin(json.dumps(document).encode())
                assert isinstance(error, FormatError)
                self.assertEqual(error.path, "$.adapterFiles")
                self.assertIn(name, error.message)
        duplicate = copy.deepcopy(PIN)
        files = duplicate["adapterFiles"]
        assert isinstance(files, list)
        files.append(copy.deepcopy(files[0]))
        error = parse_pin(json.dumps(duplicate).encode())
        assert isinstance(error, FormatError)
        self.assertEqual(error.path, "$.adapterFiles")
        self.assertIn("appears once", error.message)


if __name__ == "__main__":
    unittest.main()
