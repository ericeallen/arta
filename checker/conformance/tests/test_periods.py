# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""The one stated difference between the two tools' texts: a statement sentence's final period."""
from __future__ import annotations

import contextlib
import io
import json
import shutil
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from conformance import run as runner
from conformance.cases import Case, ExpectedReading, parse_case
from conformance.codec import Refusal
from conformance.compare import Relation, compare
from conformance.judge import RELEASE
from conformance.periods import ENGINE_PAGE, CaseTexts, case_texts
from conformance.record import Diagnostic, Record, Side, Span, SpanSource, parse_record
from scripts.migrate_repo_periods import load_engine_printed_pairs
from tests.test_cases import ROOT, SAMPLE, list_cases
from tests.test_record import FIXTURE

REPOSITORY = ROOT.parents[1]


def parsed(case_file: Path) -> Case:
    case = parse_case(case_file.read_bytes())
    assert isinstance(case, Case), case
    return case


def shipped_cases() -> dict[Path, Case]:
    return {path: parsed(path) for path in runner.listed_cases(ROOT / "cases")}


def runs_both_sides(case: Case) -> bool:
    return {run.side for run in case.runs} == set(Side)


class Periods(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.case_file = Path(directory.name) / "case.json"
        self.page_file = self.case_file.with_name(ENGINE_PAGE)
        self.case = parsed(SAMPLE)

    def pair(self, page: bytes, manuscript: bytes) -> CaseTexts:
        self.page_file.write_bytes(page)
        return case_texts(self.case, self.case_file, manuscript)

    def test_every_published_pair_differs_only_in_its_statement_periods(self) -> None:
        pairs = load_engine_printed_pairs(REPOSITORY)
        self.assertEqual(len(pairs), 11)
        for entry in pairs:
            with self.subTest(entry.name):
                page, manuscript = entry.printed_path.read_bytes(), entry.manuscript_path.read_bytes()
                texts = self.pair(page, manuscript)
                self.assertEqual((texts.authored, texts.engine_page), (manuscript, page))
                self.assertTrue(texts.removed)
                self.assertEqual({page[offset:offset + 1] for offset in texts.removed}, {b"."})

    def test_every_offset_moves_past_exactly_the_removed_periods(self) -> None:
        for entry in load_engine_printed_pairs(REPOSITORY):
            with self.subTest(entry.name):
                page = entry.printed_path.read_bytes()
                texts = self.pair(page, entry.manuscript_path.read_bytes())
                for offset in range(len(page) + 1):
                    kept = bytes(byte for index, byte in enumerate(page[:offset])
                                 if index not in texts.removed)
                    self.assertEqual(texts.authored[:texts.in_authored_text(offset)], kept)

    def test_shipped_pairs_keep_the_engines_published_page(self) -> None:
        published = {entry.target: entry for entry in load_engine_printed_pairs(REPOSITORY)}
        both = {path: case for path, case in shipped_cases().items() if runs_both_sides(case)}
        self.assertEqual({case.id for case in both.values()},
                         {"zero_smul-statement", "parallelogram-statement"})
        for path, case in both.items():
            with self.subTest(case.id):
                texts = case_texts(case, path, (ROOT.parent / case.text).read_bytes())
                self.assertEqual(texts.engine_page, published[case.theorem].printed_path.read_bytes())

    def test_a_case_for_one_side_has_one_text(self) -> None:
        for run in self.case.runs:
            with self.subTest(run.side):
                self.assertEqual(case_texts(replace(self.case, runs=(run,)), self.case_file, b"text."),
                                 CaseTexts(b"text.", b"text.", ()))

    def test_a_pair_that_differs_otherwise_is_refused(self) -> None:
        page = "Theorem 1.2 t\n  Let n ∈ ℕ.\n  Then n + 1.5 = n + 1.5.\n".encode()
        heading = "Theorem 1.2 t\n  Let n ∈ ℕ\n  Then n + 1.5 = n + 1.5\n".encode()
        proof = b"Proof\n  Then n + 1.5 = n + 1.5, as desired\n    := rfl\n"
        self.assertEqual(self.pair(page, heading + proof).removed, (29, 55))
        for name, other_page, manuscript in (
            ("manuscript keeps its periods", page, page + proof),
            ("manuscript keeps one period", page, heading.replace("ℕ".encode(), "ℕ.".encode()) + proof),
            ("manuscript lost a decimal point", page, heading.replace(b"1.5", b"15", 1) + proof),
            ("another word", page, heading.replace(b"Let", b"Fix") + proof),
            ("another space", page, heading.replace(b"  Then", b"   Then") + proof),
            ("no proof", page, heading),
            ("text between heading and proof", page, heading + b"  Then n = n\n" + proof),
            ("page without periods", heading, heading + proof),
            ("page without its last period", page[:-2] + b"\n", heading + proof),
            ("page with a proof", page + proof, heading + proof),
            ("empty page", b"", heading + proof),
        ):
            with self.subTest(name), self.assertRaises(Refusal):
                self.pair(other_page, manuscript)

    def test_a_case_for_both_sides_needs_the_engines_page(self) -> None:
        with self.assertRaisesRegex(Refusal, ENGINE_PAGE):
            case_texts(self.case, self.case_file, (ROOT.parent / self.case.text).read_bytes())

    def test_an_engine_reading_is_compared_in_the_cases_text(self) -> None:
        # The engine's spans count the heading's period: its sentence ends at 84, the formula at 83.
        texts = case_texts(self.case, SAMPLE, (ROOT.parent / self.case.text).read_bytes())
        reading = parse_record(FIXTURE.read_bytes())
        assert isinstance(reading, Record) and reading.statement is not None
        self.assertEqual(reading.statement.span, Span(0, 83))
        shaping = Diagnostic("statement shaping", "unsupported-heading-conclusion", Span(55, 84),
                             SpanSource.OBSERVER)
        engine = replace(reading, statement=replace(reading.statement, span=Span(0, 84)),
                         diagnostics=(shaping,))
        moved = texts.record_in_authored_text(engine)
        self.assertEqual(moved, replace(reading, diagnostics=(replace(shaping, span=Span(55, 83)),)))
        assert isinstance(self.case.expected, ExpectedReading)
        self.assertEqual(compare(moved, self.case.expected, Relation.ERASED), ())
        self.assertTrue(compare(engine, self.case.expected, Relation.ERASED))

    def test_the_runner_refuses_a_case_whose_pair_has_drifted(self) -> None:
        cases = self.case_file.parent / "cases"
        shutil.copytree(SAMPLE.parent, cases / SAMPLE.parent.name)
        list_cases(cases, SAMPLE.parent.name)
        page = cases / SAMPLE.parent.name / ENGINE_PAGE
        self.assertIn("no pin for", self.cause(cases))
        page.write_bytes(page.read_bytes().replace("0 • v".encode(), "1 • v".encode()))
        self.assertIn(ENGINE_PAGE, self.cause(cases))

    def cause(self, cases: Path) -> str:
        output = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(io.StringIO()):
            status = runner._run_cases(runner.Pair({}, (), {}), cases, RELEASE.parse("0.4.2", "$"),
                                       None, self.case_file.parent)
        self.assertEqual(status, 1)
        return output.getvalue()


if __name__ == "__main__":
    unittest.main()
