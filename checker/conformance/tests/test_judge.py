# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Case decisions for missing observations, verdict differences, and allowances."""
from __future__ import annotations

import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

from conformance.cases import Case, ExpectedReading, FrozenReference, parse_case
from conformance.codec import Refusal
from conformance.compare import Difference
from conformance.judge import (
    ALLOWANCE, RELEASE, Allowance, Decision, Observed, RunKey, defined_footnotes, judge,
    parse_allowances, resolve_footnote, resolve_footnote_text, run_key,
)
from conformance.record import (
    App, Const, Instance, Invocation, InvocationKind, Junk, NatLit, Outcome, Record, parse_record,
)
from fixtures.native import captured_run
from tests.test_cases import ROOT, SAMPLE
from tests.test_record import FIXTURE, encode, engine_refusal, wrap_capture


class Judge(unittest.TestCase):
    def setUp(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        record = parse_record(FIXTURE.read_bytes())
        assert isinstance(case, Case) and isinstance(record, Record)
        self.case = replace(case, runs=case.runs[:1])
        self.expected_run = self.case.runs[0]
        self.key: RunKey = run_key(self.expected_run)
        self.record = replace(record, case=case.id)
        self.text = (ROOT.parent / case.text).read_bytes()
        self.release = RELEASE.parse("0.4.0", "$")

    def evaluate(self, case: Case, *allowances: Allowance) -> Decision:
        observations = {self.key: Observed(self.record, self.record.native, {}, ())}
        return judge(case, observations, allowances, self.release, text=self.text).decision

    def test_missing_observation_is_inconclusive(self) -> None:
        result = judge(self.case, {}, (), self.release, text=self.text)
        self.assertIs(result.decision, Decision.INCONCLUSIVE)

    def test_allowance_must_match_the_entire_set(self) -> None:
        run = replace(self.expected_run, outcome=Outcome.DEFECTIVE)
        case = replace(self.case, runs=(run,))
        allowance = Allowance(case.id, run.side, run.invocation, self.record.pin,
                              (Difference("$", "outcome", None, "defective", "accepted"),),
                              "7-books-and-modules.md[^clauses]", "maintainer",
                              RELEASE.parse("0.5.0", "$"))
        self.assertIs(self.evaluate(case, allowance), Decision.ALLOWED)
        self.assertIs(self.evaluate(replace(case, runs=(replace(run, stages=()),)), allowance),
                      Decision.RED)
        self.assertIs(self.evaluate(self.case, allowance), Decision.RED)
        self.assertIs(self.evaluate(case, replace(allowance, expires=self.release)), Decision.RED)
        self.assertIs(self.evaluate(case, replace(allowance, pin="a" * 64)), Decision.RED)

    def test_early_engine_stop_is_judged_from_its_record_and_expectation(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        record = parse_record(encode(engine_refusal()))
        assert isinstance(case, Case) and isinstance(record, Record)
        run = replace(case.runs[1], invocation=record.invocation, outcome=record.outcome,
                      stages=record.stages, diagnostics=record.diagnostics)
        case = replace(case, runs=(run,), expected=ExpectedReading(None, None))
        result = judge(case, {run_key(run): Observed(record, record.native, {}, ())},
                       (), self.release, text=self.text)
        self.assertIs(result.decision, Decision.PASS)

    def test_nonaccepted_run_must_supply_the_expected_readings(self) -> None:
        record = parse_record(encode(engine_refusal()))
        assert isinstance(record, Record)
        run = replace(self.expected_run, side=record.side, invocation=record.invocation, outcome=record.outcome,
                      stages=record.stages, diagnostics=record.diagnostics)
        assert self.record.statement is not None and self.record.proof is not None
        for expect in (ExpectedReading(self.record.statement, None), ExpectedReading(None, self.record.proof)):
            with self.subTest(expect_statement=expect.statement is not None):
                case = replace(self.case, runs=(run,), expected=expect)
                result = judge(case, {run_key(run): Observed(record, record.native, {}, ())},
                               (), self.release, text=self.text)
                self.assertIs(result.decision, Decision.RED)

    def test_verbatim_heading_stop_cannot_satisfy_a_statement_reading(self) -> None:
        case = parse_case(SAMPLE.read_bytes())
        record = parse_record(encode(wrap_capture("engine", captured_run("engine", "zero_smul verbatim"))))
        assert isinstance(case, Case) and isinstance(record, Record)
        engine_run = case.runs[1]
        result = judge(replace(case, runs=(engine_run,)), {
            run_key(engine_run): Observed(record, record.native, {}, ()),
        }, (), self.release, text=self.text)
        self.assertIs(result.decision, Decision.RED)
        (difference,) = result.runs[0].differences
        self.assertEqual((difference.field, difference.observed), ("statement", None))
        allowance = Allowance(case.id, engine_run.side, engine_run.invocation, record.pin,
                              (difference,), "7-books-and-modules.md[^clauses]", "engine",
                              RELEASE.parse("0.5.0", "$"))
        raw = ALLOWANCE.render(allowance)
        parsed = parse_allowances([raw], "$")
        allowed = judge(replace(case, runs=(engine_run,)), {
            run_key(engine_run): Observed(record, record.native, {}, ()),
        }, parsed, self.release, text=self.text)
        self.assertIs(allowed.decision, Decision.ALLOWED)
        assert allowed.runs[0].allowance is not None
        self.assertEqual(allowed.runs[0].allowance.footnote, "7-books-and-modules.md[^clauses]")
        expired = judge(replace(case, runs=(engine_run,)), {
            run_key(engine_run): Observed(record, record.native, {}, ()),
        }, parsed, RELEASE.parse("0.5.0", "$"), text=self.text)
        self.assertIs(expired.decision, Decision.RED)
        self.assertEqual(expired.runs[0].cause, "allowance expired")

    def test_allowance_requires_a_definition_footnote(self) -> None:
        allowance = Allowance(self.case.id, self.expected_run.side, self.expected_run.invocation,
                              self.record.pin,
                              (Difference("$", "outcome", None, "defective", "accepted"),),
                              "7-books-and-modules.md[^clauses]", "maintainer",
                              RELEASE.parse("0.5.0", "$"))
        raw = ALLOWANCE.render(allowance)
        assert isinstance(raw, dict)
        missing = dict(raw)
        missing.pop("footnote")
        with self.assertRaises(Refusal):
            parse_allowances([missing], "$")
        for bad in ("", "clauses", "-".join(("2026", "12", "31")), "7-books-and-modules.md", "[^clauses]"):
            with self.subTest(bad=bad):
                with self.assertRaises(Refusal):
                    parse_allowances([{**raw, "footnote": bad}], "$")

    def test_resolve_footnote_checks_chapter_and_defined_label(self) -> None:
        definition = ROOT.parent.parent / "docs/definition"
        resolve_footnote("7-books-and-modules.md[^clauses]", definition, "$.allowances[0].footnote")
        with self.assertRaisesRegex(Refusal, "7-BOOKS-and-modules.md"):
            resolve_footnote("7-BOOKS-and-modules.md[^clauses]", definition, "$.allowances[0].footnote")
        with self.assertRaisesRegex(Refusal, "typo"):
            resolve_footnote("7-books-and-modules.md[^typo]", definition, "$.allowances[0].footnote")
        with self.assertRaisesRegex(Refusal, "missing.md"):
            resolve_footnote("missing.md[^absent]", definition, "$.allowances[0].footnote")

        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            chapter = root / "chapter.md"
            chapter.write_text(
                "Prose citing[^onlyref], [^gone], [^goneblank], [^real], [^after], and[^aftercode].\n\n"
                "```markdown\n"
                "[^fenced]: Not a real definition.\n"
                "```\n\n"
                "<!--\n"
                "[^gone]: Withdrawn.\n"
                "-->\n\n"
                "<!--\n"
                "Withdrawn with a blank line inside.\n\n"
                "[^goneblank]: Still inside comment.\n"
                "-->\n\n"
                "<!-- single line comment -->\n"
                "[^after]: Active after single-line comment.\n\n"
                "Paragraph interrupted by a comment\n"
                "<!--\n"
                "[^goneafterpara]: Withdrawn right after a paragraph.\n"
                "-->\n\n"
                "<pre>\n"
                "[^inpre]: Inside raw HTML block.\n"
                "</pre>\n\n"
                "<div>\n"
                "[^indiv]: Inside HTML block container.\n"
                "</div>\n\n"
                "    <!--\n"
                "[^aftercode]: Active after an indented code block.\n\n"
                "[^real]: Actual definition.\n",
                encoding="utf-8",
            )
            outside = root.parent / f"{root.name}-outside.md"
            outside.write_text("[^escaped]: Outside.\n", encoding="utf-8")
            self.addCleanup(outside.unlink, missing_ok=True)
            (root / "linked.md").symlink_to(outside)

            for good in ("chapter.md[^real]", "chapter.md[^after]", "chapter.md[^aftercode]"):
                with self.subTest(good=good):
                    resolve_footnote(good, root, "$")
            for bad in (
                "CHAPTER.md[^real]",
                "chapter.md[^onlyref]",
                "chapter.md[^fenced]",
                "chapter.md[^gone]",
                "chapter.md[^goneblank]",
                "chapter.md[^goneafterpara]",
                "chapter.md[^inpre]",
                "chapter.md[^indiv]",
                "linked.md[^escaped]",
            ):
                with self.subTest(bad=bad):
                    with self.assertRaises(Refusal):
                        resolve_footnote(bad, root, "$")

    def test_defined_footnotes_ignores_list_and_blockquote_inactive_notes(self) -> None:
        # List markers wrap an HTML comment and a fenced code block
        # ahead of an active footnote definition.
        review_control = (
            "See[^gone], [^fenced] and [^ok].\n\n"
            "- <!--\n"
            "  [^gone]: Withdrawn.\n"
            "  -->\n\n"
            "- ```text\n"
            "  [^fenced]: Example.\n"
            "  ```\n\n"
            "[^ok]: Active.\n"
        )
        self.assertEqual(defined_footnotes(review_control), frozenset({"ok"}))
        resolve_footnote_text("chapter.md[^ok]", review_control, "$")
        for inactive in ("chapter.md[^gone]", "chapter.md[^fenced]"):
            with self.subTest(inactive=inactive):
                with self.assertRaises(Refusal):
                    resolve_footnote_text(inactive, review_control, "$")

        nested = (
            "1. <!--\n"
            "   [^ordered_gone]: Commented inside an ordered list.\n"
            "   -->\n\n"
            "- 1. ```\n"
            "     [^nested_fence]: Fenced inside nested lists.\n"
            "     ```\n\n"
            "> <!--\n"
            "> [^bq_gone]: Commented inside a blockquote.\n"
            "> -->\n\n"
            "> ```\n"
            "> [^bq_fence]: Fenced inside a blockquote.\n"
            "> ```\n\n"
            "> - <!--\n"
            ">   [^bq_list_gone]: Commented inside a list in a blockquote.\n"
            ">   -->\n\n"
            "- ```\n"
            "  [^unclosed_list_fence]: Unclosed fence ends when its list ends.\n\n"
            "[^after_unclosed_list]: Active after list closes.\n\n"
            "> ```\n"
            "> [^unclosed_bq_fence]: Unclosed fence ends when its blockquote ends.\n\n"
            "[^after_unclosed_bq]: Active after blockquote closes.\n\n"
            "- item\n\n"
            "      [^list_indented_code]: Indented code inside a list item.\n\n"
            "-\t```\n"
            "\t[^tabbed_fence]: Tab-indented fence inside a list.\n"
            "\t```\n\n"
            "[^outer]: <!--\n"
            "    [^fn_commented]: Commented inside a footnote body.\n"
            "    -->\n\n"
            "[^active_after_all]: Still active.\n"
        )
        self.assertEqual(
            defined_footnotes(nested),
            frozenset({"after_unclosed_list", "after_unclosed_bq", "outer", "active_after_all"}),
        )

    def test_defined_footnotes_matches_all_98_shipped_labels(self) -> None:
        definition = ROOT.parent.parent / "docs/definition"
        expected: dict[str, frozenset[str]] = {
            "1-introduction.md": frozenset({"preview"}),
            "2-concrete-syntax.md": frozenset({
                "bare", "characters", "layout", "numerals", "period", "spacing", "spelling",
                "suchthat-column", "tabs",
            }),
            "3-abstract-syntax.md": frozenset({"fact-names"}),
            "4-formulas.md": frozenset({"admissible", "ambiguity", "proof-arguments"}),
            "5-sentences.md": frozenset({
                "choose-obligation", "closer-credit", "local-credit", "rule-constants",
            }),
            "6-derived-forms.md": frozenset({
                "again", "app", "baseline", "carrier", "cases", "chain-references", "choose", "citations",
                "claimforms", "closing", "completing", "contradiction-rule", "contradiction-term",
                "desired-result", "each-choice-binder", "equation", "formula", "further-forms",
                "groups", "induction", "leads", "let-forms", "names", "naming-binders",
                "negation", "no-hypothesis", "operations", "parts", "reason-words", "reasons",
                "simp", "split-parts", "strong", "suppositions", "symmetry", "tactics", "take",
                "terms", "typed", "undefined-forms", "unused-claims", "word-claims",
            }),
            "7-books-and-modules.md": frozenset({
                "applications", "book", "cited-parts", "clauses", "definitions", "directives",
                "external-chunks", "headings", "holes", "imports", "items", "kinds", "numbers",
                "order", "preamble", "prose-false", "scope", "scope-irreducible", "scope-names",
                "scopes", "standing",
            }),
            "8-checking.md": frozenset({
                "arta-lean", "kernel", "occurrence", "preview", "qualified", "statement-page",
            }),
            "9-soundness.md": frozenset(),
            "A-full-grammar.md": frozenset({
                "capitals", "ellipsis", "endings", "meanings", "reserved", "symbols",
            }),
            "B-vocabulary-and-notation.md": frozenset({"consequence", "nouns", "rows", "trans"}),
            "C-host-assumptions.md": frozenset(),
            "D-auxiliary-definitions.md": frozenset({"closers"}),
            "E-planned-language.md": frozenset(),
        }
        shipped_chapters = {path.name for path in definition.glob("*.md")}
        self.assertEqual(shipped_chapters, set(expected))
        self.assertEqual(sum(len(labels) for labels in expected.values()), 98)
        for chapter, labels in expected.items():
            with self.subTest(chapter=chapter):
                text = (definition / chapter).read_text(encoding="utf-8")
                self.assertEqual(defined_footnotes(text), labels)
                for label in sorted(labels):
                    resolve_footnote(f"{chapter}[^{label}]", definition, "$.allowances[0].footnote")

    def test_defined_footnotes_ignores_ordered_list_continuation_inactive_notes(self) -> None:
        # Inactive footnote definitions inside a second ordered-list item (HTML comment,
        # tilde fence, or backtick fence) must not count as active definitions.
        controls = (
            (
                "ordered_list_html_comment",
                "See[^gone] and [^ok].\n\n"
                "1. first\n"
                "2. <!--\n"
                "   [^gone]: Withdrawn.\n"
                "   -->\n\n"
                "[^ok]: Active.\n",
            ),
            (
                "ordered_list_tilde_fence",
                "See[^gone] and [^ok].\n\n"
                "1. first\n"
                "2. ~~~\n"
                "   [^gone]: Withdrawn.\n"
                "   ~~~\n\n"
                "[^ok]: Active.\n",
            ),
            (
                "ordered_list_backtick_fence",
                "See[^gone] and [^ok].\n\n"
                "1. first\n"
                "2. ```\n"
                "   [^gone]: Withdrawn.\n"
                "   ```\n\n"
                "[^ok]: Active.\n",
            ),
            (
                "ordered_list_loose_html_comment",
                "See[^gone] and [^ok].\n\n"
                "1. first\n\n"
                "2. <!--\n"
                "   [^gone]: Withdrawn.\n"
                "   -->\n\n"
                "[^ok]: Active.\n",
            ),
            (
                "ordered_list_four_tilde_fence",
                "See[^gone] and [^ok].\n\n"
                "1. first\n"
                "2. ~~~~\n"
                "   [^gone]: Withdrawn.\n"
                "   ~~~~\n\n"
                "[^ok]: Active.\n",
            ),
        )
        for case_name, text in controls:
            with self.subTest(case=case_name):
                self.assertEqual(defined_footnotes(text), frozenset({"ok"}))
                resolve_footnote_text("chapter.md[^ok]", text, "$")
                with self.assertRaises(Refusal):
                    resolve_footnote_text("chapter.md[^gone]", text, "$")

    def test_allowance_counts_repeated_differences(self) -> None:
        peer = parse_record(encode(wrap_capture("engine", captured_run("engine", "parallelogram paired"))))
        assert isinstance(peer, Record) and self.record.statement is not None
        run = replace(self.expected_run, side=peer.side, invocation=peer.invocation, stages=peer.stages)
        peer = replace(peer, pin="b" * 64)
        reference = replace(self.record, proof=None)
        case = replace(self.case, runs=(self.expected_run, run), shared_context=True,
                       proof_region=None, expected=ExpectedReading(reference.statement, None))
        records = {self.key: Observed(reference, reference.native, {}, ()),
                   run_key(run): Observed(peer, peer.native, {}, ())}
        result = judge(case, records, (), self.release, text=self.text).runs[1]
        difference, repeated = result.differences
        self.assertEqual(difference, repeated)
        allowance = Allowance(case.id, run.side, run.invocation, peer.pin, (difference,),
                              "7-books-and-modules.md[^clauses]", "maintainer",
                              RELEASE.parse("0.5.0", "$"))
        self.assertIs(judge(case, records, (allowance,), self.release,
                            text=self.text).runs[1].decision, Decision.RED)
        raw = ALLOWANCE.render(replace(allowance, differences=(difference, repeated)))
        allowances = parse_allowances([raw], "$")
        self.assertIs(judge(case, records, allowances, self.release,
                            text=self.text).runs[1].decision, Decision.ALLOWED)

    def test_same_pin_frozen_reference_does_not_apply_port_renames(self) -> None:
        case = replace(self.case, expected=FrozenReference("frozen.json.gz"))
        records = {self.key: Observed(self.record, self.record.native, {}, ())}
        result = judge(case, records, (), self.release, text=self.text, reference=self.record,
                       renamed_constants={"Eq": "RenamedEq"})
        self.assertIs(result.decision, Decision.PASS)

    def test_same_pin_nonaccepted_run_still_compares_exactly(self) -> None:
        old = parse_record(encode(wrap_capture("artaLean", captured_run("artaLean", "validation failed, scope passed"))))
        assert isinstance(old, Record) and self.record.statement is not None
        statement = self.record.statement
        head = Const("f", ())
        reference = replace(old, statement=replace(statement, conclusion=App(head, (Instance(NatLit(1)),))))
        observed = replace(old, statement=replace(statement, conclusion=App(head, (Instance(NatLit(2)),))))
        run = replace(self.expected_run, invocation=old.invocation, outcome=old.outcome,
                      stages=old.stages, diagnostics=old.diagnostics)
        case = replace(self.case, runs=(run,), expected=FrozenReference("frozen.json.gz"))
        result = judge(case, {run_key(run): Observed(observed, old.native, {}, ())},
                       (), self.release, text=self.text, reference=reference)
        self.assertIs(result.decision, Decision.RED)

    def test_frozen_reference_renames_apply_from_reference_to_other_pin(self) -> None:
        peer = parse_record(encode(wrap_capture("engine", captured_run("engine", "parallelogram paired"))))
        assert isinstance(peer, Record) and self.record.statement is not None
        statement = self.record.statement
        source = replace(statement, conclusion=Const("BeforePort", ()))
        observed = replace(peer, pin="b" * 64, statement=replace(statement, conclusion=Const("AfterPort", ())))
        reference = replace(self.record, statement=source, proof=None)
        run = replace(self.expected_run, side=observed.side, invocation=observed.invocation, stages=observed.stages)
        case = replace(self.case, runs=(run,), proof_region=None, expected=FrozenReference("frozen.json.gz"))
        records = {run_key(run): Observed(observed, observed.native, {}, ())}
        self.assertIs(judge(case, records, (), self.release, text=self.text, reference=reference,
                            renamed_constants={"BeforePort": "AfterPort"}).decision, Decision.PASS)
        self.assertIs(judge(case, records, (), self.release, text=self.text, reference=reference,
                            renamed_constants={"AfterPort": "BeforePort"}).decision, Decision.RED)

    def test_authored_patterns_do_not_apply_port_renames(self) -> None:
        case = replace(self.case, expected=ExpectedReading(self.record.statement, self.record.proof))
        records = {self.key: Observed(self.record, self.record.native, {}, ())}
        result = judge(case, records, (), self.release, text=self.text,
                       renamed_constants={"Eq": "RenamedEq"})
        self.assertIs(result.decision, Decision.PASS)

    def test_same_side_frozen_reference_needs_the_same_invocation(self) -> None:
        case = replace(self.case, expected=FrozenReference("frozen.json.gz"))
        records = {self.key: Observed(self.record, self.record.native, {}, ())}
        reference = replace(self.record, invocation=Invocation(InvocationKind.DRAFT, Junk.FAIL, False))
        result = judge(case, records, (), self.release, text=self.text, reference=reference)
        self.assertIs(result.decision, Decision.INCONCLUSIVE)

    def test_prerelease_orders_before_the_stable_release(self) -> None:
        versions = ("0.4.0-rc.2", "0.4.0-rc.10", "0.4.0+build", "0.4.1")
        parsed = [RELEASE.parse(version, "$") for version in versions]
        self.assertEqual(parsed, sorted(parsed))
