# SPDX-FileCopyrightText: 2026 Eric Allen
# SPDX-License-Identifier: Apache-2.0
"""Exercise the executable adapter against the installed checkers, from checker/."""
from __future__ import annotations

from dataclasses import replace
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import indent
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SUITE = ROOT / "conformance"
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(SUITE))

from ArtaCore import processes
from ArtaCore.Input.check_corpus import git_environment
import lean_headers
import reading_adapter

from conformance.cases import (
    CASE, PIN, PIN_SCHEMA, Case, Executable, ExecutableRole, Pin, parse_case,
)
from conformance.codec import FormatError
from conformance.compare import covers
from conformance.record import (
    SCHEMA, App, ArtaLeanNative, Const, CoreRule, DerivedForm, ExtensionForm, GlobalTarget,
    Invocation, InvocationKind, Junk, Lam, LetIn, Local, LocalTarget, Outcome, Pi, ReadingMode, Record,
    ReferenceKind, Sentence, Side, Span, StageStatus, SuppliedJustification, TacticJustification, Target, Term,
    names_in_scope, parse_record, render_record, sentences, unwrap,
)

ADAPTER = ROOT / "scripts/reading_adapter.py"
BINARY = ROOT / ".lake/build/bin/arta-lean"
INDEXED = Invocation(InvocationKind.INDEXED, None, None)
BOOK = Invocation(InvocationKind.BOOK, Junk.FAIL, False)
DRAFT = Invocation(InvocationKind.DRAFT, Junk.REPORT, False)


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def example() -> Case:
    case = parse_case((SUITE / "cases/zero_smul-statement/case.json").read_bytes())
    assert isinstance(case, Case), case
    return case


def installation(case: Case) -> Pin:
    commit = processes.output(["git", "rev-parse", "HEAD"], cwd=ROOT).strip()
    return Pin(PIN_SCHEMA, Side.ARTA_LEAN, commit, case.edition, SCHEMA,
               (ROOT / "lean-toolchain").read_text().strip(), digest(ROOT / "lake-manifest.json"),
               digest(ROOT / "frozen-corpus-manifest.json"), digest(ROOT / "ArtaCore/Examples/release-theorems.tsv"),
               str(ROOT),
               (Executable(ExecutableRole.ARTA_LEAN, str(BINARY), digest(BINARY)),
                Executable(ExecutableRole.ADAPTER, str(ADAPTER), digest(ADAPTER))),
               ())


def run_adapter(work: Path, source: Path, theorem: str,
                invocation: Invocation) -> subprocess.CompletedProcess[bytes]:
    case = example()
    data = source.read_bytes()
    run = replace(case.runs[0], invocation=invocation, stages=())
    case = replace(case, theorem=theorem, runs=(run,), text=source.relative_to(ROOT).as_posix(),
                   text_sha256=sha256(data).hexdigest())
    pin = work / "pin.json"
    request = work / "case.json"
    output = work / "result.json"
    pin.write_text(json.dumps(PIN.render(installation(case))))
    request.write_text(json.dumps(CASE.render(case)))
    print("Observing", invocation.kind.value, theorem, flush=True)
    return processes.run([ADAPTER, "--case", request, "--pin", pin, "--work", work,
                          "--out", output, "--run", "0"], cwd=ROOT, stderr=subprocess.PIPE)


def invoke(work: Path, source: Path, theorem: str, invocation: Invocation) -> Record:
    result = run_adapter(work, source, theorem, invocation)
    if result.returncode:
        print(result.stderr.decode(), file=sys.stderr, flush=True)
        result.check_returncode()
    output = work / "result.json"
    pin = work / "pin.json"
    data = source.read_bytes()
    record = parse_record(output.read_bytes())
    assert isinstance(record, Record), record
    assert record.theorem == theorem and record.pin == digest(pin)
    assert record.invocation == invocation
    assert len(record.inputs) == 1 and (work / record.inputs[0].path).read_bytes() == data
    assert record.inputs[0].sha256 == sha256(data).hexdigest()
    return record


class ReadingAdapter(unittest.TestCase):
    def check_file(self, source: Path, theorem: str, invocation: Invocation = BOOK) -> Record:
        with TemporaryDirectory() as folder:
            return invoke(Path(folder), source, theorem, invocation)

    def check_refusal(self, source: Path, theorem: str, reason: str, *, book: bool = True) -> None:
        # The native check must still succeed, or fail only on the missing book declaration.
        with TemporaryDirectory() as folder, TemporaryDirectory() as evidence:
            work = Path(folder)
            native = processes.run(
                ["lake", "env", BINARY, "check", source, "--junk=fail", "--json"],
                cwd=ROOT, env=dict(git_environment(), ARTA_LEAN_CALLER=str(ROOT),
                                   ARTA_READING_DIR=evidence, ARTA_READING_THEOREM=theorem),
                capture_output=True)
            self.assertEqual(native.returncode, 0 if book else 1, native.stdout + native.stderr)
            self.assertEqual(json.loads(native.stdout)["stages"], {
                "frontend": "passed", "validation": "passed", "scope": "passed" if book else "failed"})
            result = run_adapter(work, source, theorem, BOOK)
            print(theorem, result.stderr.decode().strip(), flush=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn(reason, result.stderr.decode())
            self.assertFalse((work / "result.json").exists())
            self.assertFalse((Path(evidence) / "reading.json").exists())
            self.assertIn(reason, (Path(evidence) / "reading-error.txt").read_text())

    def test_unobserved_sentences(self) -> None:
        for kind, text in (
            ("inductionSentence", """  Let n ∈ Nat
  Then n = n
Proof
  We use induction on n
  Case 0
    Then 0 = 0, as desired
      := rfl
  Case m + 1
    Then m + 1 = m + 1, as desired
      := congrArg Nat.succ ihm"""),
            ("casesSentence", """  Let n ∈ Nat
  Suppose n = 0 ∨ n ≠ 0, and call this h
  Then n = 0 ∨ n ≠ 0
Proof
  We consider the cases of h
  Case n = 0
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inl this
  Case n ≠ 0
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inr this"""),
            ("remarkSentence", """  Let n ∈ Nat
  Then n = n
Proof
  Remark: We have n + 1 = n + 1
    := rfl
  Then n = n, as desired
    := rfl"""),
            ("existSentence", """  Let n ∈ Nat
  Then ∃ x : Nat, n = x
Proof
  We have ∃ y : Nat, y = n, and call this h
    := ⟨n, rfl⟩
  By h, there exists x : Nat such that x = n
    := h
  Then ∃ x : Nat, n = x, as desired
    := ⟨x, (‹x = n›).symm⟩"""),
            ("takeSentence", """  ∃ x > (0 : Nat), ∃ y > (0 : Nat), x = y
Proof
  Take 1, 1
    := Nat.one_pos
  Then 1 = 1, as desired
    := rfl"""),
            ("supposeSentence", """  Let n ∈ Nat
  Then n = n
Proof
  Suppose not
  Then False, as desired
    := this rfl"""),
            ("ifSentence", """  Let n ∈ Nat
  Then n = 0 → n = n
Proof
  If n = 0, then n = n, as desired
    := rfl"""),
            ("letSentence", """  ∀ n : Nat, n > 0 → n > 0
Proof
  Let n > 0
  Then n > 0, as desired
    := this"""),
        ):
            with self.subTest(kind=kind), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / "Unsupported.lean"
                source.write_text("import ArtaReader\nimport ArtaReader.Almanac.LeanLibrary.Nat\n"
                                  f"\nnamespace Probe\narta_book\n\nTheorem probe\n{text}\n\nend Probe\n")
                self.check_refusal(source, "Probe.probe", "unobserved author sentence Arta." + kind)

    def test_unobserved_subguards(self) -> None:
        for name, kind, text in (
            ("whichContradicts", "generalSentence", """  Let n ∈ Nat
  Suppose ¬ (n = n), and call this h
  Then False
Proof
  We have n = n, which contradicts h
    := rfl"""),
            ("since", "generalSentence", """  Let n ∈ Nat
  Suppose n = 0
  Then n + 1 = 0 + 1
Proof
  We have n + 1 = 0 + 1, since n = 0
    := congrArg Nat.succ ‹n = 0›"""),
            ("forEvery", "generalSentence", """  ∀ n : Nat, n = n
Proof
  We have n = n for every n : Nat
    := rfl"""),
            ("taking", "generalSentence", """  Let n ∈ Nat
  Then ∃ x : Nat, x = n
Proof
  We have ∃ x : Nat, x = n, taking x = n
    := rfl"""),
            ("similarlySubstitution", "similarlySentence", """  Let a, b ∈ Nat
  Then a = a ∧ b = b
Proof
  We claim that a = a
    Then a = a, as desired
      := rfl
  Similarly with b for a, b = b
  Thus a = a ∧ b = b, as desired
    := ⟨‹a = a›, this⟩"""),
            ("bySymmetry", "similarlySentence", """  Let a, b ∈ Nat
  Then a + b = a + b ∧ b + a = b + a
Proof
  We claim that a + b = a + b
    Then a + b = a + b, as desired
      := rfl
  By symmetry, b + a = b + a
  Thus a + b = a + b ∧ b + a = b + a, as desired
    := ⟨‹a + b = a + b›, this⟩"""),
            ("closesWith", "generalSentence", """  Let n ∈ Nat
  Then ∃ x : Nat, x = n
Proof
  Then n = n, as desired
    := rfl"""),
            ("chainClosesSymm", "generalSentence", """  Let a, b, c ∈ Nat
  Suppose a = b and b = c
  Then c = a
Proof
  Then a = b
           := ‹a = b›
         = c, as desired
           := ‹b = c›"""),
            ("namedReplay", "similarlySentence", """  Let a, b ∈ Nat
  Then a = a ∧ b = b
Proof
  We claim that a = a, and call this A
    Then a = a, as desired
      := rfl
  As in (A), b = b
  Thus a = a ∧ b = b, as desired
    := ⟨A, this⟩"""),
        ):
            with self.subTest(name=name), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / "Subguard.lean"
                source.write_text("import ArtaReader\nimport ArtaReader.Almanac.LeanLibrary.Nat\n"
                                  f"\nnamespace Probe\narta_book\n\nTheorem probe\n{text}\n\nend Probe\n")
                self.check_refusal(source, "Probe.probe", "unobserved author sentence Arta." + kind)

    def test_equation_above_reference_kind(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "EquationAbove.lean"
            source.write_text("""import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

namespace Probe
arta_book

Theorem flip
  Let a, b, c ∈ Nat
  Suppose a = b and b = c
  Then c = a
Proof
  We have b = a
    := (‹a = b›).symm
  By the equation above, c = a, as desired
    := Eq.trans (‹b = c›).symm this

end Probe
""")
            record = self.check_file(source, "Probe.flip")
        self.assertEqual(record.outcome, Outcome.ACCEPTED, record.native)
        assert record.proof
        first, second = record.proof
        self.assertEqual(second.references[0].kind, ReferenceKind.EQUATION_ABOVE)
        self.assertEqual(second.references[0].target, LocalTarget(first.introduces[0].id))

    def test_set_preamble(self) -> None:
        self.check_refusal(ROOT / "Corpus/Axler/Ch1C.lean", "Corpus.Axler.subspace_neg",
                           "unobserved heading predicate")

    def test_predicate_preamble(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "Predicate.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem positive
  Let n > (0 : Nat)
  Then n > 0
Proof
  Then n > 0, as desired
    := ‹n > 0›

end Probe
""")
            self.check_refusal(source, "Probe.positive", "unobserved heading predicate")

    def test_observer_error_despite_scope_failure(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "NoBook.lean"
            source.write_text("""import ArtaReader

Theorem both
  Let n, m ∈ Nat
  Then n = m ↔ m = n
Proof
  First suppose n = m
    Then m = n, as desired
      := this.symm
  Conversely, suppose m = n
    Then n = m, as desired
      := this.symm
""")
            self.check_refusal(source, "both", "unobserved author sentence Arta.firstSuppose", book=False)

    def test_frontend_failure_after_selected_theorem(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "Broken.lean"
            source.write_text((ROOT / "starters/First.lean").read_text() + "\n#check unknownName\n")
            record = self.check_file(source, "FirstBook.reflexive")
            self.assertEqual(record.stages[0].status, StageStatus.STOPPED)
            self.assertIsNone(record.statement)
            self.assertIsNone(record.proof)

    def test_book_and_draft(self) -> None:
        for file, mode, scope in (("starters/First.lean", BOOK, "book"),
                                  ("fixtures/Draft.lean", DRAFT, "scope unchecked")):
            record = self.check_file(ROOT / file, "FirstBook.reflexive", mode)
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert isinstance(record.native, ArtaLeanNative)
            self.assertEqual(record.native.record["scope"], scope)
            self.assertEqual(record.stages[-1].status, StageStatus.UNCHECKED if mode == DRAFT
                             else StageStatus.COMPLETED)
            assert record.statement and record.proof
            self.assertEqual(record.statement.binders[-1].name, "n")
            node, = record.proof
            self.assertEqual(node.rule, CoreRule.SHOW)
            stated, raw = node.readings
            self.assertEqual(stated.term, raw.expected)
            self.assertEqual(raw.mode, ReadingMode.RAW)
            self.assertEqual((ROOT / file).read_bytes()[raw.span.start:raw.span.end], b"rfl")

    def test_selection_and_byte_offsets(self) -> None:
        data = (ROOT / "fixtures/Forms.lean").read_bytes().replace(b"\n", b"\r\n")
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "Forms.lean"
            source.write_bytes(data)
            record = self.check_file(source, "Forms.zero_or_positive")
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.proof
        cases, = record.proof
        self.assertEqual(cases.form, ExtensionForm("Arta.casesSentence"))
        self.assertIsNone(cases.rule)
        self.assertEqual(len(cases.children), 2)
        for arm, expected in zip(cases.children, (b"Or.inl rfl", b"Or.inr (Nat.succ_pos m)"), strict=True):
            step, = arm.body
            raw, = [r for r in step.readings if r.mode is ReadingMode.RAW]
            self.assertEqual(data[raw.span.start:raw.span.end], expected)

    def test_independent_failures(self) -> None:
        inputs = SUITE / "fixtures/native/inputs"
        for file, stopped in (("draft", "scope"), ("unused-claim", "validation")):
            record = self.check_file(inputs / (file + ".lean.txt"), "FirstBook.reflexive")
            self.assertEqual(record.outcome, Outcome.DEFECTIVE)
            self.assertTrue(record.diagnostics)
            for stage in record.stages:
                self.assertEqual(stage.status, StageStatus.STOPPED if stage.name == stopped
                                 else StageStatus.COMPLETED)

    def test_cited_result_in_section(self) -> None:
        record = self.check_file(ROOT / "fixtures/Forms.lean", "Forms.use_identity")
        assert record.proof
        node, = record.proof
        assert node.obligation
        target = GlobalTarget("Forms.identity")
        self.assertEqual(node.references[0].target, target)
        self.assertIn(target, node.obligation.uses)
        self.assertIn(target, node.obligation.required)

    def test_book_operation_and_tactic(self) -> None:
        source = ROOT / "Corpus/Axler/Ch1B.lean"
        record = self.check_file(source, "Corpus.Axler.zero_smul")
        assert record.proof
        _, chain, operation, claim, _, final = record.proof
        self.assertEqual(len(list(sentences(record.proof))), 9)
        self.assertEqual(operation.references[0].target, LocalTarget(chain.introduces[0].id))
        hidden = LocalTarget(operation.introduces[0].id)
        self.assertEqual(claim.references[0].target, hidden)
        assert claim.obligation and final.obligation
        self.assertEqual(claim.obligation.required, (hidden,))
        self.assertIn(hidden, claim.obligation.uses)
        tactic = final.obligation.justification
        assert isinstance(tactic, TacticJustification)
        self.assertTrue(source.read_bytes()[tactic.span.start:tactic.span.end].startswith(b"by rw"))

    def test_wlog(self) -> None:
        record = self.check_file(ROOT / "fixtures/Wlog.lean", "Forms.zero_or_positive", DRAFT)
        assert record.proof
        reduction, conclusion = record.proof
        self.assertIsNone(reduction.rule)
        self.assertEqual([r.mode for r in reduction.readings], [ReadingMode.STATED, ReadingMode.RAW])
        self.assertEqual(conclusion.rule, CoreRule.SHOW)

    def test_nested_choice(self) -> None:
        name = "ordered_degrees_independent"
        record = self.check_file(ROOT / "manuscripts" / name / "proof.arta.lean",
                                 "Corpus.Axler." + name, INDEXED)
        assert record.proof
        nodes = [node for _, node in sentences(record.proof)]
        choices = [node for node in nodes if node.rule is CoreRule.CHOOSE]
        self.assertEqual(len(choices), 3)
        for choice in choices:
            prop, = [r for r in choice.readings if r.scope.witness]
            self.assertEqual(prop.scope.witness, choice.introduces[0].id)
        pointwise = choices[1]
        self.assertEqual(pointwise.expansion_index, 1)
        self.assertTrue(all(len(r.scope.binders) == 1 for r in pointwise.readings))
        assert pointwise.obligation
        self.assertIn(GlobalTarget("Arta.Rule.eachChoice"), pointwise.obligation.required)
        for node in nodes:
            if node.obligation:
                self.assertNotIn(GlobalTarget("Arta.Rule.eachChoice"), node.obligation.uses)
                self.assertNotIn(GlobalTarget("of_not_not"), node.obligation.uses)

    def test_split_on_a_proposition_reads_both_formulas(self) -> None:
        name = "ordered_degrees_independent"
        for source, invocation in ((ROOT / "Corpus/Axler/Ch4.lean", BOOK),
                                   (ROOT / "manuscripts" / name / "proof.arta.lean", INDEXED)):
            with self.subTest(source=source.name):
                record = self.check_file(source, "Corpus.Axler." + name, invocation)
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.proof
                text = source.read_bytes()
                excluded, disjunction = [
                    node for _, node in sentences(record.proof) if node.rule is CoreRule.CASES]
                # Each formula the sentence lists and each heading, as the text writes them.
                self.assertEqual(
                    [text[r.span.start:r.span.end].decode() for r in excluded.readings],
                    ["i.val < k.val", "¬ i.val < k.val"] * 2)
                self.assertEqual(excluded.readings[1].term, excluded.readings[3].term)
                # The text gives this split no reason: the reader supplies the excluded middle, and
                # its obligation has no span but the sentence's. A list with a reason has both.
                self.assertEqual(excluded.form, DerivedForm("6.12", 1))
                self.assertEqual(disjunction.form, DerivedForm("6.12", 2))
                assert excluded.obligation and disjunction.obligation
                supplied = excluded.obligation.justification
                assert isinstance(supplied, SuppliedJustification) and isinstance(supplied.term, App)
                assert isinstance(supplied.term.head, Const)
                self.assertEqual(supplied.term.head.name, "Classical.em")
                self.assertEqual(excluded.obligation.span, excluded.span)
                self.assertNotIsInstance(disjunction.obligation.justification, SuppliedJustification)
                self.assertNotEqual(disjunction.obligation.span, disjunction.span)

    def test_split_records_each_formula_as_the_text_writes_it(self) -> None:
        # `a ≠ 0` and `¬ a = 0` are one formula to a reader of the page and two terms. A text may
        # list a negation one way and head its case the other, and the checked proof keeps only one
        # of the two, or neither; a record has each as it stands in the text.
        def split_of(source: Path, theorem: str, invocation: Invocation) -> list[tuple[str, str]]:
            record = self.check_file(source, theorem, invocation)
            self.assertEqual(record.outcome, Outcome.ACCEPTED, record.diagnostics)
            assert record.proof
            text = source.read_bytes()
            split, = [node for _, node in sentences(record.proof)
                      if node.rule is CoreRule.CASES and node.form == DerivedForm("6.12", 1)
                      and text[node.readings[0].span.start:node.readings[0].span.end].endswith(b"= 0")]
            found = []
            for reading in split.readings:
                assert isinstance(reading.term, App) and isinstance(reading.term.head, Const)
                found.append((text[reading.span.start:reading.span.end].decode(), reading.term.head.name))
            return found

        manuscript = (ROOT / "manuscripts/ordered_degrees_independent/proof.arta.lean").read_text()
        start = manuscript.index("    We consider the cases c k = 0 and A k k = 0\n")
        stop = manuscript.index("  Let i ∈ Fin (n + 1)\n  Suppose for a contradiction")
        known = manuscript[start:stop].replace("      := this\n", "      := ‹c k = 0 ∨ A k k = 0›\n", 1)
        for listed, heading, book in (("≠", "≠", True), ("¬", "¬", True), ("¬", "≠", True), ("≠", "¬", True),
                                      ("¬", "≠", False), ("≠", "¬", False)):
            with (self.subTest(listed=listed, heading=heading, book=book),
                  TemporaryDirectory(dir=ROOT / ".cache") as folder):
                subject = "n" if book else "c k"
                spelled = {"≠": (f"{subject} ≠ 0", "Ne"), "¬": (f"¬ {subject} = 0", "Not")}
                opening = f"We consider the cases {subject} = 0 and {spelled[listed][0]}"
                if book:
                    source, theorem, invocation = Path(folder) / "Spelled.lean", "Probe.zero_or_not", BOOK
                    source.write_text(f"""import ArtaReader

namespace Probe
arta_book

Theorem zero_or_not
  Let n ∈ Nat
  Then n = 0 ∨ n ≠ 0
Proof
  {opening}
  Case n = 0
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inl this
  Case {spelled[heading][0]}
    Then n = 0 ∨ n ≠ 0, as desired
      := Or.inr this

end Probe
""")
                else:
                    # The same split before the manuscript's last one, which its second case keeps.
                    source, theorem, invocation = (
                        Path(folder) / "proof.arta.lean", "Corpus.Axler.ordered_degrees_independent", INDEXED)
                    source.write_text(
                        f"{manuscript[:start]}    {opening}\n    Case c k = 0\n      This is a contradiction\n"
                        f"    Case {spelled[heading][0]}\n{indent(known, '  ')}{manuscript[stop:]}")
                equation = (f"{subject} = 0", "Eq")
                self.assertEqual(split_of(source, theorem, invocation),
                                 [equation, spelled[listed], equation, spelled[heading]])

    def test_indexed(self) -> None:
        case = example()
        with TemporaryDirectory() as folder:
            record = invoke(Path(folder), ROOT / case.text, case.theorem, INDEXED)
            native = json.loads((Path(folder) / "native-uses.json").read_bytes())
        self.assertTrue(any({"global": "Eq.symm"} in entry["uses"] for entry in native))
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.proof
        nodes = [node for _, node in sentences(record.proof)]
        self.assertEqual(sum(r.mode is ReadingMode.RAW for n in nodes for r in n.readings), 8)
        _, chain, operation, claim, symmetry, final = record.proof
        self.assertEqual([operation.expansion_index, claim.expansion_index], [0, 1])
        self.assertEqual(operation.references[0].kind, ReferenceKind.EQUATION_ABOVE)
        self.assertEqual(operation.references[0].target, LocalTarget(chain.introduces[0].id))
        self.assertEqual(claim.references[0].target, LocalTarget(operation.introduces[0].id))
        assert chain.obligation and symmetry.obligation and final.obligation
        self.assertEqual(set(chain.obligation.uses), {
            GlobalTarget("Arta.Almanac.Field.ScalarField.additive_identity"),
            GlobalTarget("Corpus.Axler.VectorSpace.distributivity_over_scalars")})
        self.assertEqual(symmetry.obligation.uses, ())
        self.assertEqual(final.obligation.required, (LocalTarget(claim.introduces[0].id),))

    def test_unnamed_suppose_statement_binder_is_hidden(self) -> None:
        record = self.check_file(ROOT / "manuscripts/pythagoras/proof.arta.lean",
                                 "Corpus.Axler.pythagoras", INDEXED)
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.statement
        self.assertIsNone(record.statement.binders[5].name)
        self.assertFalse(any(b.name and "✝" in b.name for b in record.statement.binders))

    def test_raw_term_references_follow_source_order(self) -> None:
        record = self.check_file(ROOT / "manuscripts/linear_map_zero/proof.arta.lean",
                                 "Corpus.Axler.linear_map_zero", INDEXED)
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.proof
        step = record.proof[3]
        self.assertEqual([ref.kind for ref in step.references],
                         [ReferenceKind.LABEL, ReferenceKind.THIS])
        self.assertLess(step.references[0].span.start, step.references[1].span.start)

    def test_numbered_citations_preserve_positions(self) -> None:
        for rel, theorem, expected in (
            ("Corpus/Axler/Ch2A.lean", "Corpus.Axler.scalar_neg_smul",
             [(b"1.32", GlobalTarget("Corpus.Axler.neg_one_smul"))]),
            ("Corpus/Axler/Ch6B.lean", "Corpus.Axler.orthonormal_length_dim",
             [(b"6.25", GlobalTarget("Corpus.Axler.orthonormal_linIndep")),
              (b"2.38", GlobalTarget("Corpus.Axler.isBasis_of_linIndep"))]),
        ):
            with self.subTest(theorem=theorem):
                source = ROOT / rel
                data = source.read_bytes()
                record = self.check_file(source, theorem)
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.proof
                actual = [
                    (data[ref.span.start:ref.span.end], ref.target)
                    for _, node in sentences(record.proof)
                    for ref in node.references
                    if ref.kind is ReferenceKind.NUMBER
                ]
                self.assertEqual(actual, expected)

    def test_multipart_headings_and_split_parts(self) -> None:
        source = ROOT / "Corpus/Axler/Ch6A.lean"
        for theorem, expected_parts in (
            ("Corpus.Axler.norm_basic", [("(a)", 5), ("(b)", 6)]),
            ("Corpus.Axler.orthogonality_zero", [("(a)", 2), ("(b)", 2)]),
        ):
            with self.subTest(theorem=theorem):
                record = self.check_file(source, theorem)
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.statement and record.proof
                split, = record.proof
                self.assertEqual(split.rule, CoreRule.SPLIT)
                self.assertEqual([(part.name, len(part.body)) for part in split.children],
                                 expected_parts)

    def test_pointwise_choice_in_book(self) -> None:
        record = self.check_file(ROOT / "Corpus/Axler/Ch4.lean",
                                 "Corpus.Axler.ordered_degrees_independent")
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.statement and record.proof
        nodes = [node for _, node in sentences(record.proof)]
        choices = [node for node in nodes if node.rule is CoreRule.CHOOSE]
        self.assertEqual(len(choices), 3)
        pointwise = choices[1]
        self.assertEqual(pointwise.form, DerivedForm("6.11", 5))
        self.assertEqual(pointwise.expansion_index, 1)
        self.assertTrue(all(len(r.scope.binders) == 1 for r in pointwise.readings))
        assert pointwise.obligation
        self.assertIn(GlobalTarget("Arta.Rule.eachChoice"), pointwise.obligation.required)
        cases = [node for node in nodes if node.rule is CoreRule.CASES]
        self.assertEqual([node.form for node in cases],
                         [DerivedForm("6.12", 1), DerivedForm("6.12", 2)])
        suffices = [node for node in nodes if node.rule is CoreRule.SUFFICES]
        self.assertEqual([node.form for node in suffices],
                         [DerivedForm("6.10", 5), DerivedForm("6.10", 5)])
        for node in nodes:
            if node.obligation:
                self.assertNotIn(GlobalTarget("Arta.Rule.eachChoice"), node.obligation.uses)
                self.assertNotIn(GlobalTarget("of_not_not"), node.obligation.uses)

    def test_arm_shadowing_lookup_reaches_inner_binder(self) -> None:
        def locals_in(term: Term) -> set[str]:
            found: set[str] = set()
            stack: list[Term] = [term]
            while stack:
                current = stack.pop()
                match current:
                    case Local(binder):
                        found.add(binder)
                    case App(head, args):
                        stack.append(head)
                        stack.extend(unwrap(arg) for arg in args)
                    case Pi(domain, body) | Lam(domain, body):
                        stack.extend((domain, body))
                    case LetIn(type_, value, body):
                        stack.extend((type_, value, body))
                    case _:
                        pass
            return found

        with self.subTest(case="zero_or_positive_shadow"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "FormsShadow.lean"
            original = (ROOT / "fixtures/Forms.lean").read_text()
            renamed = original.replace(
                "  Case m + 1\n    Then m + 1 = 0 ∨ 0 < m + 1, as desired\n      := Or.inr (Nat.succ_pos m)",
                "  Case n + 1\n    Then n + 1 = 0 ∨ 0 < n + 1, as desired\n      := Or.inr (Nat.succ_pos n)",
            )
            self.assertNotEqual(original, renamed)
            source.write_text(renamed)
            record = self.check_file(source, "Forms.zero_or_positive")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.statement and record.proof
            outer_n = record.statement.binders[-1]
            self.assertEqual(outer_n.name, "n")
            self.assertTrue(outer_n.reachable_by_name)
            cases, = record.proof
            self.assertEqual(locals_in(cases.readings[0].term), {outer_n.id})
            self.assertEqual(cases.children[0].introduces, ())
            inner_n, = cases.children[1].introduces
            self.assertEqual(inner_n.name, "n")
            self.assertTrue(inner_n.reachable_by_name)
            self.assertNotEqual(inner_n.id, outer_n.id)
            arm_step, = cases.children[1].body
            self.assertEqual(locals_in(arm_step.goal_in), {inner_n.id})
            for reading in arm_step.readings:
                self.assertEqual(locals_in(reading.term), {inner_n.id})
                self.assertNotIn(outer_n.id, locals_in(reading.term))
            scopes = names_in_scope(record)
            self.assertEqual(scopes["$.proof[0]"]["n"], outer_n.id)
            self.assertEqual(scopes["$.proof[0].children[0].body[0]"]["n"], outer_n.id)
            self.assertEqual(scopes["$.proof[0].children[1].body[0]"]["n"], inner_n.id)

        with self.subTest(case="disjunction_names"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "DisjunctionNames.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem disjunction_names
  Let p, q : Prop
  Suppose p, and call this a
  Then (p ∧ q) ∨ (p ∧ ¬ q)
Proof
  We consider the cases q and ¬ q
  Case q, and call this h
    By a and h, (p ∧ q) ∨ (p ∧ ¬ q), as desired
      := Or.inl ⟨‹p›, h⟩
  Case ¬ q, and call this h
    By a and h, (p ∧ q) ∨ (p ∧ ¬ q), as desired
      := Or.inr ⟨a, h⟩

end Probe
""")
            record = self.check_file(source, "Probe.disjunction_names")
            self.assertEqual(record.outcome, Outcome.ACCEPTED, record.native)
            assert record.statement and record.proof
            outer_a = record.statement.binders[2]
            self.assertEqual(outer_a.name, "a")
            self.assertTrue(outer_a.reachable_by_name)
            cases, = record.proof
            first_h, = cases.children[0].introduces
            second_h, = cases.children[1].introduces
            for arm_h in (first_h, second_h):
                self.assertEqual(arm_h.name, "h")
                self.assertTrue(arm_h.reachable_by_name)
            self.assertEqual(len({outer_a.id, first_h.id, second_h.id}), 3)
            arm0_step, = cases.children[0].body
            arm1_step, = cases.children[1].body
            # The two cases share a letter, since neither is inside the other. In each, h reaches the case's own
            # fact, and a, or ‹p›, the statement's.
            def reached(step: Sentence, kind: ReferenceKind) -> list[Target]:
                return [reference.target for reference in step.references if reference.kind is kind]
            self.assertEqual(reached(arm0_step, ReferenceKind.LABEL),
                             [LocalTarget(outer_a.id), LocalTarget(first_h.id), LocalTarget(first_h.id)])
            self.assertEqual(reached(arm0_step, ReferenceKind.FORMULA), [LocalTarget(outer_a.id)])
            self.assertEqual(reached(arm1_step, ReferenceKind.LABEL),
                             [LocalTarget(outer_a.id), LocalTarget(second_h.id),
                              LocalTarget(outer_a.id), LocalTarget(second_h.id)])
            self.assertEqual(reached(arm1_step, ReferenceKind.FORMULA), [])
            # The first case's h, pointed at the second's, is refused by parse_record: it is not in scope there.
            mutated = json.loads(render_record(record))
            references = mutated["proof"][0]["children"][0]["body"][0]["references"]
            own = next(reference for reference in references if reference["target"] == {"local": first_h.id})
            own["target"] = {"local": second_h.id}
            error = parse_record(json.dumps(mutated).encode())
            self.assertIsInstance(error, FormatError)
            assert isinstance(error, FormatError)
            self.assertIn("before it is introduced", error.message)
            scopes = names_in_scope(record)
            self.assertEqual(scopes["$.proof[0]"]["a"], outer_a.id)
            self.assertNotIn("h", scopes["$.proof[0]"])
            for arm, arm_h in enumerate((first_h, second_h)):
                here = scopes[f"$.proof[0].children[{arm}].body[0]"]
                self.assertEqual((here["a"], here["h"]), (outer_a.id, arm_h.id))

        with self.subTest(case="disjunction_shadow"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            # A case may not take the letter of a fact in scope, so no accepted proof hides one.
            source = Path(folder) / "DisjunctionShadow.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem disjunction_shadow
  Let p, q : Prop
  Suppose p, and call this h
  Then (p ∧ q) ∨ (p ∧ ¬ q)
Proof
  We consider the cases q and ¬ q
  Case q, and call this h
    By h, (p ∧ q) ∨ (p ∧ ¬ q), as desired
      := Or.inl ⟨‹p›, h⟩
  Case ¬ q
    By h, (p ∧ q) ∨ (p ∧ ¬ q), as desired
      := Or.inr ⟨h, this⟩

end Probe
""")
            record = self.check_file(source, "Probe.disjunction_shadow")
            self.assertEqual(record.outcome, Outcome.DEFECTIVE)
            assert isinstance(record.native, ArtaLeanNative)
            self.assertIn("h already has a meaning here", json.dumps(record.native.record["reasons"]))

    def test_multipart_citing_previous_part_exports_source_label(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "PartsCite.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem parts_cite
  Let n ∈ Nat
  Then the following hold:
    (a) n = n;
    (b) n + 1 = n + 1
Proof of (a)
  Then n = n, as desired
    := rfl
Proof of (b)
  By (a), n + 1 = n + 1, as desired
    := congrArg Nat.succ this

end Probe
""")
            record = self.check_file(source, "Probe.parts_cite")
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.proof
        split, = record.proof
        self.assertEqual(split.rule, CoreRule.SPLIT)
        self.assertEqual(split.form, DerivedForm("6.13", 1))
        self.assertEqual([child.name for child in split.children], ["(a)", "(b)"])
        self.assertEqual(split.children[0].introduces, ())
        part_a, = split.children[1].introduces
        self.assertEqual(part_a.name, "(a)")
        self.assertTrue(part_a.reachable_by_name)
        step_b, = split.children[1].body
        self.assertEqual(
            [(ref.kind, ref.target) for ref in step_b.references],
            [(ReferenceKind.LABEL, LocalTarget(part_a.id)),
             (ReferenceKind.THIS, LocalTarget(part_a.id))],
        )
        scopes = names_in_scope(record)
        self.assertEqual(scopes["$.proof[0].children[1].body[0]"]["(a)"], part_a.id)

    def test_wrapped_formula_citations_preserve_kind_and_span(self) -> None:
        for case_name, cited, expected_kind in (
            ("paren_formula", "(‹p›)", ReferenceKind.FORMULA),
            ("nested_paren_formula", "((‹p›))", ReferenceKind.FORMULA),
            ("ascribed_formula", "(‹p› : p)", ReferenceKind.FORMULA),
            ("explicit_formula", "@‹p›", ReferenceKind.FORMULA),
        ):
            with self.subTest(case=case_name), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / "ParenCite.lean"
                text = f"""import ArtaReader

namespace Probe
arta_book

Theorem paren_cite
  Let p : Prop
  Suppose p
  Then p
Proof
  By {cited}, p, as desired
    := this

end Probe
"""
                source.write_text(text)
                data = source.read_bytes()
                record = self.check_file(source, "Probe.paren_cite")
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.statement and record.proof
                anon_p = record.statement.binders[1]
                self.assertIsNone(anon_p.name)
                step, = record.proof
                ref0 = step.references[0]
                self.assertEqual(ref0.kind, expected_kind)
                self.assertEqual(ref0.target, LocalTarget(anon_p.id))
                self.assertEqual(data[ref0.span.start:ref0.span.end], cited.encode())

    def test_annotation_wrapped_citations_carry_resolved_kind(self) -> None:
        for case_name, cited in (
            ("no_index_formula", "(no_index ‹p›)"),
            ("no_index_ascribed_formula", "(no_index ‹p› : p)"),
            ("no_index_nested_formula", "(no_index (‹p›))"),
        ):
            with self.subTest(case=case_name), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / "NoIndexCite.lean"
                text = f"""import ArtaReader

namespace Probe
arta_book

Theorem no_index_cite
  Let p : Prop
  Suppose p
  Then p
Proof
  By {cited}, p, as desired
    := this

end Probe
"""
                source.write_text(text)
                data = source.read_bytes()
                record = self.check_file(source, "Probe.no_index_cite")
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.statement and record.proof
                anon_p = record.statement.binders[1]
                self.assertIsNone(anon_p.name)
                step, = record.proof
                ref0 = step.references[0]
                self.assertEqual(ref0.kind, ReferenceKind.FORMULA)
                self.assertEqual(ref0.target, LocalTarget(anon_p.id))
                self.assertEqual(data[ref0.span.start:ref0.span.end], cited.encode())
                if case_name == "no_index_formula":
                    bad_step = replace(
                        step,
                        references=(replace(ref0, kind=ReferenceKind.LABEL), *step.references[1:]),
                    )
                    bad = parse_record(render_record(replace(record, proof=(bad_step,))))
                    self.assertIsInstance(bad, FormatError)
                    assert isinstance(bad, FormatError)
                    self.assertEqual(bad.path, "$.proof[0].references[0].target")

        with self.subTest(case="no_index_imp_app"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "NoIndexImp.lean"
            cited = "(no_index ‹p → q›) ‹p›"
            source.write_text(f"""import ArtaReader

namespace Probe
arta_book

Theorem no_index_imp
  Let p, q : Prop
  Suppose p → q
  Suppose p
  Then q
Proof
  By {cited}, q, as desired
    := ‹p → q› ‹p›

end Probe
""")
            data = source.read_bytes()
            record = self.check_file(source, "Probe.no_index_imp")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.statement and record.proof
            anon_imp = record.statement.binders[2]
            self.assertIsNone(anon_imp.name)
            step, = record.proof
            ref0 = step.references[0]
            self.assertEqual(ref0.kind, ReferenceKind.FORMULA)
            self.assertEqual(ref0.target, LocalTarget(anon_imp.id))
            self.assertEqual(data[ref0.span.start:ref0.span.end], cited.encode())

        with self.subTest(case="named_head_formula_arg"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "NamedHead.lean"
            cited = "h ‹p›"
            source.write_text(f"""import ArtaReader

namespace Probe
arta_book

Theorem named_head
  Let p, q : Prop
  Suppose p → q, and call this h
  Suppose p
  Then q
Proof
  By {cited}, q, as desired
    := h ‹p›

end Probe
""")
            data = source.read_bytes()
            record = self.check_file(source, "Probe.named_head")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.statement and record.proof
            named_h = record.statement.binders[2]
            self.assertEqual(named_h.name, "h")
            step, = record.proof
            ref0 = step.references[0]
            self.assertEqual(ref0.kind, ReferenceKind.LABEL)
            self.assertEqual(ref0.target, LocalTarget(named_h.id))
            self.assertEqual(data[ref0.span.start:ref0.span.end], cited.encode())

        with self.subTest(case="no_index_named_label"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "NoIndexLabel.lean"
            cited = "(no_index h : p)"
            source.write_text(f"""import ArtaReader

namespace Probe
arta_book

Theorem no_index_label
  Let p : Prop
  Suppose p, and call this h
  Then p
Proof
  By {cited}, p, as desired
    := h

end Probe
""")
            data = source.read_bytes()
            record = self.check_file(source, "Probe.no_index_label")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.statement and record.proof
            named_h = record.statement.binders[1]
            self.assertEqual(named_h.name, "h")
            step, = record.proof
            ref0 = step.references[0]
            self.assertEqual(ref0.kind, ReferenceKind.LABEL)
            self.assertEqual(ref0.target, LocalTarget(named_h.id))
            self.assertEqual(data[ref0.span.start:ref0.span.end], cited.encode())

        with self.subTest(case="named_binder_cited_as_label_and_no_index_formula"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "SameBinderKinds.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem same_binder_kinds
  Let p : Prop
  Suppose p, and call this h
  Then p
Proof
  By h and (no_index ‹p›), p, as desired
    := h

end Probe
""")
            data = source.read_bytes()
            record = self.check_file(source, "Probe.same_binder_kinds")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.statement and record.proof
            named_h = record.statement.binders[1]
            self.assertEqual(named_h.name, "h")
            step, = record.proof
            self.assertEqual(
                [(ref.kind, ref.target, data[ref.span.start:ref.span.end]) for ref in step.references[:2]],
                [
                    (ReferenceKind.LABEL, LocalTarget(named_h.id), b"h"),
                    (ReferenceKind.FORMULA, LocalTarget(named_h.id), "(no_index ‹p›)".encode()),
                ],
            )

    def test_multipart_three_parts_and_reordered_parts(self) -> None:
        with self.subTest(case="three_parts_reflexive"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "ThreeParts.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem three_parts
  Let n ∈ Nat
  Then the following hold:
    (a) n = n;
    (b) n + 1 = n + 1;
    (c) n + 2 = n + 2
Proof of (a)
  Then n = n, as desired
    := rfl
Proof of (b)
  Then n + 1 = n + 1, as desired
    := rfl
Proof of (c)
  Then n + 2 = n + 2, as desired
    := rfl

end Probe
""")
            record = self.check_file(source, "Probe.three_parts")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.proof
            outer, = record.proof
            self.assertEqual(outer.rule, CoreRule.SPLIT)
            self.assertEqual(outer.form, DerivedForm("6.13", 2))
            self.assertEqual(len(outer.children), 2)
            self.assertEqual(outer.children[0].name, "(a)")
            self.assertEqual(outer.children[0].introduces, ())
            self.assertIsNone(outer.children[1].name)
            part_a, = outer.children[1].introduces
            self.assertEqual(part_a.name, "(a)")
            inner, = outer.children[1].body
            self.assertEqual(inner.rule, CoreRule.SPLIT)
            self.assertEqual(inner.form, DerivedForm("6.13", 1))
            self.assertEqual([child.name for child in inner.children], ["(b)", "(c)"])
            self.assertEqual(inner.children[0].introduces, ())
            part_b, = inner.children[1].introduces
            self.assertEqual(part_b.name, "(b)")
            self.assertNotEqual(part_a.id, part_b.id)
            scopes = names_in_scope(record)
            part_c_scope = scopes["$.proof[0].children[1].body[0].children[1].body[0]"]
            self.assertEqual(part_c_scope["(a)"], part_a.id)
            self.assertEqual(part_c_scope["(b)"], part_b.id)

        with self.subTest(case="three_parts_citing_earlier"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "ThreePartsCite.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem three_parts_cite
  Let n ∈ Nat
  Then the following hold:
    (a) n = n;
    (b) n + 1 = n + 1;
    (c) n = n ∧ n + 1 = n + 1
Proof of (a)
  Then n = n, as desired
    := rfl
Proof of (b)
  Then n + 1 = n + 1, as desired
    := rfl
Proof of (c)
  By (a) and (b), n = n ∧ n + 1 = n + 1, as desired
    := ⟨‹n = n›, this⟩

end Probe
""")
            record = self.check_file(source, "Probe.three_parts_cite")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.proof
            outer, = record.proof
            part_a, = outer.children[1].introduces
            inner, = outer.children[1].body
            part_b, = inner.children[1].introduces
            step_c, = inner.children[1].body
            label_targets = [ref.target for ref in step_c.references if ref.kind is ReferenceKind.LABEL]
            self.assertEqual(label_targets, [LocalTarget(part_a.id), LocalTarget(part_b.id)])

        with self.subTest(case="reordered_two_parts"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "ReorderedParts.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem reordered_parts
  Let n ∈ Nat
  Then the following hold:
    (a) n = n;
    (b) n + 1 = n + 1
Proof of (b)
  Then n + 1 = n + 1, as desired
    := rfl
Proof of (a)
  Then n = n, as desired
    := rfl

end Probe
""")
            record = self.check_file(source, "Probe.reordered_parts")
            self.assertEqual(record.outcome, Outcome.ACCEPTED)
            assert record.proof
            suff, split = record.proof
            self.assertEqual(suff.rule, CoreRule.SUFFICES)
            self.assertEqual(suff.form, DerivedForm("6.13", 1))
            self.assertEqual(suff.expansion_index, 0)
            assert suff.obligation
            self.assertIsInstance(suff.obligation.justification, SuppliedJustification)
            self.assertEqual(split.rule, CoreRule.SPLIT)
            self.assertEqual(split.form, DerivedForm("6.13", 1))
            self.assertEqual(split.expansion_index, 1)
            self.assertEqual([child.name for child in split.children], ["(b)", "(a)"])
            part_b, = split.children[1].introduces
            self.assertEqual(part_b.name, "(b)")

        with self.subTest(case="grouped_parts_declined"), TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "GroupedParts.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem grouped_parts
  Let n ∈ Nat
  Then the following hold:
    (a) n = n;
    (b) n + 1 = n + 1;
    (c) n + 2 = n + 2
Proof of (a) and (b)
  Then n = n ∧ n + 1 = n + 1, as desired
    := ⟨rfl, rfl⟩
Proof of (c)
  Then n + 2 = n + 2, as desired
    := rfl

end Probe
""")
            self.check_refusal(source, "Probe.grouped_parts", "unobserved author sentence")

    def test_disjunction_equal_disjuncts_emits_inl_and_inr(self) -> None:
        with TemporaryDirectory(dir=ROOT / ".cache") as folder:
            source = Path(folder) / "EqualDisjuncts.lean"
            source.write_text("""import ArtaReader

namespace Probe
arta_book

Theorem equal_disjuncts
  Let p : Prop
  Suppose p ∨ p
  Then p
Proof
  We consider the cases p and p
    := this
  Case p
    Then p, as desired
      := this
  Case p
    Then p, as desired
      := this

end Probe
""")
            record = self.check_file(source, "Probe.equal_disjuncts")
        self.assertEqual(record.outcome, Outcome.ACCEPTED)
        assert record.proof
        cases, = record.proof
        self.assertEqual(cases.rule, CoreRule.CASES)
        self.assertEqual(cases.form, DerivedForm("6.12", 2))
        self.assertEqual([arm.name for arm in cases.children], ["inl", "inr"])

    def test_source_proof_region_catches_dropped_endpoints(self) -> None:
        proof_region_fn = getattr(reading_adapter, "source_proof_region", None)
        self.assertIsNotNone(proof_region_fn, "reading_adapter must provide source_proof_region")
        assert callable(proof_region_fn)
        base_case = example()
        for rel, theorem, inv in (
            ("manuscripts/zero_smul/proof.arta.lean", "Corpus.Axler.zero_smul", INDEXED),
            ("starters/First.lean", "FirstBook.reflexive", BOOK),
            ("Corpus/Axler/Ch6A.lean", "Corpus.Axler.orthogonality_zero", BOOK),
        ):
            with self.subTest(theorem=theorem, mode=inv.kind.value):
                source = ROOT / rel
                data = source.read_bytes()
                record = self.check_file(source, theorem, inv)
                assert record.proof
                region = proof_region_fn(data, theorem)
                self.assertIsInstance(region, Span)
                assert isinstance(region, Span)
                control = replace(base_case, proof_region=region)
                self.assertEqual(covers(record, control, data), ())
                if len(record.proof) > 1:
                    self.assertNotEqual(covers(replace(record, proof=record.proof[1:]), control, data), ())
                    self.assertNotEqual(covers(replace(record, proof=record.proof[:-1]), control, data), ())
                else:
                    sole = record.proof[0]
                    if len(sole.children) > 1:
                        drop_first = replace(sole, children=sole.children[1:])
                        drop_last = replace(sole, children=sole.children[:-1])
                        self.assertNotEqual(covers(replace(record, proof=(drop_first,)), control, data), ())
                        self.assertNotEqual(covers(replace(record, proof=(drop_last,)), control, data), ())
                    else:
                        self.assertNotEqual(covers(replace(record, proof=()), control, data), ())

    def test_source_proof_region_survives_column_zero_comments(self) -> None:
        base_case = example()
        cases = (
            (
                "column_zero_line_comment",
                "Probe.comment_line",
                """import ArtaReader

namespace Probe
arta_book

Theorem comment_line
  Let n ∈ Nat
  Then n + 1 = n + 1
Proof
  We have n = n
    := rfl
-- next step
  By this, n + 1 = n + 1, as desired
    := congrArg Nat.succ this

end Probe
""",
            ),
            (
                "column_zero_block_comment",
                "Probe.comment_block",
                """import ArtaReader

namespace Probe
arta_book

Theorem comment_block
  Let n ∈ Nat
  Then n + 1 = n + 1
Proof
  We have n = n
    := rfl
/-
next step — α ∈ ℕ
/- nested comment -/
-/
  By this, n + 1 = n + 1, as desired
    := congrArg Nat.succ this
-- trailing comment before end

end Probe
""",
            ),
        )
        for case_name, theorem, text in cases:
            with self.subTest(case=case_name), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / f"{case_name}.lean"
                source.write_text(text)
                data = source.read_bytes()
                record = self.check_file(source, theorem)
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.proof and len(record.proof) == 2
                region = reading_adapter.source_proof_region(data, theorem)
                control = replace(base_case, proof_region=region)
                self.assertEqual(covers(record, control, data), ())
                self.assertNotEqual(covers(replace(record, proof=record.proof[:-1]), control, data), ())
                self.assertNotEqual(covers(replace(record, proof=record.proof[1:]), control, data), ())

    def test_code_text_preserves_escaped_identifiers(self) -> None:
        cases = (
            (
                "line_comment_delimiter",
                "«hello--name» -- real",
                "«hello--name»        ",
            ),
            (
                "block_comment_delimiter",
                "«hello/-name» /- real -/",
                "«hello/-name»           ",
            ),
            (
                "quote_and_char_inside_escaped",
                '«hello"a\'b\'» -- real',
                '«hello"a\'b\'»        ',
            ),
            (
                "multiline_escaped",
                "«hello--\n/-name» -- real",
                "«hello--\n/-name»        ",
            ),
            (
                "open_guillemet_inside_line_comment",
                "-- «not_escaped\nx -- real",
                " " * 15 + "\nx" + " " * 8,
            ),
            (
                "open_guillemet_inside_block_comment",
                "/- «not_escaped -/ x -- real",
                " " * 19 + "x" + " " * 8,
            ),
            (
                "open_guillemet_inside_string_and_char",
                '"«" \'«\' x -- real',
                '"«" \'«\' x' + " " * 8,
            ),
        )
        for case_name, source_text, expected_unmasked in cases:
            with self.subTest(case=case_name, mask_strings=False):
                actual = lean_headers.code_text(source_text, mask_strings=False)
                self.assertEqual(len(actual), len(source_text))
                self.assertEqual(actual, expected_unmasked)
            with self.subTest(case=case_name, mask_strings=True):
                actual_masked = lean_headers.code_text(source_text, mask_strings=True)
                self.assertEqual(len(actual_masked), len(source_text))
                if case_name == "open_guillemet_inside_string_and_char":
                    self.assertEqual(actual_masked, "        x        ")
                else:
                    self.assertEqual(actual_masked, expected_unmasked)

    def test_source_proof_region_preserves_escaped_identifiers(self) -> None:
        base_case = example()
        cases = (
            (
                "escaped_line_comment",
                "Probe.escaped_line",
                "«hello--name»",
                """import ArtaReader

namespace Probe
arta_book

Theorem escaped_line
  Let p : Prop
  Suppose p, and call this «hello--name»
  Then p
Proof
  By «hello--name», p, as desired
    := «hello--name»

end Probe
""",
            ),
            (
                "escaped_block_comment",
                "Probe.escaped_block",
                "«hello/-name»",
                """import ArtaReader

namespace Probe
arta_book

Theorem escaped_block
  Let p : Prop
  Suppose p, and call this «hello/-name»
  Then p
Proof
  By «hello/-name», p, as desired
    := «hello/-name»

end Probe
""",
            ),
            (
                "escaped_with_real_comments",
                "Probe.escaped_comments",
                "«hello--name»",
                """import ArtaReader

namespace Probe
arta_book

-- «not an escaped identifier
Theorem escaped_comments
  Let p : Prop
  Suppose p, and call this «hello--name» -- real comment
  Then p
Proof
  By «hello--name», p, as desired /- real block comment -/
    := «hello--name» -- trailing comment

end Probe
""",
            ),
        )
        for case_name, theorem, escaped_name, text in cases:
            with self.subTest(case=case_name), TemporaryDirectory(dir=ROOT / ".cache") as folder:
                source = Path(folder) / f"{case_name}.lean"
                source.write_text(text)
                data = source.read_bytes()
                record = self.check_file(source, theorem)
                self.assertEqual(record.outcome, Outcome.ACCEPTED)
                assert record.proof
                region = reading_adapter.source_proof_region(data, theorem)
                control = replace(base_case, proof_region=region)
                self.assertEqual(covers(record, control, data), ())
                self.assertTrue(
                    data[region.start:region.end].endswith(escaped_name.encode("utf-8")),
                    f"proof region truncated: {data[region.start:region.end]!r}",
                )
                self.assertNotEqual(covers(replace(record, proof=()), control, data), ())


if __name__ == "__main__":
    unittest.main()
