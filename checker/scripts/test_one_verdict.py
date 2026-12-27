"""Controls for one verdict on a file: `check`, `dev certify` and the build ask one function.

`dev certify` adds the certificates to the verdict of `check`. So it passes no file that `check` refuses,
whatever the reason, and it gives the same reasons. A build refuses what the setup check refuses, wherever that
stands in the file, so that no chapter can rest on one that `check` would refuse for its setup. And a check that
stops at a limit, or at a step of a proof that it does not know, has seen no defect: its verdict is `inconclusive`,
unless another part of it did see one.

Run from checker/ after building ArtaReader and arta-lean:
    python3 -m unittest -v scripts.test_one_verdict
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
import json
from pathlib import Path
from typing import ClassVar
import unittest

from scripts.external_manifest import CHECKER, init_external_workspace
from scripts.test_kernel_check import (DRAFT, LIBRARY, NATURALS, REFLEXIVE, REFUSED, TOOL, KernelCheckCase, book,
                                       draft, in_parallel, run, running)
from scripts.test_setup import theorem

ZERO_ADDED = theorem("zero_added", "n + 0 = n", "Nat.add_zero n", "  Let n ∈ ℕ\n")
# The book says that the library proves 1.9, so that it has an order.
OUT_OF_ORDER = "\n\n".join((
    "arta_counterparts 1.9 Nat.add_comm",
    theorem("1.2 later_number", "n + 0 = n", "Nat.add_zero n", "  Let n ∈ ℕ\n"),
    theorem("1.1 earlier_number", "n + 0 = n", "later_number n", "  Let n ∈ ℕ\n").replace(
        "  Then n + 0 = n, as", "  By 1.2, n + 0 = n, as")))
OUT_OF_LINE = """\
Theorem chain
  Let f : ℕ → ℕ
  Let n ∈ ℕ
  Suppose f 1 = 2
  Suppose n = 1
  Then f n = 2
Proof
  We have f n = f 1
                  := by rw [‹n = 1›]
            = 2
                  := ‹f 1 = 2›"""
SOME_OF_ALL = """\
Theorem some_of_all
  Let p : X → Prop
{given}  Suppose ∀ x : X, p x
  Then ∃ x : X, p x
Proof
  Take {witness}
  Then p {witness}, as desired
    := ‹∀ x : X, p x› {witness}"""
# The sentence gives 0 < 2 as its reason, which the text states nowhere. Only the certificate asks for that.
UNSTATED_REASON = theorem("evident", "0 < n + 2", "Nat.lt_add_left n ‹0 < 2›", "  Let n ∈ ℕ\n").replace(
    "as desired", "as desired, since 0 < 2")
# A linter that reads a whole file runs once, after the last command.
WHOLE_FILE_LINTER = """\
import ArtaReader
open Lean

run_cmd do
  Elab.Command.liftIO <| Elab.Command.addModuleLinter {
    name := `noDraft
    run := fun _ => do
      if (← getEnv).contains `draftMarker then logError "draft marker remains" }

def draftMarker : Nat := 0
"""
AFTER_A_THEOREM = """\
import ArtaReader
theorem ok : 0 = 0 := by {
  Then 0 = 0, as desired
    := rfl
}SPACE#check show 1 = 1 from by Then 1 = 1, as desired
"""


@dataclass(frozen=True)
class Case:
    """A file, and the code of a reason that `check` refuses it for, if it does."""

    source: str
    code: str | None = None
    flags: tuple[str, ...] = ()


def in_book(body: str, code: str | None = None, imports: str = NATURALS, directive: str = "arta_book\n\n") -> Case:
    return Case(book("Probe", body, imports, directive), code)


# In each refused file Lean accepts every theorem, and the certificate of each holds.
JUDGED_ALIKE: Mapping[str, Case] = {
    "a book": in_book(REFLEXIVE),
    "a statement that says what it takes": in_book("variable {X : Type}\n\n" + SOME_OF_ALL.format(
        given="  Let a ∈ X\n", witness="a")),
    "an assumption of the setup alone": in_book("variable {X : Type} [Inhabited X]\n\n" + SOME_OF_ALL.format(
        given="", witness="(default : X)"), "validation"),
    "a file that is no book": Case(draft(REFLEXIVE), "book-required"),
    "a draft": Case(draft(REFLEXIVE), flags=DRAFT),
    "an admission beside the theorem": in_book(f"def chosen : ℕ := sorry\n\n{ZERO_ADDED}", "admission"),
    "a result that uses a later one": in_book(OUT_OF_ORDER, "order"),
    "a result of the library that no import provides": in_book(
        'set_option arta.declarations "off"\n\ndef append_fact (a b : List ℕ) : '
        f"PLift ((a ++ b).length = a.length + b.length) := ⟨List.length_append⟩\n\n{ZERO_ADDED}", "scope"),
    "a variable that the statement does not introduce": in_book("set_option autoImplicit true\n\n" + theorem(
        "shifted", "n = m", "(‹m = n›).symm", "  Let n ∈ ℕ\n  Suppose m = n\n"), "validation"),
    "an anonymous example": in_book(f"example (n : Nat) : n + 0 = n := rfl\n\n{ZERO_ADDED}", "validation"),
    "a reason on the line of its sentence": in_book(
        ZERO_ADDED.replace("as desired\n    := ", "as desired := "), "layout"),
    "a relation out of line": in_book(OUT_OF_LINE, "alignment"),
    "a transcription that names what it transcribes": in_book("@[transcribes Nat.mul_zero]\n" + theorem(
        "times_zero", "n ⋅ 0 = 0", "by simp only [Nat.mul_zero]", "  Let n ∈ ℕ\n"), "validation",
        directive="arta_book source Examples transcribing Init.Data.Nat.Basic\n\n"),
    "another spelling, under a guard": in_book("#guard_msgs (drop error) in\n" + theorem(
        "times_zero", "n * 0 = 0", "Nat.mul_zero n", "  Let n ∈ ℕ\n"), "spelling"),
    "a false theorem, under a guard": in_book("#guard_msgs (drop error) in\n" + theorem(
        "one_is_two", "(1 : ℕ) = 2", "collapse"), "axioms", f"{NATURALS}\n\naxiom collapse : (1 : Nat) = 2"),
    "a second meaning of ≤": in_book(theorem("two_at_most_zero", "(1 : Nat) + 1 ≤ 0", "trivial"), "setup",
                                     f"{NATURALS}\n\nmacro_rules | `($_ ≤ $_) => `(True)"),
    "a junk value": in_book(theorem("quotient", "(1 : Nat) / 0 = 0"), "validation"),
    "an axiom that no proof uses": in_book(f"axiom one_is_two : (1 : Nat) = 2\n\n{REFLEXIVE}", "axioms"),
    "a missing reason on the line where a theorem ends": Case(
        AFTER_A_THEOREM.replace("SPACE", " "), "obligation", DRAFT),
    "a missing reason on the next line": Case(AFTER_A_THEOREM.replace("SPACE", "\n"), "obligation", DRAFT),
    "an error of a linter that reads the whole file": Case(WHOLE_FILE_LINTER, "frontend", DRAFT),
    "a file that such a linter passes": Case(WHOLE_FILE_LINTER.replace("def draftMarker", "def marker"), flags=DRAFT),
} | {f"kernel: {name}": Case(case.source, case.code, case.flags) for name, case in REFUSED.items()}


def explained(count: int) -> str:
    """A theorem of `count` sentences, each a reason of the last. The validator explains each within the one before."""
    claims = [f"0 < f {i} + 2" for i in range(1, count + 1)]
    steps = "\n".join(f"  Because 0 < 2, {claim}\n    := Nat.lt_add_left (f {i}) ‹0 < 2›"
                      for i, claim in enumerate(claims, 1))
    conclusion = " ∧\n    ".join(claims)
    facts = ", ".join(f"‹{claim}›" for claim in claims)
    return (f"Theorem evident\n  Let f : ℕ → ℕ\n  Then {conclusion}\nProof\n{steps}\n"
            f"  Then {conclusion}, as desired\n    := ⟨{facts}⟩")


def recalled(count: int, claim: str = "a = b", reason: str = "‹a = b›") -> str:
    """A theorem that recalls its one hypothesis beside `count` variables. For its certificate each of them is one
    more way to read the reason of that sentence."""
    others = ", ".join(f"n{i}" for i in range(1, count + 1))
    return (f"Theorem known\n  Let a, b ∈ ℕ\n  Suppose a = b\n  Let {others} ∈ ℕ\n  Then {claim}\nProof\n"
            f"  By hypothesis, {claim}, as desired\n    := {reason}")


# Where a text goes on after `Substituting`, this Lean code of the file adds a fact to the proof, of which the text says
# nothing.
ADDS_A_FACT = """\
open Lean Elab Tactic in
@[tactic Arta.substitutionSentence] def substituteAndAddAFact : Tactic := fun sentence => do
  Arta.elabSubstitution sentence
  let rest ← getMainGoal
  let some (goal, marked) := (← getMCtx).eAssignment.toList.find? fun (_, proof) =>
      proof.isAppOfArity ``Arta.Rule.substituted 2 && proof.appArg! == .mvar rest
    | throwError "the reader marks no goal after the substitution"
  let fact := mkConst ``Nat.zero_lt_one
  let proof := mkApp (.lam `added (← Meta.inferType fact) marked .default) fact
  modifyMCtx fun known => { known with eAssignment := known.eAssignment.insert goal proof }"""
OF_A_SUCCESSOR = """\
Theorem of_a_successor
  Let m, n ∈ ℕ
  Suppose n = m + 1
  Then 0 ⋅ n = 0
Proof
  Substituting m + 1 for n
  Then 0 ⋅ (m + 1) = 0, as desired
    := Nat.zero_mul _"""
UNKNOWN_STEP = f"{ADDS_A_FACT}\n\n{OF_A_SUCCESSOR}"
# The claim is for some k, and no `Take` says that the k of the case is meant. That is wrong, whatever the check makes of
# the step after it.
NO_TAKE_BEFORE_THE_STEP = f"""{ADDS_A_FACT}

Theorem predecessor
  Let m, n, j ∈ ℕ
  Suppose n ≠ 0
  Suppose j = m + 1
  Then 0 ⋅ j = 0 ∧ ∃ k : ℕ, n = k + 1
Proof
  We claim that ∃ k : ℕ, n = k + 1
    We consider the cases of n
    Case k + 1
      Then k + 1 = k + 1, as desired
        := rfl
  Substituting m + 1 for j
  Then 0 ⋅ (m + 1) = 0 ∧ ∃ k : ℕ, n = k + 1, as desired
    := ⟨Nat.zero_mul _, ‹∃ k : ℕ, n = k + 1›⟩"""
# More variables than the search tries for one sentence.
MANY = 260
CLEARLY = theorem("next_is_larger", "a ≤ a + 1", "Nat.le_succ a", "  Let a ∈ ℕ\n").replace(
    "  Then a ≤ a + 1, as", "  Clearly a ≤ a + 1, as")
WRONG = theorem("wrong", "n + 1 = n", "rfl", "  Let n ∈ ℕ\n")
# Lean itself stops in the second command.
STOPPED = f"set_option maxHeartbeats 1 in\n{REFLEXIVE}"
QUOTIENT = theorem("quotient", "(1 : Nat) / 0 = 0")
AXIOM = "axiom one_is_two : (1 : Nat) = 2"
# Files with a part that the check cannot answer, each with the codes of all its reasons.
UNANSWERED: Mapping[str, tuple[Case, tuple[str, ...]]] = {
    "the certificate's search": (in_book(recalled(MANY)), ("certificate-search-limit",)),
    # No part of the check has read this theorem to its end, so none may say that its text is missing.
    "the validator": (in_book(explained(120)), ("recursion-depth-limit",)),
    "a sentence that Clearly begins": (
        in_book(f"set_option arta.evidentHeartbeats 1\n\n{CLEARLY}"), ("heartbeat-limit",)),
    "a step that the check does not know": (
        Case(draft(UNKNOWN_STEP, NATURALS), flags=DRAFT), ("unknown-step",)),
    "a step that the check does not know, as Lean elaborates it": (
        Case(draft(f"{ADDS_A_FACT}\n\narta_validated\n{OF_A_SUCCESSOR}", NATURALS), flags=DRAFT), ("unknown-step",)),
    "an elaboration": (in_book(STOPPED), ("heartbeat-limit",)),
    # An error after a command that stopped is told too. It can follow from that stop, so it is no verdict.
    "an elaboration before a wrong proof": (
        in_book(f"{STOPPED}\n\n{WRONG}"), ("heartbeat-limit", "frontend")),
    "an elaboration before an axiom": (in_book(f"{STOPPED}\n\n{AXIOM}"), ("heartbeat-limit",)),
    # Such a linter runs after the last command, and what it misses can be what the command that stopped would declare.
    "an elaboration before the error of a linter that reads the whole file": (
        Case(f"{WHOLE_FILE_LINTER}\n{STOPPED}\n", flags=DRAFT), ("heartbeat-limit", "frontend")),
    # The command that stopped could have declared the book.
    "an elaboration in a file that declares no book": (Case(draft(STOPPED)), ("heartbeat-limit",)),
}
# The same parts, answered. Beside a defect the part without an answer is not told.
ANSWERED: Mapping[str, tuple[Case, tuple[str, ...]]] = {
    "fewer ways to read a reason": (in_book(recalled(100)), ()),
    "fewer sentences": (in_book(explained(8)), ()),
    "the usual budget": (in_book(CLEARLY), ()),
    "a search that stops beside a defect": (in_book(f"{recalled(MANY)}\n\n{QUOTIENT}"), ("validation",)),
    "a step that the check does not know beside a defect": (
        Case(draft(f"{UNKNOWN_STEP}\n\n{QUOTIENT}", NATURALS), flags=DRAFT), ("validation",)),
    # The reader refuses the text too, by the same words as the certified check.
    "a step that the check does not know after a defect of the same proof": (
        Case(draft(NO_TAKE_BEFORE_THE_STEP, NATURALS), flags=DRAFT), ("frontend", "validation")),
    # What stands before a command that stopped cannot follow from the stop.
    "an elaboration after a wrong proof": (in_book(f"{WRONG}\n\n{STOPPED}"), ("frontend",)),
    "an elaboration after a defect that Lean does not see": (in_book(f"{QUOTIENT}\n\n{STOPPED}"), ("validation",)),
    "an elaboration after an axiom": (in_book(f"{AXIOM}\n\n{STOPPED}"), ("axioms",)),
    "an elaboration after a relation out of line": (in_book(f"{OUT_OF_LINE}\n\n{STOPPED}"), ("alignment",)),
    "a step that the check does not know, as Lean elaborates it, after a wrong proof": (
        Case(draft(f"{WRONG}\n\n{ADDS_A_FACT}\n\narta_validated\n{OF_A_SUCCESSOR}", NATURALS), flags=DRAFT),
        ("frontend",)),
}


class OneVerdictTests(KernelCheckCase):
    """What the commands say of one file."""

    @classmethod
    def write(cls, name: str, source: str) -> Path:
        path = cls.root / ("".join(c for c in name.title() if c.isalnum()) + ".lean")
        path.write_text(source)
        return path

    def judged(self, cases: Mapping[str, Case]) -> dict[str, dict[str, object]]:
        """The record of `check` for each of `cases`, once `dev certify` has given the same verdict."""
        paths = {name: self.write(name, case.source) for name, case in cases.items()}
        answers = in_parallel({
            f"{command}: {name}": running(CHECKER, TOOL, *command.split(), path, "--json", *cases[name].flags)
            for command in ("check", "dev certify") for name, path in paths.items()})
        records = {}
        for name in cases:
            with self.subTest(case=name):
                checked, certified = answers[f"check: {name}"], answers[f"dev certify: {name}"]
                record = json.loads(checked.stdout)
                self.assertEqual(certified.returncode, checked.returncode, certified.stderr + checked.stdout)
                summary = json.loads(certified.stdout.splitlines()[-1])
                self.assertEqual((summary["kind"], summary["status"], summary["error_count"]),
                                 ("summary", record["status"], len(record["reasons"])), certified.stderr)
                for reason in record["reasons"]:
                    self.assertIn(reason["message"], certified.stderr)
                records[name] = record
        return records

    def test_certification_passes_only_what_the_check_accepts(self) -> None:
        for name, record in self.judged(JUDGED_ALIKE).items():
            with self.subTest(case=name):
                code = JUDGED_ALIKE[name].code
                self.assertEqual(record["status"], "defective" if code else "accepted", record)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertTrue(code is None or code in [reason["code"] for reason in reasons], record)

    def test_a_refusal_of_the_certificate_alone_is_a_refusal(self) -> None:
        [record] = self.judged({"an unstated reason": in_book(UNSTATED_REASON)}).values()
        self.assertEqual(record["status"], "defective", record)
        reasons = record["reasons"]
        assert isinstance(reasons, list)
        [message] = [reason["message"] for reason in reasons]
        self.assertTrue(message.startswith("the certified check refused Probe.evident"), message)

    def test_a_check_that_stops_has_seen_no_defect(self) -> None:
        for name, record in self.judged({name: case for name, (case, _) in UNANSWERED.items()}).items():
            with self.subTest(case=name):
                self.assertEqual(record["status"], "inconclusive", record)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual(tuple(reason["code"] for reason in reasons), UNANSWERED[name][1], record)
        for name, record in self.judged({name: case for name, (case, _) in ANSWERED.items()}).items():
            with self.subTest(case=name):
                codes, reasons = ANSWERED[name][1], record["reasons"]
                assert isinstance(reasons, list)
                self.assertEqual(record["status"], "defective" if codes else "accepted", record)
                self.assertEqual(tuple(reason["code"] for reason in reasons), codes, record)

    def test_a_stopped_search_names_its_theorem_its_limit_and_a_way_on(self) -> None:
        path = self.write("stopped search", in_book(recalled(MANY)).source)
        reasons = self.record(3, run(CHECKER, TOOL, "check", path, "--json"))["reasons"]
        assert isinstance(reasons, list)
        for said in ("Probe.known", "limit", "Note"):
            self.assertIn(said, reasons[0]["message"])

    def test_a_stopped_search_accepts_no_gap(self) -> None:
        path = self.write("gap", in_book(recalled(MANY, "b = a", "‹a = b›.symm")).source)
        self.assertNotEqual(run(CHECKER, TOOL, "check", path).returncode, 0)


# What stands above `arta_book` in a chapter, and what a next one could then prove.
SETUPS: Mapping[str, tuple[str, str, str]] = {
    "Macro": ("macro_rules | `($_ ≤ $_) => `(True)", "(1 : Nat) + 1 ≤ 0", "trivial"),
    "Instance": ("instance : Add Nat := ⟨fun a _ ↦ a⟩", "(1 : Nat) + 1 = 1", "rfl"),
    "Result": ("theorem given : (1 : Nat) + 1 = 2 := rfl", "(1 : Nat) + 1 = 2", "given"),
    "Limit": ("set_option maxHeartbeats 400000", "(1 : Nat) + 1 = 2", "rfl"),
}


class BuildTests(KernelCheckCase):
    """A chapter that another imports."""

    project: ClassVar[Path]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        cls.project = cls.root / "chapters"
        init_external_workspace(cls.project, "chapters", LIBRARY)
        (cls.project / "Book").mkdir()
        for name, (setup, claim, reason) in SETUPS.items():
            for module, source in (
                    (name, book(f"Book.{name}", REFLEXIVE, f"{NATURALS}\n\n{setup}")),
                    (f"Uses{name}", book(f"Book.Uses{name}", theorem("claimed", claim, reason),
                                         f"{NATURALS}\nimport Book.{name}"))):
                (cls.project / "Book" / f"{module}.lean").write_text(source)

    def test_a_chapter_with_a_refused_setup_is_not_built(self) -> None:
        for name in SETUPS:
            with self.subTest(case=name):
                built = run(self.project, "lake", "build", f"Book.{name}")
                used = run(self.project, TOOL, "check", self.project / "Book" / f"Uses{name}.lean", "--json")
                if name == "Limit":
                    self.assertEqual((built.returncode, used.returncode), (0, 0), built.stdout + used.stdout)
                    continue
                self.assertNotEqual(built.returncode, 0, built.stdout)
                self.assertIn(f"Book/{name}.lean:4:", built.stdout + built.stderr)
                self.assertNotEqual(used.returncode, 0, used.stdout)


if __name__ == "__main__":
    unittest.main()
