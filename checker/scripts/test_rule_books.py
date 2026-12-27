"""One small book for each rule of the reader, with the verdict that the rule gives it.

A rule that no text can break is not tested, however many tests pass: the checker's public tests noticed 40 of 156
breaks that an audit made in it on purpose, and none of them the validator's refusals switched off. Each refused book
here breaks one rule and nothing else, and says which words the refusal has. An accepted book is one that a rule
might wrongly refuse.
"""
from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
import re
import unittest

from scripts.external_manifest import CHECKER
from scripts.test_kernel_check import NATURALS, TOOL, KernelCheckCase, book, in_parallel, running

SETS = "import ArtaReader\nimport ArtaReader.Almanac.Sets"
SETS_AND_NATURALS = f"{NATURALS}\nimport ArtaReader.Almanac.Sets"
INTEGERS = "import ArtaReader\nimport ArtaReader.Almanac.IntegerArithmetic"


@dataclass(frozen=True)
class Case:
    """A book for one rule."""

    why: str
    body: str
    imports: str = "import ArtaReader"
    above: str = ""
    """What stands above `arta_book`."""
    flags: tuple[str, ...] = ()
    says: str = ""
    """Words of the refusal."""
    at: str | None = None
    """The line that is refused in these words, where they are said of another too."""

    @property
    def name(self) -> str:
        found = re.search(r"^(?:private )?(?:Theorem|Lemma|theorem|Conjecture) (\w+)", self.body, re.MULTILINE)
        if found is None:
            raise ValueError(f"no result in {self.why}")
        return found[1]

    @property
    def source(self) -> str:
        above = f"{self.above}\n\n" if self.above else ""
        return book("Rule", self.body, self.imports, f"{above}arta_book\n\n")


# What a proof may cite, and what a book may give itself.
SCOPE_REFUSED = (
    Case("an axiom other than the standard three", """\
Lemma cheat_used
  Let n ∈ Nat
  Then n = n + 1
Proof
  Then n = n + 1, as desired
    := cheat n""",
         above="axiom cheat (n : Nat) : n = n + 1",
         says="`Rule.cheat_used` uses `Rule.cheat`, an axiom"),
    Case("a theorem above arta_book is setup, never a result", """\
Lemma helper_used
  Let n ∈ Nat
  Then n + 0 = n
Proof
  Then n + 0 = n, as desired
    := helper n""",
         above="theorem helper (n : Nat) : n + 0 = n := rfl",
         says="uses `Rule.helper`, which `_stdin` declares above its `arta_book`"),
    Case("Lean's library of Nat without the chunk that provides it", """\
Lemma add_comm_used
  Let a, b ∈ Nat
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := Nat.add_comm a b""",
         says="which the chunk `ArtaReader.Almanac.LeanLibrary.Nat` provides and this book does not import"),
    Case("a datum of the library that carries a proof", """\
Lemma datum_used
  ∃ i : Fin 4, i = i
Proof
  Then ∃ i : Fin 4, i = i, as desired
    := ⟨Fin.last 3, rfl⟩""",
         says="uses `Fin.last`, data that holds proofs from Lean's library"),
    Case("an authored helper named like a generated one", """\
Lemma authored_used
  Let n ∈ Nat
  Then n + 0 = n
Proof
  Then n + 0 = n, as desired
    := Shape.inj n""",
         above="""\
inductive Shape | dot
theorem Shape.inj (n : Nat) : n + 0 = n := rfl""",
         says="uses `Rule.Shape.inj`, which `_stdin` declares above its `arta_book`"),
    Case("an authored helper with an auxiliary-looking name", """\
Lemma auxiliary_used
  Let n ∈ Nat
  Then n + 0 = n
Proof
  Then n + 0 = n, as desired
    := helper._proof_1 n""",
         above="""\
theorem helper (n : Nat) : n + 0 = n := _proof_1 n
where _proof_1 (n : Nat) : n + 0 = n := rfl""",
         says="uses `Rule.helper._proof_1`, which `_stdin` declares above its `arta_book`"),
    Case("a proof taken out of data that only plumbing admits", """\
Lemma site_constant
  Let i : Fin 3
  Then (Fin.succAbove 1 i).val < 4
Proof
  Then (Fin.succAbove 1 i).val < 4, as desired
    := (Fin.succAbove 1 i).isLt""",
         imports=SETS_AND_NATURALS,
         says="`Rule.site_constant` uses a proof taken out of the value of `Fin.succAbove` (by `Fin.isLt`)"),
    Case("the same proof, the datum named by a `Define`", """\
Lemma site_let
  Let i : Fin 3
  Then (Fin.succAbove 1 i).val < 4
Proof
  Define k = Fin.succAbove 1 i
  Then (Fin.succAbove 1 i).val < 4, as desired
    := k.isLt""",
         imports=SETS_AND_NATURALS,
         says="`Rule.site_let` uses a proof taken out of the value of `Fin.succAbove` (by `Fin.isLt`)"),
    Case("the same proof, the datum passed through `id`", """\
Lemma site_cast
  Let i : Fin 3
  Then (Fin.succAbove 1 i).val < 4
Proof
  Then (Fin.succAbove 1 i).val < 4, as desired
    := (id (Fin.succAbove 1 i)).isLt""",
         imports=SETS_AND_NATURALS,
         says="`Rule.site_cast` uses a proof taken out of the value of `Fin.succAbove` (by `Fin.isLt`)"),
    Case("a proof taken out of the same datum by `casesOn`, in a `def` above the line", """\
Lemma site_recursor
  Let i : Fin 3
  Then (Fin.succAbove 1 i).val < 4
Proof
  Then (Fin.succAbove 1 i).val < 4, as desired
    := isLt_of (Fin.succAbove 1 i)""",
         imports=SETS_AND_NATURALS,
         above="def isLt_of (i : Fin 4) : i.val < 4 := Fin.casesOn i (fun _ h => h)",
         says="a book holds no result proved in Lean: `Rule.isLt_of`"),
    Case("a procedure no imported chunk declares", """\
Lemma procedure_used
  Let a, b ∈ Nat
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := by omega""",
         says="uses the procedure `omega`, which no chunk this book imports declares"),
    Case("a procedure's lemma named by hand", """\
Lemma lemma_named
  Let x, y ∈ Int
  Suppose x > y
  Then y < x
Proof
  Then y < x, as desired
    := Lean.Omega.Int.lt_of_gt ‹x > y›""",
         imports=INTEGERS,
         says="a lemma of integer arithmetic (ArtaReader.Almanac.IntegerArithmetic) named by hand"),
    Case("a book may not register the lemmas of a theory itself", """\
arta_theory "what this book needs"
  lemmas Nat.add_comm

Lemma own_theory
  Let a, b ∈ Nat
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := Nat.add_comm a b""",
         says="only a shipped chunk of the Almanac declares a theory"),
)

# What a justification may be.
JUSTIFICATION_REFUSED = (
    Case("a justification holds a proof of its own", """\
Lemma nested_have
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := have h : a = b := ‹a = b›; h.symm""",
         says="structural reasoning (`have`)"),
    Case("a justification is a tactic proof", """\
Lemma tactic_proof
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := by cases ‹a = b›; rfl""",
         says="structural reasoning (`cases`)"),
    Case("an eliminator given its cases as functions", """\
Lemma eliminator_used
  Let p, q : Prop
  Suppose p ∨ q
  Then q ∨ p
Proof
  Then q ∨ p, as desired
    := Or.elim ‹p ∨ q› (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)""",
         says="splits cases or uses induction (`Or.elim` applied to a case or a step)"),
    Case("a chain written as `.trans` steps", """\
Lemma trans_chain
  Let a, b, c, d ∈ Nat
  Suppose a = b
  Suppose b = c
  Suppose c = d
  Then a = d
Proof
  Then a = d, as desired
    := (‹a = b›.trans ‹b = c›).trans ‹c = d›""",
         says="this justification chains steps with `.trans`"),
    Case("a closing procedure after a bare `simp`", """\
Lemma bare_simp
  Let a, b ∈ Nat
  Suppose a = b
  Then a + 0 = b
Proof
  Then a + 0 = b, as desired
    := by simp; omega""",
         imports=INTEGERS,
         says="a justification may end in at most one closing procedure"),
    Case("a tactic after the closing procedure", """\
Lemma after_closer
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := by omega; exact rfl""",
         imports=INTEGERS,
         says="a justification's closing procedure must be its last tactic"),
    Case("a `fun` takes a hypothesis apart by a pattern", """\
Lemma pattern_binder
  Let p, q, r : Prop
  Then p ∧ (q ∧ r) → r
Proof
  Then p ∧ (q ∧ r) → r, as desired
    := fun (And.intro _ ⟨_, hr⟩ : p ∧ (q ∧ r)) ↦ hr""",
         says="`fun` holds a step of its own (`(And.intro"),
    Case("a result hands an argument's parts to a step", """\
Lemma and_map
  Let p, q, r : Prop
  Suppose p ∧ q
  Suppose p → r
  Then r ∧ q
Proof
  Then r ∧ q, as desired
    := ⟨‹p → r› ‹p ∧ q›.left, ‹p ∧ q›.right⟩

Lemma parts_handed
  Let p, q : Prop
  Suppose p ∧ q
  Then (p ∨ q) ∧ q
Proof
  Then (p ∨ q) ∧ q, as desired
    := and_map ‹p ∧ q› (fun h ↦ Or.inl h)""",
         says="splits cases or uses induction (`and_map` applied to a case or a step)"),
    Case("`id` given an eliminator and its cases", """\
Lemma over_applied
  Let p, q : Prop
  Suppose p ∨ q
  Then q ∨ p
Proof
  Then q ∨ p, as desired
    := id Or.elim ‹p ∨ q› (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)""",
         says="splits cases or uses induction (`id` applied to a case or a step)"),
    Case("a closing procedure registered above `arta_book`", """\
Lemma own_closer
  Let a, b ∈ Nat
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := by wave""",
         imports=INTEGERS,
         above="""\
syntax (name := wave) "wave" : tactic
macro_rules | `(tactic| wave) => `(tactic| omega)
attribute [justification_closer] wave""",
         says="uses an unregistered tactic (`wave`)"),
    Case("a book registers a closing procedure of its own", """\
syntax (name := wave) "wave" : tactic
macro_rules | `(tactic| wave) => `(tactic| omega)
attribute [justification_closer] wave

/-! Lean reads each name that follows `attribute` as one more to mark. -/

Lemma registers
  Let a, b ∈ Nat
  Then a + b = b + a
Proof
  Then a + b = b + a, as desired
    := by omega""",
         imports=INTEGERS,
         says="a book may not give the attribute `justification_closer`"),
    Case("a justification holds a sentence", """\
Lemma sentence_inside
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := by
      Then b = a
        := ‹a = b›.symm""",
         says="this sentence is inside a justification"),
    Case("a result that only its name makes an induction", """\
Lemma pair_induction
  Let p, q : Prop
  Suppose p → q
  Then (p → q) ∧ True
Proof
  Then (p → q) ∧ True, as desired
    := ⟨‹p → q›, True.intro⟩

Lemma uses_pair
  Let p : Prop
  Then (p → p) ∧ True
Proof
  Then (p → p) ∧ True, as desired
    := pair_induction (fun h ↦ h)""",
         says="splits cases or uses induction (`pair_induction` applied to a case or a step)"),
)

# What a sentence gives as its reason.
REASONS_REFUSED = (
    Case("the desired result with no reason but `this`", """\
Lemma this_only
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then a = a ∧ b = a
    := ⟨rfl, (‹a = b›).symm⟩
  The desired result follows from this
    := this.right""",
         flags=("--prose-strict",),
         says="desired-result closing has no written reason"),
    Case("the closing writes no reason; its justification cites one", """\
Lemma no_reason
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  The desired result follows
    := (‹a = b›).symm""",
         flags=("--prose-strict",),
         says="desired-result closing has no written reason"),
)

# What a sentence gives as its reason.
REASONS_ACCEPTED = (
    Case("the reason \"by hypothesis\"", """\
Lemma by_hypothesis
  Let a, b ∈ Nat
  Suppose a = b
  Then a = b
Proof
  By hypothesis, a = b, as desired
    := ‹a = b›"""),
    Case("the reason \"by definition\"", """\
Lemma by_definition
  Let n ∈ Nat
  Then n + 0 = n
Proof
  By definition, n + 0 = n, as desired
    := rfl"""),
)

# What a sentence says of the goal.
SENTENCES_REFUSED = (
    Case("the text states another goal than the one it has", """\
Lemma goal_stated
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  We need to show that a = b + 0
  Then b = a, as desired
    := (‹a = b›).symm""",
         says="this sentence states the goal, but"),
    Case("a part is labeled with another part's letter", """\
Lemma part_label
  Let a ∈ Nat
  Then a = a ∧ a = a
Proof
  (b) Then a = a, as desired
    := rfl
  (a) Then a = a, as desired
    := rfl""",
         says="this is part (a) of the result, but the text labels it (b)"),
    Case("`In each remaining case` before any case is given", """\
Lemma remaining_case
  Let n ∈ Nat
  Then n = n
Proof
  We consider the cases of n
  In each remaining case,
    Then n = n, as desired
      := rfl""",
         says="the text has given no case yet, so every case remains"),
    Case("the text says each case after it gave one", """\
Lemma each_case
  Let n ∈ Nat
  Then n = n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0, as desired
      := rfl
  In each case,
    Then n = n, as desired
      := rfl""",
         says="the text has given 1 of the cases already"),
    Case("the text proves uniqueness where the goal states none", """\
Lemma no_uniqueness
  ∀ y : Nat, y = y
Proof
  To prove uniqueness, let y ∈ Nat
  Then y = y, as desired
    := rfl""",
         says="the text proves uniqueness, but the goal is not"),
    Case("the text proves the other direction of a plain implication", """\
Lemma no_direction
  Let n ∈ Nat
  Then n = 0 → n = 0
Proof
  To prove the other direction, suppose n = 0
  Hence n = 0, as desired
    := this""",
         says="the text proves the other direction, but the goal is neither"),
    Case("`First suppose` where the goal is no equivalence", """\
Lemma no_equivalence
  Let n ∈ Nat
  Then n = 0 → n = 0
Proof
  First suppose n = 0
  Hence n = 0, as desired
    := this""",
         says="`First suppose` begins one direction of an"),
    Case("a remark closes the goal", """\
Lemma remark_closes
  Let n ∈ Nat
  Then n = n
Proof
  Remark: Then n = n, as desired
    := rfl""",
         says="a remark is an aside, but this one closes a goal"),
    Case("`Take` is justified where no witness has a bound", """\
Lemma take_bound
  Let n ∈ Nat
  Then ∃ k : Nat, n = k
Proof
  Take n
    := rfl
  Then n = n, as desired
    := rfl""",
         says="but no witness here has a bound"),
    Case("`Let n be such that p` where the goal supposes something else", """\
Lemma let_be
  ∀ n : Nat, n = 0 → 0 = n
Proof
  Let n ∈ Nat be such that n = 1
  Then 0 = n, as desired
    := (‹n = 0›).symm""",
         says="`Let n be such that p` answers a goal"),
    Case("`Define` without a value", """\
Lemma define_proof
  Let n ∈ Nat
  Then n = n
Proof
  Define y : Nat
  Then n = n, as desired
    := rfl""",
         says="`Define` names a term"),
)

# What a claim, a premise and a statement are for, and what a theorem is found by.
WHOLE_REFUSED = (
    Case("a statement true only because subtraction on Nat stops at zero", """\
Lemma junk_value
  Let n ∈ Nat
  Then 0 - n = 0
Proof
  Then 0 - n = 0, as desired
    := Nat.zero_sub n""",
         imports=NATURALS,
         says="truncated subtraction `0 - n`"),
    Case("a claim that nothing uses", """\
Lemma unused_claim
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then a + 0 = a
    := rfl
  Then b = a, as desired
    := (‹a = b›).symm""",
         says="this claim is not used by the rest of the proof"),
    Case("a claim that only an unused claim uses", """\
Lemma unused_pair
  Let a, b ∈ Nat
  Suppose a = b
  Then a = a
Proof
  Then b = a
    := (‹a = b›).symm
  Then a = b
    := this.symm
  Then a = a, as desired
    := rfl""",
         says="this claim is not used by the rest of the proof", at="  Then b = a"),
    Case("a premise that only a Lean `variable` states", """\
variable (n : Nat) (hidden : n = 0)
include hidden
theorem hidden_premise : 0 = n := by
  Then 0 = n, as desired
    := hidden.symm""",
         says="the theorem assumes `hidden : n = 0`, which only the Lean setup states"),
    Case("an instance that only a Lean `variable` states", """\
variable (n : Nat) [IsZero n]
theorem hidden_instance : n = n := by
  Then n = n, as desired
    := rfl""",
         above="class IsZero (n : Nat) : Prop where out : n = 0",
         says="the theorem assumes `IsZero n`, which only the Lean setup states"),
    Case("a statement that the witness 0 proves by itself", """\
Lemma degenerate_witness
  Let n ∈ Nat
  Then ∃ k : Nat, n ⋅ k = 0
Proof
  Take 0
  Then n ⋅ 0 = 0, as desired
    := rfl""",
         says="the statement holds with the degenerate witness 0"),
)

# What a claim, a premise and a statement are for, and what a theorem is found by.
WHOLE_ACCEPTED = (
    Case("a theorem after `… in`: a proof the validator did not read is refused by name", """\
set_option maxRecDepth 1000 in
Theorem after_in
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := (‹a = b›).symm"""),
    Case("a chain whose last link is a membership: a = b, then b in S", """\
Lemma chain_mem
  Let S ⊆ Nat
  Let a, b ∈ Nat
  Suppose a = b
  Suppose b ∈ S
  Then a ∈ S
Proof
  Then a = b
           := ‹a = b›
         ∈ S, as desired
           := ‹b ∈ S›""",
         imports=SETS),
    Case("a chain that continues from a membership by an inclusion: a in S, then S in T", """\
Lemma chain_within
  Let S, T ⊆ Nat
  Let a ∈ Nat
  Suppose a ∈ S
  Suppose S ⊆ T
  Then a ∈ T
Proof
  Then a ∈ S
           := ‹a ∈ S›
         ⊆ T, as desired
           := ‹S ⊆ T›""",
         imports=SETS),
    Case("a last claim that states the goal's equation the other way round", """\
Lemma closes_symm
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then a = b, as desired
    := ‹a = b›"""),
    Case("a private theorem written in Arta Lean", """\
private theorem helper (a b : Nat) (h : a = b) : b = a := by
  Then b = a
    := h.symm

Lemma uses_helper
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  By helper, b = a, as desired
    := helper a b ‹a = b›"""),
    Case("a theorem inside another command", """\
#guard_msgs in
Theorem inside_guard
  Let a, b ∈ Nat
  Suppose a = b
  Then b = a
Proof
  Then b = a, as desired
    := (‹a = b›).symm"""),
)


class RuleBooks(KernelCheckCase):
    def checked(self, cases: Sequence[Case]) -> dict[str, dict[str, object]]:
        self.assertEqual(len({case.name for case in cases}), len(cases))
        jobs = {}
        for case in cases:
            path = self.root / f"{case.name}.lean"
            path.write_text(case.source)
            jobs[case.name] = running(CHECKER, TOOL, "check", path, "--json", *case.flags)
        return {name: self.record(result.returncode, result) for name, result in in_parallel(jobs).items()}

    def test_each_broken_rule_is_refused_in_its_own_words(self) -> None:
        cases = (*SCOPE_REFUSED, *JUSTIFICATION_REFUSED, *REASONS_REFUSED, *SENTENCES_REFUSED, *WHOLE_REFUSED)
        records = self.checked(cases)
        for case in cases:
            with self.subTest(rule=case.why):
                record = records[case.name]
                self.assertEqual(record["status"], "defective", record)
                reasons = record["reasons"]
                assert isinstance(reasons, list)
                self.assertTrue(case.says, f"say which words refuse it: {reasons}")
                lines = [reason["span"]["line"] for reason in reasons if case.says in reason["message"]]
                self.assertTrue(lines, f"not refused in the words {case.says!r}: {reasons}")
                if case.at is not None:
                    self.assertIn(case.source.split("\n").index(case.at) + 1, lines)

    def test_a_book_that_breaks_no_rule_is_accepted(self) -> None:
        cases = (*REASONS_ACCEPTED, *WHOLE_ACCEPTED)
        records = self.checked(cases)
        for case in cases:
            with self.subTest(rule=case.why):
                self.assertEqual(records[case.name]["status"], "accepted", records[case.name])


if __name__ == "__main__":
    unittest.main()
