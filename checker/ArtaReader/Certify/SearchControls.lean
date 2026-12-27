import ArtaReader.Certify.Certify
import ArtaReader.Almanac.LeanLibrary.Nat
import ArtaReader.Almanac.Sets
import Mathlib.Order.SetNotation

/-! What finding a certificate costs, in rows tried (`Search.Bounds.rows`).

Where a reason differs from the fact the proof has for it, the search can read `Because p, q` in
several ways, and each way asks for the same rest of the proof. The rest is searched for once
(`Search.ask`), and each text here takes a few hundred rows. Searched for again after every way, six
such sentences use up the 200,000 rows a proof is allowed: a right text is then refused, and a wrong
one is not told why. -/
open Lean Elab Command

namespace Arta.Certify.SearchControls

/-- Certify the theorem of `cmd`, and require a verdict that is as `expected` within `rows` rows. -/
private def certifiedWithin (rows : Nat) (cmd : Syntax) (expected : Certificates.Verdict → Bool) :
    CommandElabM Unit := do
  elabCommand cmd
  let verdicts ← Certificates.certifyCommand cmd
  let #[verdict] := verdicts | throwError "expected one theorem, not {verdicts.size}"
  unless expected verdict do logError m!"another verdict than expected: {verdict.line}"
  unless verdict.tried ≤ rows do logError m!"{verdict.name}: {verdict.tried} rows tried, over {rows}"

elab "#checked_within " rows:num cmd:command : command =>
  certifiedWithin rows.getNat cmd (·.stage == .checked)

/-- The theorem is refused for a claim that does not hold, in words that begin with `why`. -/
elab "#refused_within " rows:num why:str cmd:command : command =>
  certifiedWithin rows.getNat cmd fun verdict =>
    verdict.stage == .claims && verdict.why.startsWith why.getString

/-! ## Right texts

The reason and the fact differ in the name of a variable the text leaves unnamed, `fun _` and the
notations with a variable of their own, or in a name defined after the fact was stated. -/

#checked_within 1000
Theorem block_6
  Let f : ℕ → ℕ
  Suppose f = (fun _ : ℕ ↦ 0)
  Then f 1 = 0 ∧ f 2 = 0
Proof
  We claim that f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0
    Because f = (fun _ : ℕ ↦ 0), f 1 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 1
    Because f = (fun _ : ℕ ↦ 0), f 2 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 2
    Because f = (fun _ : ℕ ↦ 0), f 3 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 3
    Because f = (fun _ : ℕ ↦ 0), f 4 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 4
    Because f = (fun _ : ℕ ↦ 0), f 5 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 5
    Because f = (fun _ : ℕ ↦ 0), f 6 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 6
    Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0, as desired
      := ⟨‹f 1 = 0›, ‹f 2 = 0›, ‹f 3 = 0›, ‹f 4 = 0›, ‹f 5 = 0›, ‹f 6 = 0›⟩
  Then f 1 = 0 ∧ f 2 = 0, as desired
    := ⟨(‹f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0›).1,
         (‹f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0›).2.1⟩

#checked_within 1000
Theorem image_block_6
  Let S : Set ℕ
  Suppose S = {k + k | k : ℕ}
  Then 1 + 1 ∈ S
Proof
  We claim that 1 + 1 ∈ S ∧ 2 + 2 ∈ S ∧ 3 + 3 ∈ S ∧ 4 + 4 ∈ S ∧ 5 + 5 ∈ S ∧ 6 + 6 ∈ S
    Because S = {k + k | k : ℕ}, 1 + 1 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨1, rfl⟩
    Because S = {k + k | k : ℕ}, 2 + 2 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨2, rfl⟩
    Because S = {k + k | k : ℕ}, 3 + 3 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨3, rfl⟩
    Because S = {k + k | k : ℕ}, 4 + 4 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨4, rfl⟩
    Because S = {k + k | k : ℕ}, 5 + 5 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨5, rfl⟩
    Because S = {k + k | k : ℕ}, 6 + 6 ∈ S
      := by rw [‹S = {k + k | k : ℕ}›]; exact ⟨6, rfl⟩
    Then 1 + 1 ∈ S ∧ 2 + 2 ∈ S ∧ 3 + 3 ∈ S ∧ 4 + 4 ∈ S ∧ 5 + 5 ∈ S ∧ 6 + 6 ∈ S, as desired
      := ⟨‹1 + 1 ∈ S›, ‹2 + 2 ∈ S›, ‹3 + 3 ∈ S›, ‹4 + 4 ∈ S›, ‹5 + 5 ∈ S›, ‹6 + 6 ∈ S›⟩
  Then 1 + 1 ∈ S, as desired
    := (‹1 + 1 ∈ S ∧ 2 + 2 ∈ S ∧ 3 + 3 ∈ S ∧ 4 + 4 ∈ S ∧ 5 + 5 ∈ S ∧ 6 + 6 ∈ S›).1

#checked_within 1000
Theorem union_block_6
  Let f : ℕ → ℕ
  Let A : ℕ → Set ℕ
  Let I, U : Set ℕ
  Suppose U = ⋃ i ∈ I, A i
  Suppose ∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0
  Then f 1 = 0
Proof
  We claim that f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0
    Because U = ⋃ i ∈ I, A i, f 1 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 1 ‹U = ⋃ i ∈ I, A i›
    Because U = ⋃ i ∈ I, A i, f 2 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 2 ‹U = ⋃ i ∈ I, A i›
    Because U = ⋃ i ∈ I, A i, f 3 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 3 ‹U = ⋃ i ∈ I, A i›
    Because U = ⋃ i ∈ I, A i, f 4 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 4 ‹U = ⋃ i ∈ I, A i›
    Because U = ⋃ i ∈ I, A i, f 5 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 5 ‹U = ⋃ i ∈ I, A i›
    Because U = ⋃ i ∈ I, A i, f 6 = 0
      := ‹∀ n : ℕ, (U = ⋃ i ∈ I, A i) → f n = 0› 6 ‹U = ⋃ i ∈ I, A i›
    Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0, as desired
      := ⟨‹f 1 = 0›, ‹f 2 = 0›, ‹f 3 = 0›, ‹f 4 = 0›, ‹f 5 = 0›, ‹f 6 = 0›⟩
  Then f 1 = 0, as desired
    := (‹f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0›).1

#checked_within 1000
Theorem folded_6
  Let f, g : ℕ → ℕ and n ∈ ℕ
  Suppose f (n + 1) = 0
  Suppose ∀ j : ℕ, f (n + 1) = 0 → g j = 0
  Then g (n + 1) = 0
Proof
  Define m = n + 1
  We claim that g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0 ∧ g 5 = 0 ∧ g m = 0
    Because f (n + 1) = 0, g 1 = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› 1 ‹f (n + 1) = 0›
    Because f (n + 1) = 0, g 2 = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› 2 ‹f (n + 1) = 0›
    Because f (n + 1) = 0, g 3 = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› 3 ‹f (n + 1) = 0›
    Because f (n + 1) = 0, g 4 = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› 4 ‹f (n + 1) = 0›
    Because f (n + 1) = 0, g 5 = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› 5 ‹f (n + 1) = 0›
    Because f (n + 1) = 0, g m = 0
      := ‹∀ j : ℕ, f (n + 1) = 0 → g j = 0› m ‹f (n + 1) = 0›
    Then g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0 ∧ g 5 = 0 ∧ g m = 0, as desired
      := ⟨‹g 1 = 0›, ‹g 2 = 0›, ‹g 3 = 0›, ‹g 4 = 0›, ‹g 5 = 0›, ‹g m = 0›⟩
  Then g (n + 1) = 0, as desired
    := (‹g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0 ∧ g 5 = 0 ∧ g m = 0›).2.2.2.2.2

#checked_within 1000
Theorem case_6
  Let f : ℕ → ℕ and n ∈ ℕ
  Suppose f = (fun _ : ℕ ↦ 0)
  Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ (n = 0 ∨ ¬ n = 0)
Proof
  We consider the cases n = 0 and ¬ n = 0
  Case n = 0
    Because f = (fun _ : ℕ ↦ 0), f 1 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 1
    Because f = (fun _ : ℕ ↦ 0), f 2 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 2
    Because f = (fun _ : ℕ ↦ 0), f 3 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 3
    Because f = (fun _ : ℕ ↦ 0), f 4 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 4
    Because f = (fun _ : ℕ ↦ 0), f 5 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 5
    Because f = (fun _ : ℕ ↦ 0), f 6 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 6
    Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ (n = 0 ∨ ¬ n = 0), as desired
      := ⟨‹f 1 = 0›, ‹f 2 = 0›, ‹f 3 = 0›, ‹f 4 = 0›, ‹f 5 = 0›, ‹f 6 = 0›, Or.inl ‹n = 0›⟩
  Case ¬ n = 0
    Because f = (fun _ : ℕ ↦ 0), f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧
          (n = 0 ∨ ¬ n = 0), as desired
      := ⟨congrFun ‹f = (fun _ : ℕ ↦ 0)› 1, congrFun ‹f = (fun _ : ℕ ↦ 0)› 2,
           congrFun ‹f = (fun _ : ℕ ↦ 0)› 3, congrFun ‹f = (fun _ : ℕ ↦ 0)› 4,
                 congrFun ‹f = (fun _ : ℕ ↦ 0)› 5, congrFun ‹f = (fun _ : ℕ ↦ 0)› 6,
                       Or.inr ‹¬ n = 0›⟩

/-! ## Reasons that no sentence states

The search first reads such a reason as a fact that the context gives. The discharger refuses that claim,
and only then does the search read the reason as evident. The first pass reports all six refusals, and
the second finds the derivation. With one refusal in a pass there would be seven passes, and forty such
reasons would use up the 200,000 rows. -/

#checked_within 1000
Theorem evident_6
  Let f : ℕ → ℕ
  Then 0 < f 1 + 2 ∧ 0 < f 2 + 2 ∧ 0 < f 3 + 2 ∧ 0 < f 4 + 2 ∧ 0 < f 5 + 2 ∧ 0 < f 6 + 2
Proof
  Because 0 < 2, 0 < f 1 + 2
    := Nat.lt_add_left (f 1) ‹0 < 2›
  Because 0 < 2, 0 < f 2 + 2
    := Nat.lt_add_left (f 2) ‹0 < 2›
  Because 0 < 2, 0 < f 3 + 2
    := Nat.lt_add_left (f 3) ‹0 < 2›
  Because 0 < 2, 0 < f 4 + 2
    := Nat.lt_add_left (f 4) ‹0 < 2›
  Because 0 < 2, 0 < f 5 + 2
    := Nat.lt_add_left (f 5) ‹0 < 2›
  Because 0 < 2, 0 < f 6 + 2
    := Nat.lt_add_left (f 6) ‹0 < 2›
  Then 0 < f 1 + 2 ∧ 0 < f 2 + 2 ∧ 0 < f 3 + 2 ∧ 0 < f 4 + 2 ∧ 0 < f 5 + 2 ∧ 0 < f 6 + 2, as desired
    := ⟨‹0 < f 1 + 2›, ‹0 < f 2 + 2›, ‹0 < f 3 + 2›, ‹0 < f 4 + 2›, ‹0 < f 5 + 2›, ‹0 < f 6 + 2›⟩

/-! ## Wrong texts

In each, nothing uses the claim before the last sentence of its block. No derivation is
found once the claims that would use it are refused, so every way is followed to its end. -/

#refused_within 5000 "claim 1: (conv)"
Theorem because_6_bad
  Let f : ℕ → ℕ
  Suppose f 0 = 0
  Suppose ∀ k : ℕ, f k = 0 → f (k + 1) = 0
  Then f 6 = 0
Proof
  We have f (0 + 1) = 0
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 0 ‹f 0 = 0›
  Because f (0 + 1) = 0, f (1 + 1) = 0
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 1 ‹f (0 + 1) = 0›
  Because f (1 + 1) = 0, f (2 + 1) = 0
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 2 ‹f (1 + 1) = 0›
  Because f (2 + 1) = 0, f (3 + 1) = 0
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 3 ‹f (2 + 1) = 0›
  Because f (3 + 1) = 0, f (4 + 1) = 0
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 4 ‹f (3 + 1) = 0›
  We have f 0 = 0 + 0
    := ‹f 0 = 0›
  Because f (4 + 1) = 0, f (5 + 1) = 0, as desired
    := ‹∀ k : ℕ, f k = 0 → f (k + 1) = 0› 5 ‹f (4 + 1) = 0›

-- The reason `0 < 2` is right, and its first reading is refused as well. The report must not name it.
#refused_within 5000 "claim 2: (conv)"
Theorem evident_and_bad
  Let f : ℕ → ℕ
  Suppose f 0 = 0
  Suppose ∀ n : ℕ, 0 < 2 → 0 ≤ f n → 0 < f n + 2
  Then 0 < f 1 + 2
Proof
  Because 0 < 2, it suffices to show that 0 ≤ f 1
    := ‹∀ n : ℕ, 0 < 2 → 0 ≤ f n → 0 < f n + 2› 1 ‹0 < 2›
  We have f 0 = 0 + 0
    := ‹f 0 = 0›
  Then 0 ≤ f 1, as desired
    := Nat.zero_le (f 1)

#refused_within 5000 "claim 13: (conv)"
Theorem idle_6
  Let f : ℕ → ℕ
  Suppose f = (fun _ : ℕ ↦ 0)
  Then f 1 = 0
Proof
  We claim that f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0
    Because f = (fun _ : ℕ ↦ 0), f 1 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 1
    Because f = (fun _ : ℕ ↦ 0), f 2 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 2
    Because f = (fun _ : ℕ ↦ 0), f 3 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 3
    Because f = (fun _ : ℕ ↦ 0), f 4 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 4
    Because f = (fun _ : ℕ ↦ 0), f 5 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 5
    Because f = (fun _ : ℕ ↦ 0), f 6 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 6
    We have f 0 = 0
      := congrFun ‹f = (fun _ : ℕ ↦ 0)› 0
    Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0, as desired
      := ⟨‹f 1 = 0›, ‹f 2 = 0›, ‹f 3 = 0›, ‹f 4 = 0›, ‹f 5 = 0›, ‹f 6 = 0›⟩
  Then f 1 = 0, as desired
    := (‹f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0›).1

-- The same text with a name for the variable, which nothing refers to.
set_option linter.unusedVariables false
#refused_within 5000 "claim 1: (conv)"
Theorem named_idle_6
  Let f : ℕ → ℕ
  Suppose f = (fun k : ℕ ↦ 0)
  Then f 1 = 0
Proof
  We claim that f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0
    Because f = (fun k : ℕ ↦ 0), f 1 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 1
    Because f = (fun k : ℕ ↦ 0), f 2 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 2
    Because f = (fun k : ℕ ↦ 0), f 3 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 3
    Because f = (fun k : ℕ ↦ 0), f 4 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 4
    Because f = (fun k : ℕ ↦ 0), f 5 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 5
    Because f = (fun k : ℕ ↦ 0), f 6 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 6
    We have f 0 = 0
      := congrFun ‹f = (fun k : ℕ ↦ 0)› 0
    Then f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0, as desired
      := ⟨‹f 1 = 0›, ‹f 2 = 0›, ‹f 3 = 0›, ‹f 4 = 0›, ‹f 5 = 0›, ‹f 6 = 0›⟩
  Then f 1 = 0, as desired
    := (‹f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0›).1

end Arta.Certify.SearchControls
