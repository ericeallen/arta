-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Composition

import ArtaReader

namespace OAI

arta_book

noncomputable section
open scoped Classical BigOperators

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

variable {I K : Type} [Fintype K]

def orBits (x : K → Bool) : Bool := decide (∃ k, x k = true)

Lemma orBits_eq_true
  Let x : K → Bool.
  Then orBits x = true ↔ ∃ k, x k = true.
Proof
  By the definition of orBits, orBits x = true ↔ ∃ k, x k = true, as desired
    := by simp only [orBits, decide_eq_true_iff]

Lemma orBits_eq_false
  Let x : K → Bool.
  Then orBits x = false ↔ ∀ k, x k = false.
Proof
  By orBits_eq_true, orBits x = false ↔ ∀ k, x k = false, as desired
    := by simp only [Bool.eq_false_iff, ne_eq, orBits_eq_true, not_exists]

Lemma orBits_zero
  orBits (fun _ : K ↦ false) = false.
Proof
  By orBits_eq_false, orBits (fun _ : K ↦ false) = false, as desired
    := (orBits_eq_false _).mpr (fun _ ↦ rfl)

Lemma orBits_flip_of_witness
  Let x : K → Bool.
  Let i, j ∈ K.
  Suppose j ≠ i.
  Suppose x j = true.
  Then orBits (flip x {i}) = orBits x.
Proof
  By orBits_eq_true, orBits x = true
    := (orBits_eq_true x).mpr ⟨j, ‹x j = true›⟩
  By flip_singleton_other, flip x {i} j = true
    := by rw [flip_singleton_other (x := x) ‹j ≠ i›]; exact ‹x j = true›
  By orBits_eq_true, orBits (flip x {i}) = true
    := (orBits_eq_true _).mpr ⟨j, this⟩
  Then orBits (flip x {i}) = orBits x, as desired
    := this.trans ‹orBits x = true›.symm

def orCopies (f : (I → Bool) → Bool) : (K × I → Bool) → Bool := compose orBits f

Lemma orCopies_zero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Then orCopies (K := K) f (fun _ ↦ false) = false.
Proof
  By compose_zero, orCopies (K := K) f (fun _ ↦ false) = orBits (K := K) (fun _ ↦ false)
    := compose_zero (g := f) (orBits (K := K)) ‹f (fun _ ↦ false) = false›
  By orBits_zero, orCopies (K := K) f (fun _ ↦ false) = false, as desired
    := this.trans orBits_zero

variable [Fintype I]

Lemma sensitivityAt_orCopies_two
  Let f : (I → Bool) → Bool.
  Let x : K × I → Bool.
  Let i, j ∈ K.
  Suppose i ≠ j.
  Suppose f (fun a ↦ x (i, a)) = true.
  Suppose f (fun a ↦ x (j, a)) = true.
  Then sensitivityAt (orCopies f) x = 0.
Proof
  Define y = fun k ↦ f (fun a ↦ x (k, a))
  We claim that ∀ k, orBits (flip y {k}) = orBits y
    Let k ∈ K
    We consider the cases of i = k
    Case i = k
      We claim that j ≠ k
        Suppose j = k
        We have i = j
          := ‹i = k›.trans ‹j = k›.symm
        This is a contradiction
      By orBits_flip_of_witness, orBits (flip y {k}) = orBits y, as desired
        := orBits_flip_of_witness (x := y) this ‹f (fun a ↦ x (j, a)) = true›
    Case i ≠ k
      By orBits_flip_of_witness, orBits (flip y {k}) = orBits y, as desired
        := orBits_flip_of_witness (x := y) ‹i ≠ k› ‹f (fun a ↦ x (i, a)) = true›
  We claim that ∀ p, orCopies f (flip x {p}) = orCopies f x
    Let p ∈ K × I
    Suppose not
    Because ∀ k, orBits (flip y {k}) = orBits y, orBits (flip y {p.1}) = orBits y
      := (‹∀ k, orBits (flip y {k}) = orBits y›) p.1
    But by compose_flip_sensitive_iff, orBits (flip y {p.1}) ≠ orBits y, a contradiction
      := ((compose_flip_sensitive_iff orBits f x p.1 p.2).mp
        ‹orCopies f (flip x {p}) ≠ orCopies f x›).2
  By sensitivityAt_eq_zero_iff, sensitivityAt (orCopies f) x = 0, as desired
    := (sensitivityAt_eq_zero_iff (orCopies f) x).mpr this

Lemma sensitivityAt_orCopies_zero
  Let f : (I → Bool) → Bool.
  Let S₀ ∈ ℕ.
  Suppose ∀ x, f x = false → sensitivityAt f x ≤ S₀.
  Let x : K × I → Bool.
  Suppose orCopies f x = false.
  Then sensitivityAt (orCopies f) x ≤ Fintype.card K ⋅ S₀.
Proof
  Define y = fun k ↦ f (fun a ↦ x (k, a))
  By orBits_eq_false, ∀ i, y i = false
    := (orBits_eq_false y).mp ‹orCopies f x = false›
  By sensitivityAt_compose, sensitivityAt (orCopies f) x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y), sensitivityAt f (fun a ↦ x (i, a))
    := sensitivityAt_compose orBits f x
  We claim that ∀ i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y),
      sensitivityAt f (fun a ↦ x (i, a)) ≤ S₀
    Let i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y)
    Because ∀ i, y i = false, y i = false
      := (‹∀ i, y i = false›) i
    Hence sensitivityAt f (fun a ↦ x (i, a)) ≤ S₀, as desired
      := ‹∀ x, f x = false → sensitivityAt f x ≤ S₀› _ this
  By natural_sum_le,
      (∑ i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y), sensitivityAt f (fun a ↦ x (i, a))) ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y), S₀
    := natural_sum_le this
  By sum_constant,
      (∑ i ∈ Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y), S₀) =
        (Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y)).card ⋅ S₀
    := sum_constant _ _
  By card_le_type, (Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y)).card ≤ Fintype.card K
    := card_le_type _
  Hence (Finset.univ.filter (fun i ↦ orBits (flip y {i}) ≠ orBits y)).card ⋅ S₀ ≤ Fintype.card K ⋅ S₀
    := Nat.mul_le_mul_right _ this
  Hence sensitivityAt (orCopies f) x ≤ Fintype.card K ⋅ S₀, as desired
    := by omega

Lemma sensitivityAt_orCopies_one
  Let f : (I → Bool) → Bool.
  Let S₁ ∈ ℕ.
  Suppose ∀ x, f x = true → sensitivityAt f x ≤ S₁.
  Let x : K × I → Bool.
  Suppose orCopies f x = true.
  Then sensitivityAt (orCopies f) x ≤ S₁.
Proof
  Define y = fun k ↦ f (fun a ↦ x (k, a))
  Choose i ∈ K such that y i = true
    := (orBits_eq_true y).mp ‹orCopies f x = true›
  We consider the cases of ∃ j, j ≠ i ∧ y j = true
  Case ∃ j, j ≠ i ∧ y j = true
    By sensitivityAt_orCopies_two, sensitivityAt (orCopies f) x = 0
      := sensitivityAt_orCopies_two (f := f) (x := x)
        (i := (‹∃ j, j ≠ i ∧ y j = true›).choose) (j := i)
        (‹∃ j, j ≠ i ∧ y j = true›).choose_spec.1
        (‹∃ j, j ≠ i ∧ y j = true›).choose_spec.2 ‹y i = true›
    Then sensitivityAt (orCopies f) x ≤ S₁, as desired
      := by omega
  Case ¬ ∃ j, j ≠ i ∧ y j = true
    We claim that ∀ j, y j = true → j = i
      Let j ∈ K
      Suppose y j = true
      Suppose not
      Then ∃ j, j ≠ i ∧ y j = true, a contradiction
        := ⟨j, ‹j ≠ i›, ‹y j = true›⟩
    We claim that (Finset.univ.filter fun j ↦ orBits (flip y {j}) ≠ orBits y) ⊆ {i}
      Let j ∈ Finset.univ.filter (fun j ↦ orBits (flip y {j}) ≠ orBits y)
      We have orBits (flip y {j}) ≠ orBits y
        := ((member_filter (S := Finset.univ)
          (p := _) (x := j)).mp ‹j ∈ _›).2
      Suppose not
      We have j ≠ i
        := by rw [member_singleton] at this; exact this
      We claim that y j ≠ true
        Suppose y j = true
        Because ∀ j, y j = true → j = i, j = i
          := (‹∀ j, y j = true → j = i›) j ‹y j = true›
        This is a contradiction
      Hence y j = false
        := Bool.eq_false_iff.mpr this
      By flip_singleton_self, flip y {j} j = true
        := by rw [flip_singleton_self, this]; exact rfl
      By orBits_eq_true, orBits (flip y {j}) = true
        := (orBits_eq_true _).mpr ⟨j, this⟩
      By orBits_eq_true, orBits y = true
        := (orBits_eq_true y).mpr ⟨i, ‹y i = true›⟩
      Then orBits (flip y {j}) = orBits y, a contradiction
        := by rw [‹orBits (flip y {j}) = true›, this]
    By sensitivityAt_compose, sensitivityAt (orCopies f) x =
        ∑ j ∈ Finset.univ.filter (fun j ↦ orBits (flip y {j}) ≠ orBits y), sensitivityAt f (fun a ↦ x (j, a))
      := sensitivityAt_compose orBits f x
    By sum_subset_naturals,
        (∑ j ∈ Finset.univ.filter (fun j ↦ orBits (flip y {j}) ≠ orBits y), sensitivityAt f (fun a ↦ x (j, a))) ≤
          ∑ j ∈ ({i} : Finset K), sensitivityAt f (fun a ↦ x (j, a))
      := sum_subset_naturals (f := (fun j : K ↦ sensitivityAt f (fun a ↦ x (j, a)))) (‹(Finset.univ.filter fun j ↦ orBits (flip y {j}) ≠ orBits y) ⊆ {i}›)
    By sum_singleton, sensitivityAt (orCopies f) x ≤ sensitivityAt f (fun a ↦ x (i, a))
      := by rw [(‹sensitivityAt (orCopies f) x =
        ∑ j ∈ Finset.univ.filter (fun j ↦ orBits (flip y {j}) ≠ orBits y), sensitivityAt f (fun a ↦ x (j, a))›)]; simp only [sum_singleton] at this; exact this
    We have sensitivityAt f (fun a ↦ x (i, a)) ≤ S₁
      := ‹∀ x, f x = true → sensitivityAt f x ≤ S₁› _ ‹y i = true›
    Then sensitivityAt (orCopies f) x ≤ S₁, as desired
      := by omega

Lemma sensitivity_orCopies_le
  Let f : (I → Bool) → Bool.
  Let S₀, S₁ ∈ ℕ.
  Suppose ∀ x, f x = false → sensitivityAt f x ≤ S₀.
  Suppose ∀ x, f x = true → sensitivityAt f x ≤ S₁.
  Then sensitivity (orCopies (K := K) f) ≤ max (Fintype.card K ⋅ S₀) S₁.
Proof
  We claim that ∀ x, sensitivityAt (orCopies (K := K) f) x ≤ max (Fintype.card K ⋅ S₀) S₁
    Let x : K × I → Bool
    We consider the cases of orCopies (K := K) f x
    Case false
      By sensitivityAt_orCopies_zero, sensitivityAt (orCopies f) x ≤ Fintype.card K ⋅ S₀
        := sensitivityAt_orCopies_zero (f := f) (S₀ := S₀) (x := x) ‹∀ x, f x = false → sensitivityAt f x ≤ S₀› ‹orCopies (K := K) f x = false›
      Then sensitivityAt (orCopies f) x ≤ max (Fintype.card K ⋅ S₀) S₁, as desired
        := by omega
    Case true
      By sensitivityAt_orCopies_one, sensitivityAt (orCopies f) x ≤ S₁
        := sensitivityAt_orCopies_one (f := f) (S₁ := S₁) (x := x) ‹∀ x, f x = true → sensitivityAt f x ≤ S₁› ‹orCopies (K := K) f x = true›
      Then sensitivityAt (orCopies f) x ≤ max (Fintype.card K ⋅ S₀) S₁, as desired
        := by omega
  By sensitivity_le, sensitivity (orCopies (K := K) f) ≤ max (Fintype.card K ⋅ S₀) S₁, as desired
    := sensitivity_le (f := orCopies (K := K) f) this

Lemma card_le_blockSensitivityAt_orBits_zero
  Fintype.card K ≤ blockSensitivityAt (orBits (K := K)) (fun _ ↦ false).
Proof
  We claim that ∀ k : K, ({k} : Finset K) is nonempty
    Let k ∈ K
    By singleton_nonempty, ({k} : Finset K) is nonempty, as desired
      := singleton_nonempty k
  We claim that Pairwise fun k l : K ↦ Disjoint ({k} : Finset K) {l}
    Let k, l ∈ K
    Suppose k ≠ l
    By disjoint_singletons, Disjoint ({k} : Finset K) {l}, as desired
      := disjoint_singletons ‹k ≠ l›
  We claim that ∀ k : K, orBits (flip (fun _ ↦ false) {k}) ≠ orBits (K := K) (fun _ : K ↦ false)
    Let k ∈ K
    By flip_singleton_self, flip (fun _ : K ↦ false) {k} k = true
      := flip_singleton_self (fun _ : K ↦ false) k
    By orBits_eq_true, orBits (flip (fun _ : K ↦ false) {k}) = true
      := (orBits_eq_true _).mpr ⟨k, this⟩
    By orBits_zero, orBits (flip (fun _ ↦ false) {k}) ≠ orBits (K := K) (fun _ : K ↦ false), as desired
      := by rw [this, orBits_zero]; decide
  By le_blockSensitivityAt_of_family,
      Fintype.card K ≤ blockSensitivityAt (orBits (K := K)) (fun _ ↦ false), as desired
    := le_blockSensitivityAt_of_family (f := orBits) (x := fun _ ↦ false) (blocks := _) (‹∀ k : K, ({k} : Finset K).Nonempty›) (‹Pairwise fun k l : K ↦ Disjoint ({k} : Finset K) {l}›) this

Lemma blockSensitivityAt_orCopies_zero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Then Fintype.card K ⋅ blockSensitivityAt f (fun _ ↦ false) ≤
        blockSensitivityAt (orCopies (K := K) f) (fun _ ↦ false).
Proof
  By card_le_blockSensitivityAt_orBits_zero,
      Fintype.card K ⋅ blockSensitivityAt f (fun _ ↦ false) ≤
        blockSensitivityAt (orBits (K := K)) (fun _ ↦ false) ⋅ blockSensitivityAt f (fun _ ↦ false)
    := Nat.mul_le_mul_right _ card_le_blockSensitivityAt_orBits_zero
  By blockSensitivityAt_compose_zero_le,
      blockSensitivityAt (orBits (K := K)) (fun _ ↦ false) ⋅ blockSensitivityAt f (fun _ ↦ false) ≤
        blockSensitivityAt (orCopies (K := K) f) (fun _ ↦ false)
    := blockSensitivityAt_compose_zero_le (g := f) orBits ‹f (fun _ ↦ false) = false›
  Then Fintype.card K ⋅ blockSensitivityAt f (fun _ ↦ false) ≤
      blockSensitivityAt (orCopies (K := K) f) (fun _ ↦ false), as desired
    := by omega

end Paper320

end

end OAI
