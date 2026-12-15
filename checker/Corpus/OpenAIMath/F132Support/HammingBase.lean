-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Model
import Corpus.OpenAIMath.F132Support.Basic

import ArtaReader
import ArtaReader.Almanac.Combinatorics

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.Combinatorics Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

variable {I C : Type} [Fintype I]

Lemma hammingDist_flip_self
  Let x : I → Bool.
  Let i ∈ I.
  Then hammingDist x (flip x {i}) = 1.
Proof
  We claim that ∀ j, j ∈ (Finset.univ.filter fun j ↦ x j ≠ flip x {i} j) ↔ j ∈ ({i} : Finset I)
    Let j ∈ I
    We consider the cases of j = i
    Case j = i
      Then j ∈ (Finset.univ.filter fun j ↦ x j ≠ flip x {i} j) ↔ j ∈ ({i} : Finset I), as desired
        := by
          simp only [member_filter, member_univ, true_and, member_singleton]
          simp only [‹j = i›, flip, member_singleton, ↓reduceIte, ne_eq, Bool.eq_not_self, not_false_eq_true]
    Case j ≠ i
      Then j ∈ (Finset.univ.filter fun j ↦ x j ≠ flip x {i} j) ↔ j ∈ ({i} : Finset I), as desired
        := by
          simp only [member_filter, member_univ, true_and, member_singleton]
          simp only [flip, member_singleton, ‹j ≠ i›, ↓reduceIte, ne_self_iff_false]
  By finset_ext, Finset.univ.filter fun j ↦ x j ≠ flip x {i} j = {i}
    := finset_ext this
  Hence hammingDist x (flip x {i}) = 1, as desired
    := by rw [hammingDist, this, finite_card_singleton]

Lemma hammingDist_le_flip_add_one
  Let x, z : I → Bool.
  Let i ∈ I.
  Then hammingDist x z ≤ hammingDist (flip x {i}) z + 1.
Proof
  By hamming_triangle, hammingDist x z ≤ hammingDist x (flip x {i}) + hammingDist (flip x {i}) z
    := hamming_triangle x _ z
  By hammingDist_flip_self, hammingDist x (flip x {i}) = 1
    := hammingDist_flip_self x i
  Hence hammingDist x z ≤ hammingDist (flip x {i}) z + 1, as desired
    := by omega

Lemma hammingDist_flip_le_add_one
  Let x, z : I → Bool.
  Let i ∈ I.
  Then hammingDist (flip x {i}) z ≤ hammingDist x z + 1.
Proof
  By hammingDist_le_flip_add_one, hammingDist (flip x {i}) z ≤ hammingDist (flip (flip x {i}) {i}) z + 1
    := hammingDist_le_flip_add_one _ z i
  By flip_flip, hammingDist (flip x {i}) z ≤ hammingDist x z + 1, as desired
    := by rw [flip_flip] at this; exact this

Lemma hammingDist_flip_eq_add_one
  Let x, z : I → Bool.
  Let i ∈ I.
  Suppose x i = z i.
  Then hammingDist (flip x {i}) z = hammingDist x z + 1.
Proof
  We have i ∉ Finset.univ.filter (fun j ↦ x j ≠ z j)
    := by simp only [member_filter, member_univ, true_and, ‹x i = z i›, ne_self_iff_false, not_false_eq_true]
  We claim that ∀ j, j ∈ (Finset.univ.filter fun j ↦ flip x {i} j ≠ z j) ↔ j ∈ insert i (Finset.univ.filter fun j ↦ x j ≠ z j)
    Let j ∈ I
    We consider the cases of j = i
    Case j = i
      Then j ∈ (Finset.univ.filter fun j ↦ flip x {i} j ≠ z j) ↔ j ∈ insert i (Finset.univ.filter fun j ↦ x j ≠ z j), as desired
        := by
          simp only [member_filter, member_univ, true_and, member_insert]
          simp only [‹j = i›, flip, member_singleton, ↓reduceIte, ‹x i = z i›, ne_eq, Bool.not_eq_self, not_false_eq_true, true_or]
    Case j ≠ i
      Then j ∈ (Finset.univ.filter fun j ↦ flip x {i} j ≠ z j) ↔ j ∈ insert i (Finset.univ.filter fun j ↦ x j ≠ z j), as desired
        := by
          simp only [member_filter, member_univ, true_and, member_insert]
          simp only [flip, member_singleton, ‹j ≠ i›, ↓reduceIte, false_or]
  By finset_ext, Finset.univ.filter fun j ↦ flip x {i} j ≠ z j = insert i (Finset.univ.filter fun j ↦ x j ≠ z j)
    := finset_ext this
  By finite_card_insert, hammingDist (flip x {i}) z = hammingDist x z + 1, as desired
    := by
      rw [hammingDist, this]
      exact finite_card_insert (A := Finset.univ.filter fun j ↦ x j ≠ z j)
        ‹i ∉ (Finset.univ.filter fun j ↦ x j ≠ z j)›

def ballPredicate [Fintype C] (centers : C → I → Bool) (R : ℕ)
    (x : I → Bool) : Bool :=
  decide (∃ c, hammingDist x (centers c) ≤ R)

Lemma ballPredicate_eq_true
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R ∈ ℕ.
  Let x : I → Bool.
  Then ballPredicate centers R x = true ↔ ∃ c, hammingDist x (centers c) ≤ R.
Proof
  By the definition of ballPredicate, ballPredicate centers R x = true ↔ ∃ c, hammingDist x (centers c) ≤ R, as desired
    := by simp only [ballPredicate, decide_eq_true_eq]

Lemma ballPredicate_nested
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R, S ∈ ℕ.
  Suppose R ≤ S.
  Let x : I → Bool.
  Suppose ballPredicate centers R x = true.
  Then ballPredicate centers S x = true.
Proof
  By ballPredicate_eq_true, choose c such that hammingDist x (centers c) ≤ R
    := (ballPredicate_eq_true centers R x).mp ‹ballPredicate centers R x = true›
  We have hammingDist x (centers c) ≤ S
    := by omega
  By ballPredicate_eq_true, ballPredicate centers S x = true, as desired
    := (ballPredicate_eq_true centers S x).mpr ⟨c, this⟩

Lemma ballPredicate_zero_flip
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R ∈ ℕ.
  Let x : I → Bool.
  Let i ∈ I.
  Suppose ballPredicate centers R x = false.
  Suppose ballPredicate centers R (flip x {i}) = true.
  Then ∃ c, hammingDist x (centers c) = R + 1 ∧ x i ≠ centers c i.
Proof
  By ballPredicate_eq_true, choose c such that hammingDist (flip x {i}) (centers c) ≤ R
    := (ballPredicate_eq_true centers R _).mp ‹ballPredicate centers R (flip x {i}) = true›
  We claim that ¬ hammingDist x (centers c) ≤ R
    Suppose hammingDist x (centers c) ≤ R
    By ballPredicate_eq_true, ballPredicate centers R x = true
      := (ballPredicate_eq_true centers R x).mpr ⟨c, this⟩
    This is a contradiction
  By hammingDist_le_flip_add_one, hammingDist x (centers c) ≤ hammingDist (flip x {i}) (centers c) + 1
    := hammingDist_le_flip_add_one x (centers c) i
  Hence hammingDist x (centers c) = R + 1
    := by omega
  We claim that x i ≠ centers c i
    Suppose x i = centers c i
    By hammingDist_flip_eq_add_one, hammingDist (flip x {i}) (centers c) = hammingDist x (centers c) + 1
      := hammingDist_flip_eq_add_one (x := x) (z := centers c) (i := i) ‹x i = centers c i›
    Hence ¬ (hammingDist (flip x {i}) (centers c) ≤ R), a contradiction
      := by omega
  Then ∃ c, hammingDist x (centers c) = R + 1 ∧ x i ≠ centers c i, as desired
    := ⟨c, ‹hammingDist x (centers c) = R + 1›, this⟩

Lemma near_center_unique
  Let centers : C → I → Bool.
  Let R ∈ ℕ.
  Suppose ∀ a b, a ≠ b → 2 ⋅ (R + 1) < hammingDist (centers a) (centers b).
  Let x : I → Bool.
  Let a, b ∈ C.
  Suppose hammingDist x (centers a) ≤ R + 1.
  Suppose hammingDist x (centers b) ≤ R + 1.
  Then a = b.
Proof
  By hamming_triangle, hammingDist (centers a) (centers b) ≤ hammingDist (centers a) x + hammingDist x (centers b)
    := hamming_triangle (centers a) x (centers b)
  By hamming_commutative, hammingDist (centers a) x = hammingDist x (centers a)
    := hamming_commutative (centers a) x
  Hence hammingDist (centers a) (centers b) ≤ 2 ⋅ (R + 1)
    := by omega
  Suppose for a contradiction that a ≠ b
  We have 2 ⋅ (R + 1) < hammingDist (centers a) (centers b)
    := ‹∀ a b, a ≠ b → 2 ⋅ (R + 1) < hammingDist (centers a) (centers b)› a b this
  Hence ¬ (hammingDist (centers a) (centers b) ≤ 2 ⋅ (R + 1)), a contradiction
    := by omega

Lemma ballPredicate_sensitivityAt_zero_le
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R ∈ ℕ.
  Suppose ∀ a b, a ≠ b → 2 ⋅ (R + 1) < hammingDist (centers a) (centers b).
  Let x : I → Bool.
  Suppose ballPredicate centers R x = false.
  Then sensitivityAt (ballPredicate centers R) x ≤ R + 1.
Proof
  Let sensitive = fun i ↦ ballPredicate centers R (flip x {i}) ≠ ballPredicate centers R x
  Let A = Finset.univ.filter sensitive
  We have sensitivityAt (ballPredicate centers R) x = A.card
    := rfl
  We consider the cases A = ∅ and A is nonempty
    := finite_empty_or_nonempty A
  Case A = ∅
    Then sensitivityAt (ballPredicate centers R) x ≤ R + 1, as desired
      := by rw [‹sensitivityAt (ballPredicate centers R) x = A.card›, this, card_empty]; exact Nat.zero_le _
  Case A is nonempty
    Choose i ∈ I such that i ∈ A
      := this
    By member_filter, ballPredicate centers R (flip x {i}) ≠ ballPredicate centers R x
      := ((member_filter (p := sensitive) Finset.univ i).mp ‹i ∈ A›).2
    Hence ballPredicate centers R (flip x {i}) = true
      := by rw [‹ballPredicate centers R x = false›] at this; exact Bool.ne_false_iff.mp this
    By ballPredicate_zero_flip, choose c such that hammingDist x (centers c) = R + 1 ∧ x i ≠ centers c i
      := ballPredicate_zero_flip (centers := centers) (R := R) (x := x) (i := i) ‹ballPredicate centers R x = false› this
    We claim that A ⊆ Finset.univ.filter (fun j ↦ x j ≠ centers c j)
      Let j ∈ A
      By member_filter, ballPredicate centers R (flip x {j}) ≠ ballPredicate centers R x
        := ((member_filter (p := sensitive) Finset.univ j).mp ‹j ∈ A›).2
      Hence ballPredicate centers R (flip x {j}) = true
        := by rw [‹ballPredicate centers R x = false›] at this; exact Bool.ne_false_iff.mp this
      By ballPredicate_zero_flip, choose c' such that hammingDist x (centers c') = R + 1 ∧ x j ≠ centers c' j
        := ballPredicate_zero_flip (centers := centers) (R := R) (x := x) (i := j) ‹ballPredicate centers R x = false› this
      By near_center_unique, c' = c
        := near_center_unique (centers := centers) (R := R)
          ‹∀ a b, a ≠ b → 2 ⋅ (R + 1) < hammingDist (centers a) (centers b)›
          (x := x) (a := c') (b := c) (by omega) (by omega)
      Hence x j ≠ centers c j
        := by rw [← this]; exact ‹hammingDist x (centers c') = R + 1 ∧ x j ≠ centers c' j›.2
      Then j ∈ Finset.univ.filter (fun j ↦ x j ≠ centers c j), as desired
        := by simp only [member_filter, member_univ, true_and]; exact this
    By card_monotone, A.card ≤ (Finset.univ.filter fun j ↦ x j ≠ centers c j).card
      := card_monotone this
    We have (Finset.univ.filter fun j ↦ x j ≠ centers c j).card = R + 1
      := ‹hammingDist x (centers c) = R + 1 ∧ x i ≠ centers c i›.1
    Hence sensitivityAt (ballPredicate centers R) x ≤ R + 1, as desired
      := by omega

Lemma ballPredicate_no_joint_zero
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R, S ∈ ℕ.
  Suppose R < S.
  Let x : I → Bool.
  Let i ∈ I.
  Suppose ballPredicate centers S x = false.
  Then ballPredicate centers R (flip x {i}) ≠ true.
Proof
  Suppose ballPredicate centers R (flip x {i}) = true
  By ballPredicate_eq_true, choose c such that hammingDist (flip x {i}) (centers c) ≤ R
    := (ballPredicate_eq_true centers R _).mp ‹ballPredicate centers R (flip x {i}) = true›
  By hammingDist_le_flip_add_one, hammingDist x (centers c) ≤ hammingDist (flip x {i}) (centers c) + 1
    := hammingDist_le_flip_add_one x (centers c) i
  Hence hammingDist x (centers c) ≤ S
    := by omega
  By ballPredicate_eq_true, ballPredicate centers S x = true
    := (ballPredicate_eq_true centers S x).mpr ⟨c, this⟩
  Because ballPredicate centers S x = false, ballPredicate centers S x ≠ true, a contradiction
    := by rw [‹ballPredicate centers S x = false›]; exact Bool.false_ne_true

Lemma ballPredicate_no_joint_one
  Suppose Fintype C.
  Let centers : C → I → Bool.
  Let R, S ∈ ℕ.
  Suppose R < S.
  Let x : I → Bool.
  Let i ∈ I.
  Suppose ballPredicate centers R x = true.
  Then ballPredicate centers S (flip x {i}) ≠ false.
Proof
  Suppose ballPredicate centers S (flip x {i}) = false
  By ballPredicate_eq_true, choose c such that hammingDist x (centers c) ≤ R
    := (ballPredicate_eq_true centers R x).mp ‹ballPredicate centers R x = true›
  By hammingDist_flip_le_add_one, hammingDist (flip x {i}) (centers c) ≤ hammingDist x (centers c) + 1
    := hammingDist_flip_le_add_one x (centers c) i
  Hence hammingDist (flip x {i}) (centers c) ≤ S
    := by omega
  By ballPredicate_eq_true, ballPredicate centers S (flip x {i}) = true
    := (ballPredicate_eq_true centers S _).mpr ⟨c, this⟩
  Because ballPredicate centers S (flip x {i}) = false, ballPredicate centers S (flip x {i}) ≠ true, a contradiction
    := by rw [‹ballPredicate centers S (flip x {i}) = false›]; exact Bool.false_ne_true

def nearestDistance [Fintype C] [Nonempty C] (centers : C → I → Bool)
    (x : I → Bool) : ℕ :=
  Finset.univ.inf' univ_nonempty (fun c ↦ hammingDist x (centers c))

Lemma ballPredicate_eq_nearestDistance
  Suppose Fintype C.
  Suppose Nonempty C.
  Let centers : C → I → Bool.
  Let R ∈ ℕ.
  Let x : I → Bool.
  Then ballPredicate centers R x = decide (nearestDistance centers x ≤ R).
Proof
  By finite_minimum_le_iff, nearestDistance centers x ≤ R ↔ ∃ c, hammingDist x (centers c) ≤ R
    := finite_minimum_le_iff (fun c ↦ hammingDist x (centers c)) R
  Hence ballPredicate centers R x = decide (nearestDistance centers x ≤ R), as desired
    := by simp only [ballPredicate, this]

Lemma nearestDistance_le_flip_add_one
  Suppose Fintype C.
  Suppose Nonempty C.
  Let centers : C → I → Bool.
  Let x : I → Bool.
  Let i ∈ I.
  Then nearestDistance centers x ≤ nearestDistance centers (flip x {i}) + 1.
Proof
  By finite_minimum_attained, choose c such that
    hammingDist (flip x {i}) (centers c) = nearestDistance centers (flip x {i})
    := finite_minimum_attained _
  By finite_minimum_le_value, nearestDistance centers x ≤ hammingDist x (centers c)
    := finite_minimum_le_value (fun c ↦ hammingDist x (centers c)) c
  By hammingDist_le_flip_add_one,
    hammingDist x (centers c) ≤ hammingDist (flip x {i}) (centers c) + 1
    := hammingDist_le_flip_add_one x (centers c) i
  Hence nearestDistance centers x ≤ nearestDistance centers (flip x {i}) + 1, as desired
    := by omega

Lemma nearestDistance_one_bit_lipschitz
  Suppose Fintype C.
  Suppose Nonempty C.
  Let centers : C → I → Bool.
  Let x : I → Bool.
  Let i ∈ I.
  Then |(nearestDistance centers x : ℤ) - (nearestDistance centers (flip x {i}) : ℤ)| ≤ 1.
Proof
  By nearestDistance_le_flip_add_one,
    nearestDistance centers x ≤ nearestDistance centers (flip x {i}) + 1
    := nearestDistance_le_flip_add_one centers x i
  By nearestDistance_le_flip_add_one,
    nearestDistance centers (flip x {i}) ≤ nearestDistance centers (flip (flip x {i}) {i}) + 1
    := nearestDistance_le_flip_add_one centers _ i
  By flip_flip, nearestDistance centers (flip x {i}) ≤ nearestDistance centers x + 1
    := by rw [flip_flip] at this; exact this
  By integer_difference_bound,
    |(nearestDistance centers x : ℤ) - (nearestDistance centers (flip x {i}) : ℤ)| ≤ 1, as desired
    := integer_difference_bound
      ‹nearestDistance centers x ≤ nearestDistance centers (flip x {i}) + 1› this

end Paper320

end

end OAI
