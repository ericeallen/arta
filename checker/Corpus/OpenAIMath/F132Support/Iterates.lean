-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Composition
import Corpus.OpenAIMath.F132Support.Reindex

import ArtaReader
import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.OrderedArithmetic

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.Naturals

abbrev IterateCoord (I : Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => I × IterateCoord I m

instance iterateCoordFintype {I : Type} [Fintype I] :
    (m : ℕ) → Fintype (IterateCoord I m)
  | 0 => (inferInstance : Fintype Unit)
  | m + 1 =>
    letI : Fintype (IterateCoord I m) := iterateCoordFintype (I := I) m
    (inferInstance : Fintype (I × IterateCoord I m))

def iterateCompose {I : Type} (f : (I → Bool) → Bool) :
    (m : ℕ) → (IterateCoord I m → Bool) → Bool
  | 0 => fun x ↦ x ()
  | m + 1 => compose f (iterateCompose f m)

Lemma iterateCompose_one
  Let I be a set.
  Let f : (I → Bool) → Bool.
  Let x : IterateCoord I 1 → Bool.
  Then iterateCompose f 1 x = f (fun i ↦ x (i, ())).
Proof
  By the definition of iterateCompose, iterateCompose f 1 x = f (fun i ↦ x (i, ())), as desired
    := rfl

Lemma iterateCompose_zero
  Let I be a set.
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Let m ∈ ℕ.
  Then iterateCompose f m (fun _ ↦ false) = false.
Proof
  We use induction on m
  Case 0
    By the definition of iterateCompose, iterateCompose f 0 (fun _ ↦ false) = false, as desired
      := rfl
  Case m + 1
    By the induction hypothesis for m, iterateCompose f m (fun _ ↦ false) = false
      := ihm
    By compose_zero, iterateCompose f (m + 1) (fun _ ↦ false) = f (fun _ ↦ false)
                                                                := compose_zero (g := iterateCompose f m) f this
                                                              = false, as desired
                                                                := ‹f (fun _ ↦ false) = false›

variable {I : Type} [Fintype I]

Lemma iterateCoord_card
  Let m ∈ ℕ.
  Then Fintype.card (IterateCoord I m) = Fintype.card I ^ m.
Proof
  We use induction on m
  Case 0
    By card_unit, Fintype.card (IterateCoord I 0) = Fintype.card I ^ 0, as desired
      := card_unit
  Case m + 1
    By the induction hypothesis for m, Fintype.card (IterateCoord I m) = Fintype.card I ^ m
      := ihm
    By card_product_type, Fintype.card (IterateCoord I (m + 1)) = Fintype.card I ^ (m + 1), as desired
      := (show Fintype.card (I × IterateCoord I m) = Fintype.card I ^ (m + 1) from by
        rw [card_product_type, this, power_succ]
        exact Nat.mul_comm _ _)

Lemma sensitivity_iterateCompose_le
  Let f : (I → Bool) → Bool.
  Let m ∈ ℕ.
  Then sensitivity (iterateCompose f m) ≤ sensitivity f ^ m.
Proof
  We use induction on m
  Case 0
    We claim that ∀ x, sensitivityAt (iterateCompose f 0) x ≤ sensitivity f ^ 0
      Let x : IterateCoord I 0 → Bool
      By sensitivityAt_le_card, sensitivityAt (iterateCompose f 0) x ≤ Fintype.card (IterateCoord I 0)
        := sensitivityAt_le_card (iterateCompose f 0) x
      By card_unit, sensitivityAt (iterateCompose f 0) x ≤ sensitivity f ^ 0, as desired
        := by simp only [IterateCoord, card_unit] at this; exact this
    By sensitivity_le, sensitivity (iterateCompose f 0) ≤ sensitivity f ^ 0, as desired
      := sensitivity_le (f := iterateCompose f 0) this
  Case m + 1
    By the induction hypothesis for m, sensitivity (iterateCompose f m) ≤ sensitivity f ^ m
      := ihm
    By sensitivity_compose_le,
        sensitivity (iterateCompose f (m + 1)) ≤ sensitivity f ⋅ sensitivity (iterateCompose f m)
      := sensitivity_compose_le f (iterateCompose f m)
    Because sensitivity (iterateCompose f m) ≤ sensitivity f ^ m, sensitivity f ⋅ sensitivity (iterateCompose f m) ≤ sensitivity f ^ (m + 1)
      := by rw [power_succ]; nlinarith [Nat.mul_le_mul_left (sensitivity f) (‹sensitivity (iterateCompose f m) ≤ sensitivity f ^ m›)]
    Then sensitivity (iterateCompose f (m + 1)) ≤ sensitivity f ^ (m + 1), as desired
      := by omega

Lemma blockSensitivityAt_iterateCompose_zero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Let m ∈ ℕ.
  Then blockSensitivityAt f (fun _ ↦ false) ^ m ≤
        blockSensitivityAt (iterateCompose f m) (fun _ ↦ false).
Proof
  We use induction on m
  Case 0
    By singleton_nonempty, ∀ u : Unit, ({()} : Finset Unit) is nonempty
      := fun _ ↦ singleton_nonempty ()
    We claim that Pairwise fun u v : Unit ↦ Disjoint ({()} : Finset Unit) {()}
      Let u, v ∈ Unit
      Suppose u ≠ v
      We have u = v
        := Subsingleton.elim u v
      This is a contradiction
    We claim that ∀ u : Unit, iterateCompose f 0 (flip (fun _ ↦ false) {()}) ≠ iterateCompose f 0 (fun _ ↦ false)
      By the definition of iterateCompose,
          iterateCompose f 0 (flip (fun _ ↦ false) {()}) ≠ iterateCompose f 0 (fun _ ↦ false)
        := by simp only [iterateCompose, flip_singleton_self]; decide
      Then ∀ u : Unit,
          iterateCompose f 0 (flip (fun _ ↦ false) {()}) ≠ iterateCompose f 0 (fun _ ↦ false), as desired
        := fun _ ↦ this
    By le_blockSensitivityAt_of_family,
        Fintype.card Unit ≤ blockSensitivityAt (iterateCompose f 0) (fun _ ↦ false)
      := le_blockSensitivityAt_of_family (f := iterateCompose f 0) (x := fun _ ↦ false)
        (blocks := _) (‹∀ u : Unit, ({()} : Finset Unit).Nonempty›) (‹Pairwise fun u v : Unit ↦ Disjoint ({()} : Finset Unit) {()}›) this
    By card_unit, blockSensitivityAt f (fun _ ↦ false) ^ 0 ≤ blockSensitivityAt (iterateCompose f 0) (fun _ ↦ false), as desired
      := by simp only [card_unit] at this; exact this
  Case m + 1
    By the induction hypothesis for m, blockSensitivityAt f (fun _ ↦ false) ^ m ≤
        blockSensitivityAt (iterateCompose f m) (fun _ ↦ false)
      := ihm
    By iterateCompose_zero, iterateCompose f m (fun _ ↦ false) = false
      := iterateCompose_zero (f := f) ‹f (fun _ ↦ false) = false› m
    By blockSensitivityAt_compose_zero_le,
        blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt (iterateCompose f m) (fun _ ↦ false) ≤
          blockSensitivityAt (iterateCompose f (m + 1)) (fun _ ↦ false)
      := blockSensitivityAt_compose_zero_le (g := iterateCompose f m) f this
    Because blockSensitivityAt f (fun _ ↦ false) ^ m ≤ blockSensitivityAt (iterateCompose f m) (fun _ ↦ false), blockSensitivityAt f (fun _ ↦ false) ^ (m + 1) ≤
        blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt (iterateCompose f m) (fun _ ↦ false)
      := by rw [power_succ]; nlinarith [Nat.mul_le_mul_left (blockSensitivityAt f (fun _ ↦ false)) (‹blockSensitivityAt f (fun _ ↦ false) ^ m ≤
        blockSensitivityAt (iterateCompose f m) (fun _ ↦ false)›)]
    Then blockSensitivityAt f (fun _ ↦ false) ^ (m + 1) ≤
        blockSensitivityAt (iterateCompose f (m + 1)) (fun _ ↦ false), as desired
      := by omega

def iterateFin (f : (I → Bool) → Bool) (m : ℕ) :
    (Fin (Fintype.card I ^ m) → Bool) → Bool :=
  reindex (Fintype.equivFinOfCardEq (iterateCoord_card (I := I) m)) (iterateCompose f m)

Lemma iterateFin_zero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Let m ∈ ℕ.
  Then iterateFin f m (fun _ ↦ false) = false.
Proof
  By iterateCompose_zero, iterateFin f m (fun _ ↦ false) = false, as desired
    := iterateCompose_zero (f := f) ‹f (fun _ ↦ false) = false› m

Lemma sensitivity_iterateFin_le
  Let f : (I → Bool) → Bool.
  Let m ∈ ℕ.
  Then sensitivity (iterateFin f m) ≤ sensitivity f ^ m.
Proof
  By sensitivity_reindex, sensitivity (iterateFin f m) = sensitivity (iterateCompose f m)
    := sensitivity_reindex _ _
  By sensitivity_iterateCompose_le, sensitivity (iterateFin f m) ≤ sensitivity f ^ m, as desired
    := by rw [this]; exact sensitivity_iterateCompose_le f m

Lemma blockSensitivityAt_iterateFin_zero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Let m ∈ ℕ.
  Then blockSensitivityAt f (fun _ ↦ false) ^ m ≤
        blockSensitivityAt (iterateFin f m) (fun _ ↦ false).
Proof
  By blockSensitivityAt_reindex,
      blockSensitivityAt (iterateFin f m) (fun _ ↦ false) = blockSensitivityAt (iterateCompose f m) (fun _ ↦ false)
    := blockSensitivityAt_reindex _ _ _
  By blockSensitivityAt_iterateCompose_zero,
      blockSensitivityAt f (fun _ ↦ false) ^ m ≤ blockSensitivityAt (iterateFin f m) (fun _ ↦ false), as desired
    := by rw [this]; exact blockSensitivityAt_iterateCompose_zero (f := f) ‹f (fun _ ↦ false) = false› m

Lemma nonconstant_of_blockSensitivityAt_pos
  Let f : (I → Bool) → Bool.
  Let x : I → Bool.
  Suppose 0 < blockSensitivityAt f x.
  Then ∃ y z, f y ≠ f z.
Proof
  Choose blocks : Finset (Finset I) such that blocks.card = blockSensitivityAt f x ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)
    := exists_blockSensitivityAt_family f x
  Because blocks.card = blockSensitivityAt f x, 0 < blocks.card
    := by rw [(‹blocks.card = blockSensitivityAt f x ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)›).1]; exact ‹0 < blockSensitivityAt f x›
  By card_positive, blocks is nonempty
    := (card_positive blocks).mp this
  Choose B : Finset I such that B ∈ blocks
    := this
  Take flip x B
  Take x
  Then f (flip x B) ≠ f x, as desired
    := ((‹blocks.card = blockSensitivityAt f x ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip x B) ≠ f x)›).2.2 B ‹B ∈ blocks›).2

Lemma iterateFin_nonconstant
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Suppose 0 < blockSensitivityAt f (fun _ ↦ false).
  Let m ∈ ℕ.
  Then ∃ x y, iterateFin f m x ≠ iterateFin f m y.
Proof
  By power_positive, 0 < blockSensitivityAt f (fun _ ↦ false) ^ m
    := power_positive (n := m) ‹0 < blockSensitivityAt f (fun _ ↦ false)›
  By blockSensitivityAt_iterateFin_zero, blockSensitivityAt f (fun _ ↦ false) ^ m ≤
      blockSensitivityAt (iterateFin f m) (fun _ ↦ false)
    := blockSensitivityAt_iterateFin_zero (f := f) ‹f (fun _ ↦ false) = false› m
  Hence 0 < blockSensitivityAt (iterateFin f m) (fun _ ↦ false)
    := by omega
  By nonconstant_of_blockSensitivityAt_pos, ∃ x y, iterateFin f m x ≠ iterateFin f m y, as desired
    := nonconstant_of_blockSensitivityAt_pos (f := iterateFin f m) (x := fun _ ↦ false) this

@[junk_condition]
Lemma iterateFin_sensitivity_power_nonzero
  Let f : (I → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Suppose 0 < blockSensitivityAt f (fun _ ↦ false).
  Let m, q ∈ ℕ.
  Then (sensitivity (iterateFin f m) : ℝ) ^ q ≠ 0.
Proof
  By iterateFin_nonconstant, ∃ x y, iterateFin f m x ≠ iterateFin f m y
    := iterateFin_nonconstant (f := f) ‹f (fun _ ↦ false) = false› ‹0 < blockSensitivityAt f (fun _ ↦ false)› m
  By sensitivity_pos_of_nonconstant, 0 < sensitivity (iterateFin f m)
    := sensitivity_pos_of_nonconstant (f := iterateFin f m) this
  By Arta.Almanac.Reals.natural_positive, (0 : ℝ) < sensitivity (iterateFin f m)
    := Arta.Almanac.Reals.natural_positive this
  By Arta.Almanac.Reals.power_positive, 0 < (sensitivity (iterateFin f m) : ℝ) ^ q
    := Arta.Almanac.Reals.power_positive (n := q) this
  By Arta.Almanac.Reals.positive_nonzero, (sensitivity (iterateFin f m) : ℝ) ^ q ≠ 0, as desired
    := Arta.Almanac.Reals.positive_nonzero this

@[junk_condition]
Lemma iterateFin_sensitivity_power_nonzero_of_seed_bounds
  Let f : (I → Bool) → Bool and A, B ∈ ℕ.
  Suppose f (fun _ ↦ false) = false.
  Suppose 1 < A and A ^ 2 < B and B ≤ blockSensitivityAt f (fun _ ↦ false).
  Let m, q ∈ ℕ.
  Then (sensitivity (iterateFin f m) : ℝ) ^ q ≠ 0.
Proof
  We have 0 < blockSensitivityAt f (fun _ ↦ false)
    := by nlinarith [‹1 < A›, ‹A ^ 2 < B›, ‹B ≤ blockSensitivityAt f (fun _ ↦ false)›]
  By iterateFin_sensitivity_power_nonzero,
      (sensitivity (iterateFin f m) : ℝ) ^ q ≠ 0, as desired
    := iterateFin_sensitivity_power_nonzero (f := f) ‹f (fun _ ↦ false) = false› this m q

end Paper320

end

end OAI
