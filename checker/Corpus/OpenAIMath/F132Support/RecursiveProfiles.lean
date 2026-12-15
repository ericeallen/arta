-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader

import Corpus.OpenAIMath.F132Support.Model
import ArtaReader.Almanac.IntegerArithmetic

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

structure NestedFamily {H : ℕ} {I : Type}
    (F : Fin H → (I → Bool) → Bool) : Prop where
  accepts_of_le : ∀ {q q' : Fin H} {x}, q ≤ q' → F q' x = true → F q x = true

Lemma NestedFamily.rejects_of_le
  Let H ∈ ℕ.
  Let I be a set.
  Let F : Fin H → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q, q' : Fin H.
  Let x : I → Bool.
  Suppose q ≤ q'.
  Suppose F q x = false.
  Then F q' x = false.
Proof
  We consider the cases F q' x = false and F q' x = true
    := (Bool.eq_false_or_eq_true (F q' x)).symm
  Case F q' x = false
    Then F q' x = false, as desired
      := ‹F q' x = false›
  Case F q' x = true
    Then F q x = true, a contradiction
      := ‹NestedFamily F›.accepts_of_le ‹q ≤ q'› ‹F q' x = true›

def jointSensitivityAt {I : Type} [Fintype I]
    (f g : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦
    f (flip x {i}) ≠ f x ∧ g (flip x {i}) ≠ g x).card

def sideSensitivity {H : ℕ} {I : Type} [Fintype I]
    (F : Fin H → (I → Bool) → Bool) (b : Bool) : ℕ :=
  Finset.univ.sup fun q ↦ Finset.univ.sup fun x ↦
    if F q x = b then sensitivityAt (F q) x else 0

def jointSensitivity {H : ℕ} {I : Type} [Fintype I]
    (F : Fin H → (I → Bool) → Bool) (b : Bool) : ℕ :=
  Finset.univ.sup fun q ↦ Finset.univ.sup fun q' ↦ Finset.univ.sup fun x ↦
    if q < q' ∧ F q x = b ∧ F q' x = b then
      jointSensitivityAt (F q) (F q') x else 0

Lemma sensitivityAt_le_sideSensitivity
  Let H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let b ∈ Bool.
  Let q : Fin H.
  Let x : I → Bool.
  Suppose F q x = b.
  Then sensitivityAt (F q) x ≤ sideSensitivity F b.
Proof
  We have sensitivityAt (F q) x ≤ (if F q x = b then sensitivityAt (F q) x else 0)
    := by simp only [ite_eq_left ‹F q x = b›, Nat.le_refl]
  Hence sensitivityAt (F q) x ≤ Finset.univ.sup fun y ↦
      if F q y = b then sensitivityAt (F q) y else 0
    := le_sup_of_le (x := x) (by simp only [member_univ]) this
  Then sensitivityAt (F q) x ≤ sideSensitivity F b, as desired
    := le_sup_of_le (by simp only [member_univ]) this

Lemma sideSensitivity_le
  Let H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let b ∈ Bool.
  Let B ∈ ℕ.
  Suppose ∀ q x, F q x = b → sensitivityAt (F q) x ≤ B.
  Then sideSensitivity F b ≤ B.
Proof
  By guarded_sup_le, sideSensitivity F b ≤ B, as desired
    := sup_le (fun q _ ↦ guarded_sup_le
      (fun x _ hx ↦ ‹∀ q x, F q x = b → sensitivityAt (F q) x ≤ B› q x hx))

Lemma jointSensitivityAt_le_jointSensitivity
  Let H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let b ∈ Bool.
  Let q, q' : Fin H.
  Let x : I → Bool.
  Suppose q < q'.
  Suppose F q x = b.
  Suppose F q' x = b.
  Then jointSensitivityAt (F q) (F q') x ≤ jointSensitivity F b.
Proof
  We have q < q' ∧ F q x = b ∧ F q' x = b
    := ⟨‹q < q'›, ‹F q x = b›, ‹F q' x = b›⟩
  Because q < q' ∧ F q x = b ∧ F q' x = b, jointSensitivityAt (F q) (F q') x ≤ (if q < q' ∧ F q x =
      b ∧ F q' x = b then jointSensitivityAt (F q) (F q') x else 0)
    := by simp only [ite_eq_left ‹q < q' ∧ F q x = b ∧ F q' x = b›, Nat.le_refl]
  Hence jointSensitivityAt (F q) (F q') x ≤ Finset.univ.sup fun y ↦
      if q < q' ∧ F q y = b ∧ F q' y = b then jointSensitivityAt (F q) (F q') y else 0
    := le_sup_of_le (x := x) (by simp only [member_univ]) this
  Hence jointSensitivityAt (F q) (F q') x ≤ Finset.univ.sup fun p ↦ Finset.univ.sup fun y ↦
      if q < p ∧ F q y = b ∧ F p y = b then jointSensitivityAt (F q) (F p) y else 0
    := le_sup_of_le (by simp only [member_univ]) this
  Hence jointSensitivityAt (F q) (F q') x ≤ jointSensitivity F b, as desired
    := le_sup_of_le (by simp only [member_univ]) this

Lemma jointSensitivity_le
  Let H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin H → (I → Bool) → Bool.
  Let b ∈ Bool.
  Let B ∈ ℕ.
  Suppose ∀ q q' x, q < q' → F q x = b → F q' x = b →
        jointSensitivityAt (F q) (F q') x ≤ B.
  Then jointSensitivity F b ≤ B.
Proof
  By guarded_sup_le, jointSensitivity F b ≤ B, as desired
    := sup_le (fun q _ ↦ sup_le (fun q' _ ↦ guarded_sup_le
      (fun x _ valid ↦ ‹∀ q q' x, q < q' → F q x = b → F q' x = b →
        jointSensitivityAt (F q) (F q') x ≤ B› q q' x valid.1 valid.2.1 valid.2.2)))

Lemma jointSensitivityAt_le_left
  Let I be a set.
  Suppose Fintype I.
  Let f, g : (I → Bool) → Bool.
  Let x : I → Bool.
  Then jointSensitivityAt f g x ≤ sensitivityAt f x.
Proof
  By card_monotone, it suffices to show that
      (Finset.univ.filter fun i ↦ f (flip x {i}) ≠ f x ∧ g (flip x {i}) ≠ g x) ⊆
      (Finset.univ.filter fun i ↦ f (flip x {i}) ≠ f x)
    := card_monotone
  Let i ∈ Finset.univ.filter (fun i ↦ f (flip x {i}) ≠ f x ∧ g (flip x {i}) ≠ g x)
  We have f (flip x {i}) ≠ f x
    := ((member_filter (S := Finset.univ)
      (p := _) (x := i)).mp
      ‹i ∈ Finset.univ.filter (fun i ↦ f (flip x {i}) ≠ f x ∧ g (flip x {i}) ≠ g x)›).2.1
  We have i ∈ (Finset.univ : Finset I) ∧ f (flip x {i}) ≠ f x
    := ⟨member_univ i, this⟩
  Then i ∈ Finset.univ.filter (fun i ↦ f (flip x {i}) ≠ f x), as desired
    := (member_filter (S := Finset.univ) (p := _) (x := i)).mpr this

Lemma jointSensitivityAt_comm
  Let I be a set.
  Suppose Fintype I.
  Let f, g : (I → Bool) → Bool.
  Let x : I → Bool.
  Then jointSensitivityAt f g x = jointSensitivityAt g f x.
Proof
  By the definition of jointSensitivityAt, jointSensitivityAt f g x = jointSensitivityAt g f x, as
      desired
    := by rw [jointSensitivityAt, jointSensitivityAt, filter_ext (fun _ _ ↦ and_comm)]

Lemma jointSensitivity_one
  Let I be a set.
  Suppose Fintype I.
  Let F : Fin 1 → (I → Bool) → Bool.
  Let b ∈ Bool.
  Then jointSensitivity F b = 0.
Proof
  We claim that ∀ q q' : Fin 1, ∀ x : I → Bool, q < q' → F q x = b → F q' x = b →
      jointSensitivityAt (F q) (F q') x ≤ 0
    Let q, q' : Fin 1
    Let x : I → Bool
    Suppose q < q'
    Suppose F q x = b
    Suppose F q' x = b
    Then ¬ q < q', a contradiction
      := by omega
  By jointSensitivity_le, jointSensitivity F b ≤ 0
    := jointSensitivity_le (F := F) (b := b) (B := 0) this
  Hence jointSensitivity F b = 0, as desired
    := by omega

end Paper320

end

end OAI
