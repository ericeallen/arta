-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveProfiles
import Corpus.OpenAIMath.F132Support.Tournament

import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

def recursiveChild {k r : ℕ} {I : Type}
    (x : ((Fin k × Fin r) × I) → Bool) (j : Fin k) (c : Fin r) : I → Bool :=
  fun a ↦ x ((j, c), a)

def gateIndex {H : ℕ} (q : Fin H) : Fin (H + 1) := (Fin.rev q).castSucc

Lemma gateIndex_lt_last
  Let H ∈ ℕ.
  Let q : Fin H.
  Then gateIndex q < Fin.last H.
Proof
  By fin_reverse_lt_last, gateIndex q < Fin.last H, as desired
    := fin_reverse_lt_last q

Lemma gateIndex_antitone
  Let H ∈ ℕ.
  Let q, q' : Fin H.
  Suppose q ≤ q'.
  Then gateIndex q' ≤ gateIndex q.
Proof
  By fin_reverse_antitone, gateIndex q' ≤ gateIndex q, as desired
    := fin_reverse_antitone ‹q ≤ q'›

Lemma gateIndex_strictAnti
  Let H ∈ ℕ.
  Let q, q' : Fin H.
  Suppose q < q'.
  Then gateIndex q' < gateIndex q.
Proof
  By fin_reverse_strict, gateIndex q' < gateIndex q, as desired
    := fin_reverse_strict ‹q < q'›

def rowClause {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Bool :=
  decide ((∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
    ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false)

def recursiveFamily {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) : Bool :=
  decide (∃ i, rowClause T label F q x i = true)

Lemma rowClause_eq_true_iff
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Then rowClause T label F q x i = true ↔
        (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
        ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false.
Proof
  By the definition of rowClause, rowClause T label F q x i = true ↔ (∀ c, F (Fin.last H)
      (recursiveChild x i c) = true) ∧ ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i
      j)) = false, as desired
    := by simp only [rowClause, decide_eq_true_eq]

Lemma recursiveFamily_eq_true_iff
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Then recursiveFamily T label F q x = true ↔ ∃ i, rowClause T label F q x i = true.
Proof
  By the definition of recursiveFamily, recursiveFamily T label F q x = true ↔ ∃ i, rowClause T
      label F q x i = true, as desired
    := by simp only [recursiveFamily, decide_eq_true_eq]

Lemma recursiveFamily_eq_false_iff
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Then recursiveFamily T label F q x = false ↔ ∀ i, rowClause T label F q x i = false.
Proof
  By the definition of recursiveFamily, recursiveFamily T label F q x = false ↔ ∀ i, rowClause T
      label F q x i = false, as desired
    := by simp only [recursiveFamily, decide_eq_false_iff_not, not_exists, Bool.not_eq_true]

Lemma rowClause_nested
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q, q' : Fin H.
  Suppose q ≤ q'.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose rowClause T label F q' x i = true.
  Then rowClause T label F q x i = true.
Proof
  We have (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
      ∀ j, T.Adj i j → F (gateIndex q') (recursiveChild x j (label i j)) = false,
      and call this accepted
    := (rowClause_eq_true_iff T label F q' x i).mp ‹rowClause T label F q' x i = true›
  By accepted, we have ∀ c, F (Fin.last H) (recursiveChild x i c) = true
    := accepted.1
  We claim that ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false
    Let j : Fin k
    Suppose T.Adj i j
    By gateIndex_antitone, gateIndex q' ≤ gateIndex q
      := gateIndex_antitone ‹q ≤ q'›
    By accepted, F (gateIndex q') (recursiveChild x j (label i j)) = false
      := accepted.2 j ‹T.Adj i j›
    Hence F (gateIndex q) (recursiveChild x j (label i j)) = false, as desired
      := NestedFamily.rejects_of_le ‹NestedFamily F› ‹gateIndex q' ≤ gateIndex q› this
  Then rowClause T label F q x i = true, as desired
    := (rowClause_eq_true_iff T label F q x i).mpr ⟨‹∀ c, F (Fin.last H) (recursiveChild x i c) = true›, this⟩

Lemma recursiveFamily_nested
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Then NestedFamily (recursiveFamily T label F).
Proof
  We claim that ∀ (q q' : Fin H) (x : ((Fin k × Fin r) × I) → Bool), q ≤ q' →
      recursiveFamily T label F q' x = true → recursiveFamily T label F q x = true
    Let q, q' : Fin H
    Let x : ((Fin k × Fin r) × I) → Bool
    Suppose q ≤ q'
    Suppose recursiveFamily T label F q' x = true
    Choose i such that rowClause T label F q' x i = true
      := (recursiveFamily_eq_true_iff T label F q' x).mp ‹recursiveFamily T label F q' x = true›
    Then rowClause T label F q x i = true
      := rowClause_nested ‹NestedFamily F› ‹q ≤ q'› ‹rowClause T label F q' x i = true›
    Hence recursiveFamily T label F q x = true, as desired
      := (recursiveFamily_eq_true_iff T label F q x).mpr ⟨i, this⟩
  Then NestedFamily (recursiveFamily T label F), as desired
    := ⟨fun {_ _ _} ↦ this _ _ _⟩

Lemma recursiveFamily_zero
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose 0 < r.
  Suppose ∀ q, F q (fun _ ↦ false) = false.
  Let q : Fin H.
  Then recursiveFamily T label F q (fun _ ↦ false) = false.
Proof
  We claim that ∀ i, rowClause T label F q (fun _ ↦ false) i = false
    Let i : Fin k
    We have F (Fin.last H) (fun _ ↦ false) = false
      := ‹∀ q, F q (fun _ ↦ false) = false› (Fin.last H)
    Choose c : Fin r such that F (Fin.last H) (recursiveChild (fun _ ↦ false) i c) = false
      := ⟨⟨0, ‹0 < r›⟩, this⟩
    We consider the cases rowClause T label F q (fun _ ↦ false) i = false and
        rowClause T label F q (fun _ ↦ false) i = true
      := (Bool.eq_false_or_eq_true _).symm
    Case rowClause T label F q (fun _ ↦ false) i = false
      Then rowClause T label F q (fun _ ↦ false) i = false, as desired
        := ‹rowClause T label F q (fun _ ↦ false) i = false›
    Case rowClause T label F q (fun _ ↦ false) i = true
      By rowClause_eq_true_iff, F (Fin.last H) (recursiveChild (fun _ ↦ false) i c) = true, a
          contradiction
        := by
          rw [rowClause_eq_true_iff T label F q (fun _ ↦ false) i] at this
          exact this.1 c
  Hence recursiveFamily T label F q (fun _ ↦ false) = false, as desired
    := (recursiveFamily_eq_false_iff T label F q (fun _ ↦ false)).mpr this

Lemma recursive_coordinates_card
  Let k, r ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Then Fintype.card ((Fin k × Fin r) × I) = k ⋅ r ⋅ Fintype.card I.
Proof
  By card_product_type and card_fin, Fintype.card ((Fin k × Fin r) × I) = k ⋅ r ⋅ Fintype.card I, as
      desired
    := by rw [card_product_type, card_product_type, card_fin, card_fin]

end Paper320

end

end OAI
