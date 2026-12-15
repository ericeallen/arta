-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader

import Corpus.OpenAIMath.F132Support.Basic
import ArtaReader.Almanac.Functions

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums Arta.Almanac.Functions

variable {I J : Type}

def reindex (e : I ≃ J) (f : (I → Bool) → Bool) : (J → Bool) → Bool :=
  fun x ↦ f (fun i ↦ x (e i))

Lemma flip_reindex
  Let e : I ≃ J.
  Let x : J → Bool.
  Let B : Finset I.
  Then (fun i ↦ flip x (B.map e.toEmbedding) (e i)) =
        flip (fun i ↦ x (e i)) B.
Proof
  By extensionality, it suffices to show that
      ∀ i, flip x (B.map e.toEmbedding) (e i) = flip (fun i ↦ x (e i)) B i
  Let i ∈ I
  Then flip x (B.map e.toEmbedding) (e i) = flip (fun i ↦ x (e i)) B i, as desired
    := by simp only [flip, member_map_equiv, inverse_apply]

Lemma flip_reindex_singleton
  Let e : I ≃ J.
  Let x : J → Bool.
  Let i ∈ I.
  Then (fun a ↦ flip x {e i} (e a)) = flip (fun a ↦ x (e a)) {i}.
Proof
  By flip_reindex, (fun a ↦ flip x (({i} : Finset I).map e.toEmbedding) (e a)) = flip (fun a ↦ x (e a)) {i}
    := flip_reindex e x _
  Then (fun a ↦ flip x {e i} (e a)) = flip (fun a ↦ x (e a)) {i}, as desired
    := by simp only [map_singleton, embedding_apply] at this; exact this

Lemma reindex_symm
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Then reindex e.symm (reindex e f) = f.
Proof
  By extensionality, it suffices to show that
      ∀ x, reindex e.symm (reindex e f) x = f x
  Let x : I → Bool
  Then reindex e.symm (reindex e f) x = f x, as desired
    := by simp only [reindex, inverse_apply]

section Finite
variable [Fintype I] [Fintype J]

Lemma sensitivityAt_reindex
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Let x : J → Bool.
  Then sensitivityAt (reindex e f) x = sensitivityAt f (fun i ↦ x (e i)).
Proof
  We claim that sensitivityAt f (fun i ↦ x (e i)) = sensitivityAt (reindex e f) x
    By card_equiv, it suffices to show that ∀ i,
        i ∈ Finset.univ.filter (fun i ↦
          f (flip (fun a ↦ x (e a)) {i}) ≠ f (fun a ↦ x (e a))) ↔
        e i ∈ Finset.univ.filter (fun j ↦ reindex e f (flip x {j}) ≠ reindex e f x)
      := fun this ↦ card_equiv (e := e) this
    Let i ∈ I
    By flip_reindex_singleton, reindex e f (flip x {e i}) = f (flip (fun a ↦ x (e a)) {i})
      := by unfold reindex; rw [flip_reindex_singleton e x i]
    Then i ∈ Finset.univ.filter (fun i ↦
        f (flip (fun a ↦ x (e a)) {i}) ≠ f (fun a ↦ x (e a))) ↔
        e i ∈ Finset.univ.filter (fun j ↦ reindex e f (flip x {j}) ≠ reindex e f x), as desired
      := by simp only [member_filter, member_univ, true_and]; rw [this]; exact Iff.rfl
  Then sensitivityAt (reindex e f) x = sensitivityAt f (fun i ↦ x (e i)), as desired
    := this.symm

Lemma sensitivity_reindex
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Then sensitivity (reindex e f) = sensitivity f.
Proof
  We claim that ∀ x, sensitivityAt (reindex e f) x ≤ sensitivity f
    Let x : J → Bool
    By sensitivityAt_reindex, sensitivityAt (reindex e f) x ≤ sensitivity f, as desired
      := by rw [sensitivityAt_reindex]; exact sensitivityAt_le_sensitivity f _
  By sensitivity_le, sensitivity (reindex e f) ≤ sensitivity f
    := sensitivity_le (f := reindex e f) this
  We claim that ∀ x, sensitivityAt f x ≤ sensitivity (reindex e f)
    Let x : I → Bool
    By sensitivityAt_le_sensitivity,
        sensitivityAt (reindex e f) (fun j ↦ x (e.symm j)) ≤ sensitivity (reindex e f)
      := sensitivityAt_le_sensitivity (reindex e f) _
    By sensitivityAt_reindex, sensitivityAt f x ≤ sensitivity (reindex e f), as desired
      := by rw [sensitivityAt_reindex] at this; simp only [inverse_apply] at this; exact this
  By sensitivity_le, sensitivity f ≤ sensitivity (reindex e f)
    := sensitivity_le (f := f) this
  Then sensitivity (reindex e f) = sensitivity f, as desired
    := Nat.le_antisymm ‹sensitivity (reindex e f) ≤ sensitivity f› this

Lemma blockSensitivityAt_le_reindex
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Let x : J → Bool.
  Then blockSensitivityAt f (fun i ↦ x (e i)) ≤ blockSensitivityAt (reindex e f) x.
Proof
  Define y = fun i ↦ x (e i)
  Choose blocks : Finset (Finset I) such that blocks.card = blockSensitivityAt f y ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ blocks, B is nonempty ∧ f (flip y B) ≠ f y), and call this maximum
    := exists_blockSensitivityAt_family f y
  By maximum, blocks.card = blockSensitivityAt f y
    := maximum.1
  By maximum, ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B, and call this originalDisjointness
    := maximum.2.1
  By maximum, ∀ B ∈ blocks, B is nonempty ∧ f (flip y B) ≠ f y, and call this sensitive
    := maximum.2.2
  Define mapped = fun B : blocks ↦ B.val.map e.toEmbedding
  We claim that ∀ B, (mapped B) is nonempty
    Let B : blocks
    By sensitive, B.val is nonempty
      := (sensitive B.val B.property).1
    By map_nonempty, (mapped B) is nonempty, as desired
      := map_nonempty (s := B.val) (e := e.toEmbedding) this
  We have ∀ B, (mapped B) is nonempty, and call this mappedNonempty
    := this
  We claim that Pairwise fun A B ↦ Disjoint (mapped A) (mapped B)
    Let A, B : blocks
    Suppose A ≠ B
    By subtype_values_distinct, A.val ≠ B.val
      := subtype_values_distinct ‹A ≠ B›
    By originalDisjointness, Disjoint A.val B.val
      := originalDisjointness A.val A.property B.val B.property this
    By disjoint_map_iff, Disjoint (mapped A) (mapped B), as desired
      := (disjoint_map_iff A.val B.val e.toEmbedding).mpr this
  We claim that ∀ B, reindex e f (flip x (mapped B)) ≠ reindex e f x
    Let B : blocks
    By flip_reindex, reindex e f (flip x (mapped B)) = f (flip y B.val)
      := by unfold reindex; rw [flip_reindex e x B.val]
    By sensitive, reindex e f (flip x (mapped B)) ≠ reindex e f x, as desired
      := by rw [this]; exact (sensitive B.val B.property).2
  Because Pairwise fun A B ↦ Disjoint (mapped A) (mapped B), Fintype.card blocks ≤ blockSensitivityAt (reindex e f) x
      using le_blockSensitivityAt_of_family and mappedNonempty
    := le_blockSensitivityAt_of_family (f := reindex e f) (x := x) (blocks := mapped) mappedNonempty ‹Pairwise fun A B ↦ Disjoint (mapped A) (mapped B)› this
  Because blocks.card = blockSensitivityAt f y, blockSensitivityAt f y ≤ blockSensitivityAt (reindex e f) x, as desired
    := by simp only [card_subtype, ‹blocks.card = blockSensitivityAt f y›] at this; exact this

Lemma blockSensitivityAt_reindex
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Let x : J → Bool.
  Then blockSensitivityAt (reindex e f) x = blockSensitivityAt f (fun i ↦ x (e i)).
Proof
  Define y = fun i ↦ x (e i)
  By blockSensitivityAt_le_reindex,
      blockSensitivityAt f (fun i ↦ x (e i)) ≤ blockSensitivityAt (reindex e f) x
    := blockSensitivityAt_le_reindex e f x
  By blockSensitivityAt_le_reindex,
      blockSensitivityAt (reindex e f) (fun j ↦ y (e.symm j)) ≤
        blockSensitivityAt (reindex e.symm (reindex e f)) y
    := blockSensitivityAt_le_reindex e.symm (reindex e f) y
  By reindex_symm, blockSensitivityAt (reindex e f) x ≤ blockSensitivityAt f (fun i ↦ x (e i))
    := by simp only [y, apply_inverse, reindex_symm] at this; exact this
  Because blockSensitivityAt f (fun i ↦ x (e i)) ≤ blockSensitivityAt (reindex e f) x, blockSensitivityAt (reindex e f)
      x = blockSensitivityAt f (fun i ↦ x (e i)), as desired
    := Nat.le_antisymm this ‹blockSensitivityAt f (fun i ↦ x (e i)) ≤ blockSensitivityAt (reindex e f) x›

Lemma blockSensitivity_reindex
  Let e : I ≃ J.
  Let f : (I → Bool) → Bool.
  Then blockSensitivity (reindex e f) = blockSensitivity f.
Proof
  We claim that ∀ x, blockSensitivityAt (reindex e f) x ≤ blockSensitivity f
    Let x : J → Bool
    By blockSensitivityAt_reindex, blockSensitivityAt (reindex e f) x ≤ blockSensitivity f, as desired
      := by rw [blockSensitivityAt_reindex]; exact blockSensitivityAt_le_blockSensitivity f _
  By blockSensitivity_le, blockSensitivity (reindex e f) ≤ blockSensitivity f
    := blockSensitivity_le (f := reindex e f) this
  We claim that ∀ x, blockSensitivityAt f x ≤ blockSensitivity (reindex e f)
    Let x : I → Bool
    By blockSensitivityAt_le_blockSensitivity,
        blockSensitivityAt (reindex e f) (fun j ↦ x (e.symm j)) ≤ blockSensitivity (reindex e f)
      := blockSensitivityAt_le_blockSensitivity (reindex e f) _
    By blockSensitivityAt_reindex, blockSensitivityAt f x ≤ blockSensitivity (reindex e f), as desired
      := by rw [blockSensitivityAt_reindex] at this; simp only [inverse_apply] at this; exact this
  By blockSensitivity_le, blockSensitivity f ≤ blockSensitivity (reindex e f)
    := blockSensitivity_le (f := f) this
  Then blockSensitivity (reindex e f) = blockSensitivity f, as desired
    := Nat.le_antisymm ‹blockSensitivity (reindex e f) ≤ blockSensitivity f› this

end Finite
end Paper320

end

end OAI
