-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveRepair

import ArtaReader
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

theorem targetWitness_false {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (_ : i ∈ targetCandidates T label F q x) :
    F (Fin.last H) (recursiveChild x i (targetWitness F x hr i)) = false := by
  Because i ∈ targetCandidates T label F q x, targetWitness F x (i := i) ∈ targetFailures F x i using targetFailures_singleton
    := by rw [targetFailures_singleton T label F q x hr i ‹i ∈ targetCandidates T label F q x›]; exact (member_singleton (x := _) (y := _)).mpr rfl
  Hence F (Fin.last H) (recursiveChild x i (targetWitness F x (i := i))) = false, as desired
    := ((member_filter (S := Finset.univ) (p := _) (x := _)).mp this).2

theorem targetWitness_unique {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (_ : i ∈ targetCandidates T label F q x) (c : Fin r)
    (_ : F (Fin.last H) (recursiveChild x i c) = false) : c = targetWitness F x hr i := by
  Because F (Fin.last H) (recursiveChild x i c) = false, c ∈ (Finset.univ : Finset (Fin r)) ∧ F
      (Fin.last H) (recursiveChild x i c) = false
    := ⟨member_univ c, ‹F (Fin.last H) (recursiveChild x i c) = false›⟩
  Then c ∈ targetFailures F x i
    := (member_filter (S := Finset.univ) (p := _) (x := c)).mpr this
  Because i ∈ targetCandidates T label F q x, c = targetWitness F x (i := i), as desired using targetFailures_singleton
    := by rw [targetFailures_singleton T label F q x hr i ‹i ∈ targetCandidates T label F q x›] at this; exact (member_singleton (x := _) (y := _)).mp this

Lemma gateWitness_spec
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose i ∈ gateCandidates T label F q x.
  Then T.Adj i (gateWitness T label F q x i) ∧
        F (gateIndex q) (recursiveChild x (gateWitness T label F q x i)
          (label i (gateWitness T label F q x i))) = true.
Proof
  We have gateWitness T label F q x i ∈ gateFailures T label F q x i
    := by
      rw [gateFailures_singleton (T := T) (label := label) (F := F)
        (q := q) (x := x) (i := i) ‹i ∈ gateCandidates T label F q x›]
      exact (member_singleton (x := _) (y := _)).mpr rfl
  Then T.Adj i (gateWitness T label F q x i) ∧
      F (gateIndex q) (recursiveChild x (gateWitness T label F q x i)
        (label i (gateWitness T label F q x i))) = true, as desired
    := ((member_filter (S := Finset.univ) (p := _) (x := _)).mp this).2

Lemma gateWitness_unique
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose i ∈ gateCandidates T label F q x.
  Let j : Fin k.
  Suppose T.Adj i j.
  Suppose F (gateIndex q) (recursiveChild x j (label i j)) = true.
  Then j = gateWitness T label F q x i.
Proof
  We have j ∈ (Finset.univ : Finset (Fin k)) ∧ T.Adj i j ∧
      F (gateIndex q) (recursiveChild x j (label i j)) = true
    := ⟨member_univ j, ‹T.Adj i j›, ‹F (gateIndex q) (recursiveChild x j (label i j)) = true›⟩
  We have j ∈ gateFailures T label F q x i
    := (member_filter (S := Finset.univ) (p := _) (x := j)).mpr this
  Then j = gateWitness T label F q x i, as desired
    := by
      rw [gateFailures_singleton (T := T) (label := label) (F := F)
        (q := q) (x := x) (i := i) ‹i ∈ gateCandidates T label F q x›] at this
      exact (member_singleton (x := _) (y := _)).mp this

def gateSinks {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  (gateCandidates T label F q x).filter fun i ↦
    ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j

Lemma gateSinks_card
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Then (gateSinks T label F q x).card ≤ 1.
Proof
  We claim that ∀ i ∈ gateSinks T label F q x, ∀ j ∈ gateSinks T label F q x, i = j
    Let i ∈ gateSinks T label F q x
    Let j ∈ gateSinks T label F q x
    We have i ∈ gateCandidates T label F q x ∧ ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j
      := (member_filter (S := gateCandidates T label F q x) (p := _) (x := i)).mp
        ‹i ∈ gateSinks T label F q x›
    We have j ∈ gateCandidates T label F q x ∧ ∀ i ∈ gateCandidates T label F q x, ¬ T.Adj j i
      := (member_filter (S := gateCandidates T label F q x) (p := _) (x := j)).mp
        ‹j ∈ gateSinks T label F q x›
    Hence i = j, as desired
      := Tournament.internal_sink_unique (T := T)
        (I := gateCandidates T label F q x) (i := i) (j := j)
        ‹i ∈ gateCandidates T label F q x ∧ ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j›.1 ‹j ∈ gateCandidates T label F q x ∧ ∀ i ∈ gateCandidates T label F q x, ¬ T.Adj j i›.1 ‹i ∈ gateCandidates T label F q x ∧ ∀ j ∈ gateCandidates T label F q x, ¬ T.Adj i j›.2 ‹j ∈ gateCandidates T label F q x ∧ ∀ i ∈ gateCandidates T label F q x, ¬ T.Adj j i›.2
  Then (gateSinks T label F q x).card ≤ 1, as desired
    := card_at_most_one this

Lemma nonsink_gateWitness_mem
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose i ∈ gateCandidates T label F q x.
  Suppose i ∉ gateSinks T label F q x.
  Then gateWitness T label F q x i ∈ gateCandidates T label F q x.
Proof
  We claim that ∃ j ∈ gateCandidates T label F q x, T.Adj i j
    Suppose for a contradiction that ¬ ∃ j ∈ gateCandidates T label F q x, T.Adj i j
    Because ¬ ∃ j ∈ gateCandidates T label F q x, T.Adj i j, ∀ j ∈ gateCandidates T label F q x, ¬
        T.Adj i j
      := by simp only [not_exists, not_and] at *; assumption
    Then i ∈ gateSinks T label F q x, a contradiction
      := (member_filter (S := gateCandidates T label F q x) (p := _) (x := i)).mpr
        ⟨‹i ∈ gateCandidates T label F q x›, this⟩
  Choose j ∈ gateCandidates T label F q x such that T.Adj i j
    := this
  Because j ∈ gateCandidates T label F q x ∧ T.Adj i j, j = gateWitness T label F q x i using gateCandidates_neighbor
    := gateCandidates_neighbor (T := T) (label := label) (F := F)
      (q := q) (x := x) (i := i) (j := j) ‹NestedFamily F›
      ‹i ∈ gateCandidates T label F q x› ‹j ∈ gateCandidates T label F q x ∧ T.Adj i j›.1 ‹j ∈ gateCandidates T label F q x ∧ T.Adj i j›.2
  Hence gateWitness T label F q x i ∈ gateCandidates T label F q x, as desired
    := by rw [← ‹j = gateWitness T label F q x i›]; exact ‹j ∈ gateCandidates T label F q x ∧ T.Adj i j›.1

Lemma nonsink_gate_repair_joint
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let a ∈ I.
  Suppose i ∈ gateCandidates T label F q x.
  Suppose i ∉ gateSinks T label F q x.
  Suppose j = gateWitness T label F q x i.
  Suppose F (gateIndex q) (recursiveChild x j (label i j)) = true.
  Suppose F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false.
  Then F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠
      F (gateIndex q) (recursiveChild x j (label i j)) ∧
      F (Fin.last H) (flip (recursiveChild x j (label i j)) {a}) ≠
      F (Fin.last H) (recursiveChild x j (label i j)).
Proof
  By gateIndex_lt_last, gateIndex q < Fin.last H
    := gateIndex_lt_last q
  Hence gateIndex q ≤ Fin.last H
    := by omega
  We have j ∈ gateCandidates T label F q x
    := by
      rw [‹j = gateWitness T label F q x i›]
      exact nonsink_gateWitness_mem (T := T) (label := label) (F := F)
        (q := q) (x := x) (i := i) ‹NestedFamily F›
        ‹i ∈ gateCandidates T label F q x› ‹i ∉ gateSinks T label F q x›
  By member_filter, targetFailures F x j = ∅
    := ((member_filter (S := Finset.univ) (p := _) (x := j)).mp
      ‹j ∈ gateCandidates T label F q x›).2.1
  We have F (Fin.last H) (recursiveChild x j (label i j)) = true
    := (targetFailures_empty_iff F x j).mp this (label i j)
  Because gateIndex q ≤ Fin.last H, F (Fin.last H) (flip (recursiveChild x j (label i j)) {a}) =
      false using NestedFamily.rejects_of_le
    := NestedFamily.rejects_of_le (F := F) ‹NestedFamily F› ‹gateIndex q ≤ Fin.last H›
      ‹F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false›
  We have F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q)
      (recursiveChild x j (label i j))
    := by
      rw [‹F (gateIndex q) (recursiveChild x j (label i j)) = true›,
        ‹F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false›]
      exact Bool.false_ne_true
  Hence F (Fin.last H) (flip (recursiveChild x j (label i j)) {a}) ≠ F (Fin.last H) (recursiveChild
      x j (label i j))
    := by rw [‹F (Fin.last H) (flip (recursiveChild x j (label i j)) {a}) = false›, ‹F (Fin.last H) (recursiveChild x j (label i j)) = true›]; exact Bool.false_ne_true
  Hence F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q)
      (recursiveChild x j (label i j)) ∧ F (Fin.last H) (flip (recursiveChild x j (label i j)) {a})
      ≠ F (Fin.last H) (recursiveChild x j (label i j)), as desired
    := ⟨‹F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q) (recursiveChild x j (label i j))›, ‹F (Fin.last H) (flip (recursiveChild x j (label i j)) {a}) ≠ F (Fin.last H) (recursiveChild x j (label i j))›⟩

end Paper320

end

end OAI
