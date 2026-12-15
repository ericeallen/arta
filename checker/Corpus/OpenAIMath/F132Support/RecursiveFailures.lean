-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveSets
import Corpus.OpenAIMath.F132Support.TournamentCounts
import ArtaReader.Almanac.Combinatorics

import ArtaReader

namespace OAI


attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book


noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.Combinatorics

def targetFailures {k r H : ℕ} {I : Type}
    (F : Fin (H + 1) → (I → Bool) → Bool)
    (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Finset (Fin r) :=
  Finset.univ.filter fun c ↦ F (Fin.last H) (recursiveChild x i c) = false

def gateFailures {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ T.Adj i j ∧
    F (gateIndex q) (recursiveChild x j (label i j)) = true

def targetCandidates {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ (targetFailures F x i).card = 1 ∧ gateFailures T label F q x i = ∅

def gateCandidates {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ targetFailures F x i = ∅ ∧ (gateFailures T label F q x i).card = 1

def targetWitness {k r H : ℕ} {I : Type}
    (F : Fin (H + 1) → (I → Bool) → Bool)
    (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r := by assumption) (i : Fin k) : Fin r :=
  if hi : (targetFailures F x i) is nonempty then hi.choose else ⟨0, hr⟩

def gateWitness {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (i : Fin k) : Fin k :=
  if hi : (gateFailures T label F q x i) is nonempty then hi.choose else i

Lemma targetFailures_empty_iff
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Then targetFailures F x i = ∅ ↔ ∀ c, F (Fin.last H) (recursiveChild x i c) = true.
Proof
  By filter_empty_iff, targetFailures F x i = ∅ ↔
      ∀ c, F (Fin.last H) (recursiveChild x i c) = true, as desired
    := by simp only [targetFailures, filter_empty_iff, member_univ, true_implies, Bool.ne_false_iff]

Lemma gateFailures_empty_iff
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Then gateFailures T label F q x i = ∅ ↔
        ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false.
Proof
  By filter_empty_iff, gateFailures T label F q x i = ∅ ↔
      ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false,
      as desired
    := by simp only [gateFailures, filter_empty_iff, member_univ, true_implies, not_and, ← Bool.eq_false_iff]

theorem targetFailures_singleton {k r H : ℕ} {I : Type} (T : Tournament k)
    (label : Fin k → Fin k → Fin r) (F : Fin (H + 1) → (I → Bool) → Bool)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r) (i : Fin k)
    (_ : i ∈ targetCandidates T label F q x) :
    targetFailures F x i = {targetWitness F x hr i} := by
  Because i ∈ targetCandidates T label F q x, (targetFailures F x i).card = 1, and call this oneFailure using member_filter
    := ((member_filter (S := Finset.univ) (p := _) (x := i)).mp ‹i ∈ targetCandidates T label F q x›).2.1
  By card_positive and oneFailure, (targetFailures F x i) is nonempty
    := (card_positive _).mp (by omega)
  By the definition of targetWitness, targetWitness F x (i := i) ∈ targetFailures F x i,
      since (targetFailures F x i) is nonempty
    := by simp only [targetWitness, dite_eq_left ‹(targetFailures F x i) is nonempty›]; exact ‹(targetFailures F x i).Nonempty›.choose_spec
  By singleton_of_card_one and oneFailure,
      targetFailures F x i = {targetWitness F x (i := i)}, as desired
    := singleton_of_card_one oneFailure this

Lemma gateFailures_singleton
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Suppose i ∈ gateCandidates T label F q x.
  Then gateFailures T label F q x i = {gateWitness T label F q x i}.
Proof
  By member_filter, (gateFailures T label F q x i).card = 1,
      and call this oneFailure
    := ((member_filter (S := Finset.univ) (p := _) (x := i)).mp
      ‹i ∈ gateCandidates T label F q x›).2.2
  By card_positive and oneFailure, (gateFailures T label F q x i) is nonempty
    := (card_positive _).mp (by omega)
  By the definition of gateWitness, gateWitness T label F q x i ∈ gateFailures T
      label F q x i, since (gateFailures T label F q x i) is nonempty
    := by simp only [gateWitness, dite_eq_left ‹(gateFailures T label F q x i) is nonempty›]; exact ‹(gateFailures T label F q x i).Nonempty›.choose_spec
  By singleton_of_card_one and oneFailure,
      gateFailures T label F q x i = {gateWitness T label F q x i}, as desired
    := singleton_of_card_one oneFailure this

theorem targetCandidates_forced_label {k r H : ℕ} {I : Type} (T : Tournament k)
    (A : GoodLabeling T r) (F : Fin (H + 1) → (I → Bool) → Bool) (_ : NestedFamily F)
    (q : Fin H) (x : ((Fin k × Fin r) × I) → Bool) (hr : 0 < r)
    (i j : Fin k) (_ : i ∈ targetCandidates T A.label F q x)
    (_ : j ∈ targetCandidates T A.label F q x) (_ : T.Adj i j) :
    A.label i j = targetWitness F x hr j := by
  By gateIndex_lt_last, gateIndex q < Fin.last H
    := gateIndex_lt_last q
  Hence gateIndex q ≤ Fin.last H
    := by omega
  Because i ∈ targetCandidates T A.label F q x, gateFailures T A.label F q x i = ∅ using member_filter
    := ((member_filter (S := Finset.univ) (p := _) (x := i)).mp ‹i ∈ targetCandidates T A.label F q x›).2.2
  By gateFailures_empty_iff, F (gateIndex q) (recursiveChild x j (A.label i j)) = false
    := (gateFailures_empty_iff (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i)).mp this j ‹T.Adj i j›
  Because gateIndex q ≤ Fin.last H, F (Fin.last H) (recursiveChild x j (A.label i j)) = false using NestedFamily.rejects_of_le
    := ‹NestedFamily F›.rejects_of_le ‹gateIndex q ≤ Fin.last H› this
  We have A.label i j ∈ Finset.univ ∧
      F (Fin.last H) (recursiveChild x j (A.label i j)) = false
    := ⟨member_univ _, this⟩
  By member_filter, A.label i j ∈ targetFailures F x j
    := (member_filter (S := Finset.univ) (p := _) (x := A.label i j)).mpr this
  Because j ∈ targetCandidates T A.label F q x, A.label i j ∈ ({targetWitness F x (i := j)} : Finset
      (Fin r)) using targetFailures_singleton
    := by rw [targetFailures_singleton T A.label F q x hr j ‹j ∈ targetCandidates T A.label F q x›] at this; exact this
  By member_singleton, A.label i j = targetWitness F x (i := j), as desired
    := by simp only [member_singleton] at this; exact this

Lemma targetCandidates_card
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Suppose 0 < r.
  Then (targetCandidates T A.label F q x).card < 16.
Proof
  We claim that ∀ i ∈ targetCandidates T A.label F q x,
      ∀ j ∈ targetCandidates T A.label F q x,
      T.Adj i j → A.label i j = targetWitness F x (i := j)
    Let i ∈ targetCandidates T A.label F q x
    Let j ∈ targetCandidates T A.label F q x
    Suppose T.Adj i j
    By targetCandidates_forced_label,
        A.label i j = targetWitness F x (i := j), as desired
      := targetCandidates_forced_label T A F ‹NestedFamily F› q x ‹0 < r› i j
        ‹i ∈ targetCandidates T A.label F q x›
        ‹j ∈ targetCandidates T A.label F q x› ‹T.Adj i j›
  By GoodLabeling.good_implies_card_lt_sixteen,
      (targetCandidates T A.label F q x).card < 16, as desired
    := GoodLabeling.good_implies_card_lt_sixteen (A := A)
      (I := targetCandidates T A.label F q x) (m := targetWitness F x ‹0 < r›) this

Lemma gateCandidates_neighbor
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Suppose i ∈ gateCandidates T label F q x.
  Suppose j ∈ gateCandidates T label F q x.
  Suppose T.Adj i j.
  Then j = gateWitness T label F q x i.
Proof
  By gateIndex_lt_last, gateIndex q < Fin.last H
    := gateIndex_lt_last q
  Hence gateIndex q ≤ Fin.last H
    := by omega
  By member_filter, targetFailures F x j = ∅
    := ((member_filter (S := Finset.univ) (p := _) (x := j)).mp
      ‹j ∈ gateCandidates T label F q x›).2.1
  By targetFailures_empty_iff,
      F (Fin.last H) (recursiveChild x j (label i j)) = true
    := (targetFailures_empty_iff (F := F) (x := x) (i := j)).mp this (label i j)
  Because gateIndex q ≤ Fin.last H, F (gateIndex q) (recursiveChild x j (label i j)) = true using NestedFamily.accepts_of_le
    := ‹NestedFamily F›.accepts_of_le ‹gateIndex q ≤ Fin.last H› this
  We have j ∈ Finset.univ ∧ T.Adj i j ∧
      F (gateIndex q) (recursiveChild x j (label i j)) = true
    := ⟨member_univ j, ‹T.Adj i j›, this⟩
  By member_filter, j ∈ gateFailures T label F q x i
    := (member_filter (S := Finset.univ) (p := _) (x := j)).mpr this
  By gateFailures_singleton, j ∈ ({gateWitness T label F q x i} : Finset (Fin k))
    := by rw [gateFailures_singleton (T := T) (label := label) (F := F) (q := q) (x := x) (i := i)
      ‹i ∈ gateCandidates T label F q x›] at this; exact this
  By member_singleton, j = gateWitness T label F q x i, as desired
    := by simp only [member_singleton] at this; exact this

Lemma gateCandidates_card
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Then (gateCandidates T label F q x).card ≤ 3.
Proof
  We claim that ∀ i ∈ gateCandidates T label F q x,
      ((gateCandidates T label F q x).filter (T.Adj i)).card ≤ 1
    Let i ∈ gateCandidates T label F q x
    We claim that (gateCandidates T label F q x).filter (T.Adj i) ⊆
        {gateWitness T label F q x i}
      Let j ∈ (gateCandidates T label F q x).filter (T.Adj i)
      By member_filter, j ∈ gateCandidates T label F q x ∧ T.Adj i j
        := ((member_filter (S := gateCandidates T label F q x)
          (p := T.Adj i) (x := j)).mp
          ‹j ∈ (gateCandidates T label F q x).filter (T.Adj i)›)
      Because j ∈ gateCandidates T label F q x ∧ T.Adj i j, j = gateWitness T label F q x i using gateCandidates_neighbor
        := gateCandidates_neighbor (T := T) (label := label) (F := F)
          (q := q) (x := x) (i := i) (j := j) ‹NestedFamily F›
          ‹i ∈ gateCandidates T label F q x› ‹j ∈ gateCandidates T label F q x ∧ T.Adj i j›.1 ‹j ∈ gateCandidates T label F q x ∧ T.Adj i j›.2
      By member_singleton, j ∈ ({gateWitness T label F q x i} : Finset (Fin k)), as desired
        := (member_singleton (x := j) (y := gateWitness T label F q x i)).mpr this
    By card_monotone, ((gateCandidates T label F q x).filter (T.Adj i)).card ≤
        ({gateWitness T label F q x i} : Finset (Fin k)).card
      := card_monotone this
    By finite_card_singleton,
        ((gateCandidates T label F q x).filter (T.Adj i)).card ≤ 1, as desired
      := by rw [finite_card_singleton] at this; exact this
  By Tournament.card_le_three_of_outdegree_le_one,
      (gateCandidates T label F q x).card ≤ 3, as desired
    := Tournament.card_le_three_of_outdegree_le_one (T := T)
      (I := gateCandidates T label F q x) this

end Paper320

end

end OAI
