-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveFailures

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book


noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums Arta.Almanac.Combinatorics

Lemma repaired_target_location
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let c, c' : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((j, c), a)}) i = true.
  Suppose F (Fin.last H) (recursiveChild x i c') = false.
  Then (i, c') = (j, c).
Proof
  Suppose for a contradiction that (i, c') ≠ (j, c)
  By rowClause_eq_true_iff,
      ∀ d, F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i d) = true
    := ((rowClause_eq_true_iff (T := T) (label := label) (F := F) (q := q) (x := _) (i := i)).mp
      ‹rowClause T label F q (flip x {((j, c), a)}) i = true›).1
  Hence F (Fin.last H) (recursiveChild (flip x {((j, c), a)}) i c') = true
    := this c'
  By recursiveChild_flip_other, F (Fin.last H) (recursiveChild x i c') = true
    := by rw [recursiveChild_flip_other (x := x) (j := j) (j' := i) (c := c) (c' := c') (a := a) ‹(i, c') ≠ (j, c)›] at this; exact this
  Then F (Fin.last H) (recursiveChild x i c') = false, a contradiction
    := ‹F (Fin.last H) (recursiveChild x i c') = false›

Lemma repaired_gate_location
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j, j' : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((j, c), a)}) i = true.
  Suppose T.Adj i j'.
  Suppose F (gateIndex q) (recursiveChild x j' (label i j')) = true.
  Then (j', label i j') = (j, c).
Proof
  Suppose for a contradiction that (j', label i j') ≠ (j, c)
  By rowClause_eq_true_iff,
      ∀ j'', T.Adj i j'' → F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j'' (label i j'')) = false
    := ((rowClause_eq_true_iff (T := T) (label := label) (F := F) (q := q) (x := _) (i := i)).mp
      ‹rowClause T label F q (flip x {((j, c), a)}) i = true›).2
  Hence F (gateIndex q) (recursiveChild (flip x {((j, c), a)}) j' (label i j')) = false
    := this j' ‹T.Adj i j'›
  By recursiveChild_flip_other,
      F (gateIndex q) (recursiveChild x j' (label i j')) = false
    := by rw [recursiveChild_flip_other (x := x) (j := j) (j' := j') (c := c) (c' := label i j') (a := a)
      ‹(j', label i j') ≠ (j, c)›] at this; exact this
  Then F (gateIndex q) (recursiveChild x j' (label i j')) = true, a contradiction
    := ‹F (gateIndex q) (recursiveChild x j' (label i j')) = true›

Lemma repaired_target_candidate
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((i, c), a)}) i = true.
  Suppose F (Fin.last H) (flip (recursiveChild x i c) {a}) ≠ F (Fin.last H) (recursiveChild x i c).
  Then i ∈ targetCandidates T label F q x ∧
      F (Fin.last H) (recursiveChild x i c) = false ∧
      F (Fin.last H) (flip (recursiveChild x i c) {a}) = true.
Proof
  By rowClause_eq_true_iff,
      ∀ d, F (Fin.last H) (recursiveChild (flip x {((i, c), a)}) i d) = true
    := ((rowClause_eq_true_iff (T := T) (label := label) (F := F) (q := q) (x := _) (i := i)).mp
      ‹rowClause T label F q (flip x {((i, c), a)}) i = true›).1
  By this and recursiveChild_flip_same,
      F (Fin.last H) (flip (recursiveChild x i c) {a}) = true,
      and call this targetOn
    := by
      rw [← recursiveChild_flip_same]
      exact this c
  We claim that F (Fin.last H) (recursiveChild x i c) ≠ true
    Suppose F (Fin.last H) (recursiveChild x i c) = true
    By targetOn, F (Fin.last H) (flip (recursiveChild x i c) {a}) =
        F (Fin.last H) (recursiveChild x i c), a contradiction
      := targetOn.trans this.symm
  Hence F (Fin.last H) (recursiveChild x i c) = false,
      and call this targetOff
    := Bool.eq_false_iff.mpr this
  We claim that ∀ c', c' ∈ targetFailures F x i ↔ c' ∈ ({c} : Finset (Fin r))
    Let c' : Fin r
    First suppose c' ∈ targetFailures F x i
      By member_filter, F (Fin.last H) (recursiveChild x i c') = false
        := ((member_filter (S := Finset.univ) (p := _) (x := c')).mp this).2
      By repaired_target_location, (i, c') = (i, c)
        := repaired_target_location (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (j := i) (c := c) (c' := c') (a := a)
          ‹rowClause T label F q (flip x {((i, c), a)}) i = true› this
      Hence c' = c
        := congrArg Prod.snd this
      By member_singleton, c' ∈ ({c} : Finset (Fin r)), as desired
        := (member_singleton (x := c') (y := c)).mpr this
    Conversely, suppose c' ∈ ({c} : Finset (Fin r))
      By member_singleton, c' = c
        := by simp only [member_singleton] at this; exact this
      Substituting c for c'
      By targetOff, c ∈ Finset.univ ∧
          F (Fin.last H) (recursiveChild x i c) = false
        := ⟨member_univ c, targetOff⟩
      By member_filter, c ∈ targetFailures F x i, as desired
        := (member_filter (S := Finset.univ) (p := _) (x := c)).mpr this
  By finset_ext, targetFailures F x i = {c}
    := finset_ext this
  We claim that ∀ j', j' ∉ gateFailures T label F q x i
    Let j' : Fin k
    Suppose j' ∈ gateFailures T label F q x i
    By member_filter,
        T.Adj i j' ∧ F (gateIndex q) (recursiveChild x j' (label i j')) = true,
        and call this failedGate
      := ((member_filter (S := Finset.univ) (p := _) (x := j')).mp this).2
    By repaired_gate_location and failedGate, (j', label i j') = (i, c)
      := repaired_gate_location (T := T) (label := label) (F := F) (q := q)
        (x := x) (i := i) (j := i) (j' := j') (c := c) (a := a)
        ‹rowClause T label F q (flip x {((i, c), a)}) i = true›
        failedGate.1 failedGate.2
    Hence j' = i
      := congrArg Prod.fst this
    By Tournament.ne_of_adj and failedGate, j' ≠ i, a contradiction
      := by exact (T.ne_of_adj failedGate.1).symm
  By empty_iff_forall_not_member, gateFailures T label F q x i = ∅
    := (empty_iff_forall_not_member _).mpr this
  Because targetFailures F x i = {c}, (targetFailures F x i).card = 1 using finite_card_singleton
    := by rw [‹targetFailures F x i = {c}›, finite_card_singleton]
  Because gateFailures T label F q x i = ∅, i ∈ Finset.univ ∧ (targetFailures F x i).card = 1 ∧
      gateFailures T label F q x i = ∅
    := ⟨member_univ i, this, ‹gateFailures T label F q x i = ∅›⟩
  By member_filter, i ∈ targetCandidates T label F q x
    := (member_filter (S := Finset.univ) (p := _) (x := i)).mpr this
  By targetOff and targetOn, the desired result holds
    := ⟨this, targetOff, targetOn⟩

Lemma repaired_gate_candidate
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let a ∈ I.
  Suppose rowClause T label F q (flip x {((j, label i j), a)}) i = true.
  Suppose T.Adj i j.
  Suppose F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠
        F (gateIndex q) (recursiveChild x j (label i j)).
  Then i ∈ gateCandidates T label F q x ∧ F (gateIndex q) (recursiveChild x j (label i j)) = true ∧
        F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false.
Proof
  By rowClause_eq_true_iff,
      ∀ j', T.Adj i j' → F (gateIndex q) (recursiveChild (flip x {((j, label i j), a)}) j' (label i j')) = false
    := ((rowClause_eq_true_iff (T := T) (label := label) (F := F) (q := q) (x := _) (i := i)).mp
      ‹rowClause T label F q (flip x {((j, label i j), a)}) i = true›).2
  By this and recursiveChild_flip_same,
      F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false,
      and call this gateOff
    := by
      rw [← recursiveChild_flip_same]
      exact this j ‹T.Adj i j›
  We claim that F (gateIndex q) (recursiveChild x j (label i j)) ≠ false
    Suppose F (gateIndex q) (recursiveChild x j (label i j)) = false
    By gateOff, F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) =
        F (gateIndex q) (recursiveChild x j (label i j)), a contradiction
      := gateOff.trans this.symm
  Hence F (gateIndex q) (recursiveChild x j (label i j)) = true,
      and call this gateOn
    := Bool.ne_false_iff.mp this
  We claim that ∀ c', c' ∉ targetFailures F x i
    Let c' : Fin r
    Suppose c' ∈ targetFailures F x i
    By member_filter, F (Fin.last H) (recursiveChild x i c') = false
      := ((member_filter (S := Finset.univ) (p := _) (x := c')).mp this).2
    By repaired_target_location, (i, c') = (j, label i j)
      := repaired_target_location (T := T) (label := label) (F := F) (q := q)
        (x := x) (i := i) (j := j) (c := label i j) (c' := c') (a := a)
        ‹rowClause T label F q (flip x {((j, label i j), a)}) i = true› this
    Hence i = j
      := congrArg Prod.fst this
    By Tournament.ne_of_adj, i ≠ j, a contradiction
      := T.ne_of_adj ‹T.Adj i j›
  By empty_iff_forall_not_member, targetFailures F x i = ∅
    := (empty_iff_forall_not_member _).mpr this
  We claim that ∀ j', j' ∈ gateFailures T label F q x i ↔ j' ∈ ({j} : Finset (Fin k))
    Let j' : Fin k
    First suppose j' ∈ gateFailures T label F q x i
      By member_filter, T.Adj i j' ∧ F (gateIndex q) (recursiveChild x j' (label i j')) = true
        := ((member_filter (S := Finset.univ) (p := _) (x := j')).mp this).2
      Because T.Adj i j' ∧ F (gateIndex q) (recursiveChild x j' (label i j')) = true, (j', label i
          j') = (j, label i j) using repaired_gate_location
        := repaired_gate_location (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (j := j) (j' := j') (c := label i j) (a := a)
          ‹rowClause T label F q (flip x {((j, label i j), a)}) i = true›
          ‹T.Adj i j' ∧ F (gateIndex q) (recursiveChild x j' (label i j')) = true›.1 ‹T.Adj i j' ∧ F (gateIndex q) (recursiveChild x j' (label i j')) = true›.2
      Hence j' = j
        := congrArg Prod.fst this
      By member_singleton, j' ∈ ({j} : Finset (Fin k)), as desired
        := (member_singleton (x := j') (y := j)).mpr this
    Conversely, suppose j' ∈ ({j} : Finset (Fin k))
      By member_singleton, j' = j
        := by simp only [member_singleton] at this; exact this
      Substituting j for j'
      By gateOn, j ∈ Finset.univ ∧ T.Adj i j ∧
          F (gateIndex q) (recursiveChild x j (label i j)) = true
        := ⟨member_univ j, ‹T.Adj i j›, gateOn⟩
      By member_filter, j ∈ gateFailures T label F q x i, as desired
        := (member_filter (S := Finset.univ) (p := _) (x := j)).mpr this
  By finset_ext, gateFailures T label F q x i = {j}
    := finset_ext this
  Because gateFailures T label F q x i = {j}, (gateFailures T label F q x i).card = 1 using finite_card_singleton
    := by rw [‹gateFailures T label F q x i = {j}›, finite_card_singleton]
  Because targetFailures F x i = ∅, i ∈ Finset.univ ∧ targetFailures F x i = ∅ ∧ (gateFailures T
      label F q x i).card = 1
    := ⟨member_univ i, ‹targetFailures F x i = ∅›, this⟩
  By member_filter, i ∈ gateCandidates T label F q x
    := (member_filter (S := Finset.univ) (p := _) (x := i)).mpr this
  By gateOn and gateOff, the desired result holds
    := ⟨this, gateOn, gateOff⟩

Lemma rowClause_repair_cases
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let c : Fin r.
  Let a ∈ I.
  Suppose rowClause T label F q x i = false.
  Suppose rowClause T label F q (flip x {((j, c), a)}) i = true.
  Then (i ∈ targetCandidates T label F q x ∧ j = i ∧
        F (Fin.last H) (recursiveChild x j c) = false ∧
        F (Fin.last H) (flip (recursiveChild x j c) {a}) = true) ∨
      (i ∈ gateCandidates T label F q x ∧ T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (recursiveChild x j c) = true ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) = false).
Proof
  We have rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i
    := by
      rw [‹rowClause T label F q x i = false›,
        ‹rowClause T label F q (flip x {((j, c), a)}) i = true›]
      exact Bool.noConfusion
  We consider the cases
      j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c) and
      T.Adj i j ∧ c = label i j ∧
        F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
          F (gateIndex q) (recursiveChild x j c)
    := rowClause_flip_change (T := T) (label := label) (F := F) (q := q)
      (x := x) (i := i) (j := j) (c := c) (a := a) this
  Case j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
      F (Fin.last H) (recursiveChild x j c), and call this targetChange
    By targetChange, j = i
      := targetChange.1
    Substituting i for j
    By repaired_target_candidate and targetChange, the desired result holds
      := Or.inl ⟨(repaired_target_candidate (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (c := c) (a := a)
          ‹rowClause T label F q (flip x {((i, c), a)}) i = true› targetChange.2).1, rfl,
        (repaired_target_candidate (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (c := c) (a := a)
          ‹rowClause T label F q (flip x {((i, c), a)}) i = true› targetChange.2).2⟩
  Case T.Adj i j ∧ c = label i j ∧
      F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
        F (gateIndex q) (recursiveChild x j c), and call this gateChange
    By gateChange, c = label i j
      := gateChange.2.1
    Substituting label i j for c
    By repaired_gate_candidate and gateChange, the desired result holds
      := Or.inr ⟨(repaired_gate_candidate (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (j := j) (a := a)
          ‹rowClause T label F q (flip x {((j, label i j), a)}) i = true›
          gateChange.1 gateChange.2.2).1, gateChange.1, rfl,
        (repaired_gate_candidate (T := T) (label := label) (F := F) (q := q)
          (x := x) (i := i) (j := j) (a := a)
          ‹rowClause T label F q (flip x {((j, label i j), a)}) i = true›
          gateChange.1 gateChange.2.2).2⟩

end Paper320

end

end OAI
