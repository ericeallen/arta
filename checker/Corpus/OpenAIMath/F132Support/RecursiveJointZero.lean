-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveZero

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

Lemma gate_repair_two_thresholds
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let q, q' : Fin H.
  Suppose q < q'.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Let i, j : Fin k.
  Let a ∈ I.
  Suppose rowClause T label F q' (flip x {((j, label i j), a)}) i = true.
  Suppose T.Adj i j.
  Suppose F (gateIndex q) (recursiveChild x j (label i j)) = true.
  Suppose F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false.
  Then F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) ≠
      F (gateIndex q') (recursiveChild x j (label i j)) ∧
      F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠
          F (gateIndex q) (recursiveChild x j (label i j)).
Proof
  By gateIndex_strictAnti, gateIndex q' < gateIndex q
    := gateIndex_strictAnti ‹q < q'›
  Because gateIndex q' < gateIndex q, gateIndex q' ≤ gateIndex q
    := by omega
  We have F (gateIndex q') (recursiveChild x j (label i j)) = true
    := ‹NestedFamily F›.accepts_of_le ‹gateIndex q' ≤ gateIndex q› ‹F (gateIndex q) (recursiveChild x j (label i j)) = true›
  By rowClause_eq_true_iff, ∀ j', T.Adj i j' →
      F (gateIndex q') (recursiveChild (flip x {((j, label i j), a)}) j' (label i j')) = false
    := ((rowClause_eq_true_iff T label F q' _ i).mp ‹rowClause T label F q' (flip x {((j, label i j), a)}) i = true›).2
  Hence F (gateIndex q') (recursiveChild (flip x {((j, label i j),
      a)}) j (label i j)) = false
    := this j ‹T.Adj i j›
  By recursiveChild_flip_same, F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) = false
    := by rw [recursiveChild_flip_same] at this; exact this
  Hence F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q')
      (recursiveChild x j (label i j))
    := by rw [‹F (gateIndex q') (recursiveChild x j (label i j)) = true›, ‹F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) = false›]; exact Bool.false_ne_true
  We have F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) ≠
      F (gateIndex q) (recursiveChild x j (label i j))
    := by rw [‹F (gateIndex q) (recursiveChild x j (label i j)) = true›, ‹F (gateIndex q) (flip (recursiveChild x j (label i j)) {a}) = false›]; exact Bool.false_ne_true
  Hence F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q')
      (recursiveChild x j (label i j)) ∧ F (gateIndex q) (flip (recursiveChild x j (label i j)) {a})
      ≠ F (gateIndex q) (recursiveChild x j (label i j)), as desired
    := ⟨‹F (gateIndex q') (flip (recursiveChild x j (label i j)) {a}) ≠ F (gateIndex q') (recursiveChild x j (label i j))›, this⟩

Lemma recursive_joint_zero_at
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Let q, q' : Fin H.
  Suppose q < q'.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Suppose recursiveFamily T A.label F q x = false.
  Suppose recursiveFamily T A.label F q' x = false.
  Then jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F
      q') x ≤
        16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true.
Proof
  Let TC = targetCandidates T A.label F q x
  Let GC = gateCandidates T A.label F q x
  Let w = gateWitness T A.label F q x
  Let U = TC.biUnion fun i ↦ childChanges F (Fin.last H) x i (targetWitness F x (i :=
      i))
  Let V = GC.biUnion fun i ↦ childJointChanges F (gateIndex q') (gateIndex q) x (w i)
      (A.label i (w i))
  We claim that (Finset.univ.filter fun p ↦
      recursiveFamily T A.label F q (flip x {p}) ≠ recursiveFamily T A.label F q x ∧
      recursiveFamily T A.label F q' (flip x {p}) ≠ recursiveFamily T A.label F q' x) ⊆
          U ∪ V, and call this covered
    Let p ∈ Finset.univ.filter (fun p ↦ recursiveFamily T A.label F q (flip x {p}) ≠
        recursiveFamily T A.label F q x ∧ recursiveFamily T A.label F q' (flip x {p}) ≠
        recursiveFamily T A.label F q' x)
    Let j = p.1.1
    Let c = p.1.2
    Let a = p.2
    By member_filter, recursiveFamily T A.label F q (flip x {((j, c), a)}) ≠
        recursiveFamily T A.label F q x ∧
        recursiveFamily T A.label F q' (flip x {((j, c), a)}) ≠ recursiveFamily T A.label F q' x
      := ((member_filter _ _).mp ‹p ∈ _›).2
    Hence recursiveFamily T A.label F q' (flip x {((j, c), a)}) ≠
        recursiveFamily T A.label F q' x
      := this.2
    Hence recursiveFamily T A.label F q' (flip x {((j, c), a)}) = true
      := by rw [‹recursiveFamily T A.label F q' x = false›] at this; exact Bool.ne_false_iff.mp this
    By recursiveFamily_eq_true_iff, choose i such that rowClause T A.label F q' (flip x
        {((j, c), a)}) i = true
      := (recursiveFamily_eq_true_iff T A.label F q' _).mp this
    We have q ≤ q'
      := by omega
    By rowClause_nested, rowClause T A.label F q (flip x {((j, c), a)}) i = true
      := rowClause_nested (T := T) (label := A.label) (F := F) ‹NestedFamily F› ‹q ≤ q'› ‹rowClause T A.label F q' (flip x {((j, c), a)}) i = true›
    By recursiveFamily_eq_false_iff, rowClause T A.label F q x i = false
      := (recursiveFamily_eq_false_iff T A.label F q x).mp ‹recursiveFamily T A.label F q x = false› i
    We consider the cases
        i ∈ TC ∧ j = i ∧ F (Fin.last H) (recursiveChild x j c) = false ∧
            F (Fin.last H) (flip (recursiveChild x j c) {a}) = true and
        i ∈ GC ∧ T.Adj i j ∧ c = A.label i j ∧ F (gateIndex q) (recursiveChild x j c) =
            true ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) =
            false using rowClause_repair_cases
      := rowClause_repair_cases (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) (j := j) (c := c) (a := a) this ‹rowClause T A.label F q (flip x {((j, c), a)}) i = true›
    Case i ∈ TC ∧ j = i ∧ F (Fin.last H) (recursiveChild x j c) = false ∧
        F (Fin.last H) (flip (recursiveChild x j c) {a}) = true, and
        call this targetRepair
      By targetRepair, F (Fin.last H) (recursiveChild x i c) = false
        := by rw [← targetRepair.2.1]; exact targetRepair.2.2.1
      By targetRepair and targetWitness_unique, c = targetWitness F x (i := i), and
          call this position
        := targetWitness_unique T A.label F q x ‹0 < r› i targetRepair.1 c this
      By targetRepair, F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
          F (Fin.last H) (recursiveChild x j c)
        := by rw [targetRepair.2.2.1, targetRepair.2.2.2]; exact Bool.noConfusion
      By targetRepair and position, p.1 = (i, targetWitness F x (i := i))
        := Prod.ext targetRepair.2.1 position
      By targetRepair and position, F (Fin.last H) (flip (recursiveChild x i
          (targetWitness F x (i := i))) {p.2}) ≠ F (Fin.last H) (recursiveChild x i
          (targetWitness F x (i := i)))
        := by rw [← position, ← targetRepair.2.1]; exact ‹F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H) (recursiveChild x j c)›
      Because p.1 = (i, targetWitness F x (i := i)), p ∈ childChanges F (Fin.last H) x i
          (targetWitness F x (i := i)) using member_childChanges
        := (member_childChanges F (Fin.last H) x i (targetWitness F x ‹0 < r› i) p).mpr ⟨‹p.1 = (i, targetWitness F x (i := i))›, this⟩
      By targetRepair, p ∈ U
        := (member_biUnion _ _ _).mpr ⟨i, targetRepair.1, this⟩
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inl this)
    Case i ∈ GC ∧ T.Adj i j ∧ c = A.label i j ∧ F (gateIndex q) (recursiveChild x j c) =
        true ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) = false, and
        call this gateRepair
      By gateRepair, F (gateIndex q) (recursiveChild x j (A.label i j)) = true ∧
          F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) = false, and
          call this values
        := by simp only [← gateRepair.2.2.1]; exact gateRepair.2.2.2
      By gateRepair, values and gateWitness_unique, j = w i, and call this chosenGate
        := gateWitness_unique (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) (j := j) gateRepair.1 gateRepair.2.1 values.1
      By gateRepair, rowClause T A.label F q' (flip x {((j, A.label i j), a)}) i = true
        := by simp only [← gateRepair.2.2.1]; exact ‹rowClause T A.label F q' (flip x {((j, c), a)}) i = true›
      By gateRepair, values and gate_repair_two_thresholds,
          F (gateIndex q') (flip (recursiveChild x j (A.label i j)) {a}) ≠
              F (gateIndex q') (recursiveChild x j (A.label i j)) ∧
          F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
              F (gateIndex q) (recursiveChild x j (A.label i j))
        := gate_repair_two_thresholds (T := T) (label := A.label) (F := F) (q := q) (q' := q') (x := x) (i := i) (j := j) (a := a) ‹NestedFamily F› ‹q < q'› this gateRepair.2.1 values.1 values.2
      By chosenGate and gateRepair, c = A.label i (w i)
        := by rw [gateRepair.2.2.1, chosenGate]
      Because c = A.label i (w i), p.1 = (w i, A.label i (w i))
        := Prod.ext chosenGate ‹c = A.label i (w i)›
      By chosenGate, F (gateIndex q') (flip (recursiveChild x (w i) (A.label i (w i)))
          {p.2}) ≠ F (gateIndex q') (recursiveChild x (w i) (A.label i (w i))) ∧
          F (gateIndex q) (flip (recursiveChild x (w i) (A.label i (w i))) {p.2}) ≠
          F (gateIndex q) (recursiveChild x (w i) (A.label i (w i)))
        := by rw [← chosenGate]; exact ‹F (gateIndex q') (flip (recursiveChild x j (A.label i j)) {a}) ≠ F (gateIndex q') (recursiveChild x j (A.label i j)) ∧ F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠ F (gateIndex q) (recursiveChild x j (A.label i j))›
      Because p.1 = (w i, A.label i (w i)), p ∈ childJointChanges F (gateIndex q') (gateIndex q) x
          (w i) (A.label i (w i)) using member_childJointChanges
        := (member_childJointChanges F (gateIndex q') (gateIndex q) x (w i) (A.label i (w i)) p).mpr ⟨‹p.1 = (w i, A.label i (w i))›, this⟩
      By gateRepair, p ∈ V
        := (member_biUnion _ _ _).mpr ⟨i, gateRepair.1, this⟩
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inr this)
  By target_change_union_bound, U.card ≤ 16 ⋅ sideSensitivity F false
    := target_change_union_bound (T := T) (A := A) (F := F) ‹NestedFamily F› ‹0 < r› q x
  We claim that ∀ i ∈ GC, (childJointChanges F (gateIndex q') (gateIndex q) x (w i) (A.label i (w
      i))).card ≤ jointSensitivity F true
    Let i ∈ GC
    By gateWitness_spec, F (gateIndex q) (recursiveChild x (w i) (A.label i (w i))) =
        true, and call this initialGate
      := (gateWitness_spec (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) ‹i ∈ GC›).2
    By gateIndex_strictAnti, gateIndex q' < gateIndex q, and call this ordered
      := gateIndex_strictAnti ‹q < q'›
    By ordered, gateIndex q' ≤ gateIndex q
      := by omega
    By initialGate, F (gateIndex q') (recursiveChild x (w i) (A.label i (w i))) = true
      := ‹NestedFamily F›.accepts_of_le ‹gateIndex q' ≤ gateIndex q› initialGate
    By initialGate, ordered and jointSensitivityAt_le_jointSensitivity,
        jointSensitivityAt (F (gateIndex q')) (F (gateIndex q)) (recursiveChild x (w i)
            (A.label i (w i))) ≤ jointSensitivity F true
      := jointSensitivityAt_le_jointSensitivity (F := F) (b := true) ordered this initialGate
    By childJointChanges_card, (childJointChanges F (gateIndex q') (gateIndex q) x (w i)
        (A.label i (w i))).card ≤ jointSensitivity F true, as desired
      := by rw [childJointChanges_card F (gateIndex q') (gateIndex q) x (w i) (A.label i (w i))]; exact this
  Because ∀ i ∈ GC, (childJointChanges F (gateIndex q') (gateIndex q) x (w i) (A.label i (w
      i))).card ≤ jointSensitivity F true, V.card ≤ GC.card ⋅ jointSensitivity F true using card_biUnion_le_mul
    := card_biUnion_le_mul (A := GC) ‹∀ i ∈ GC, (childJointChanges F (gateIndex q') (gateIndex q) x (w i) (A.label i (w i))).card ≤ jointSensitivity F true›
  By gateCandidates_card, GC.card ≤ 3
    := gateCandidates_card (T := T) (label := A.label) (F := F) ‹NestedFamily F› q x
  Hence V.card ≤ 3 ⋅ jointSensitivity F true
    := by linarith [‹V.card ≤ GC.card ⋅ jointSensitivity F true›,
      Nat.mul_le_mul_right (jointSensitivity F true) this]
  By covered and card_monotone, jointSensitivityAt (recursiveFamily T A.label F q)
      (recursiveFamily T A.label F q') x ≤ (U ∪ V).card
    := card_monotone covered
  By card_union_le, (U ∪ V).card ≤ U.card + V.card
    := card_union_le U V
  Hence jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F q') x ≤ 16 ⋅
      sideSensitivity F false + 3 ⋅ jointSensitivity F true, as desired
    := by omega

Lemma recursive_joint_zero
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Then jointSensitivity (recursiveFamily T A.label F) false ≤
        16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true.
Proof
  By jointSensitivity_le, it suffices to show that ∀ q q' x, q < q' →
      recursiveFamily T A.label F q x = false → recursiveFamily T A.label F q' x =
          false →
      jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F
          q') x ≤
        16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true
    := jointSensitivity_le (F := recursiveFamily T A.label F) (b := false)
  Let q, q' : Fin H
  Let x : ((Fin k × Fin r) × I) → Bool
  Suppose q < q'
  Suppose recursiveFamily T A.label F q x = false
  Suppose recursiveFamily T A.label F q' x = false
  By recursive_joint_zero_at, jointSensitivityAt (recursiveFamily T A.label F q)
      (recursiveFamily T A.label F q') x ≤
      16 ⋅ sideSensitivity F false + 3 ⋅ jointSensitivity F true, as desired
    := recursive_joint_zero_at (T := T) (A := A) (F := F) (q := q) (q' := q') (x := x) ‹NestedFamily F› ‹0 < r› ‹q < q'› ‹recursiveFamily T A.label F q x = false› this

end Paper320

end

end OAI
