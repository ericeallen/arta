-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveCandidates

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

Lemma target_change_union_bound
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Then ((targetCandidates T A.label F q x).biUnion fun i ↦
      childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤
          16 ⋅ sideSensitivity F false.
Proof
  Let TC = targetCandidates T A.label F q x
  We claim that ∀ i ∈ TC, (childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤
      sideSensitivity F false
    Let i ∈ TC
    By targetWitness_false, F (Fin.last H) (recursiveChild x i
        (targetWitness F x (i := i))) = false
      := targetWitness_false T A.label F q x ‹0 < r› i ‹i ∈ TC›
    By sensitivityAt_le_sideSensitivity, sensitivityAt (F (Fin.last H)) (recursiveChild
        x i (targetWitness F x (i := i))) ≤ sideSensitivity F false
      := sensitivityAt_le_sideSensitivity (F := F) (b := false) this
    By childChanges_card, (childChanges F (Fin.last H) x i (targetWitness F x (i :=
        i))).card ≤ sideSensitivity F false, as desired
      := by rw [childChanges_card F (Fin.last H) x i (targetWitness F x ‹0 < r› i)]; exact this
  Because ∀ i ∈ TC, (childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤
      sideSensitivity F false, (TC.biUnion fun i ↦ childChanges F (Fin.last H) x i (targetWitness F
      x (i := i))).card ≤ TC.card ⋅ sideSensitivity F false using card_biUnion_le_mul
    := card_biUnion_le_mul (A := TC) ‹∀ i ∈ TC, (childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤ sideSensitivity F false›
  By targetCandidates_card, TC.card < 16
    := targetCandidates_card (T := T) (A := A) (F := F) ‹NestedFamily F› q x ‹0 < r›
  Hence TC.card ≤ 16
    := Nat.le_of_lt this
  Because (TC.biUnion fun i ↦ childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤
      TC.card ⋅ sideSensitivity F false, (TC.biUnion fun i ↦ childChanges F (Fin.last H) x i
      (targetWitness F x (i := i))).card ≤ 16 ⋅ sideSensitivity F false, as desired
    := by linarith [‹(TC.biUnion fun i ↦ childChanges F (Fin.last H) x i (targetWitness F x (i := i))).card ≤ TC.card ⋅ sideSensitivity F false›, Nat.mul_le_mul_right (sideSensitivity F false) this]

Lemma recursive_sensitivity_zero_at
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Suppose recursiveFamily T A.label F q x = false.
  Then sensitivityAt (recursiveFamily T A.label F q) x ≤
        16 ⋅ sideSensitivity F false + sideSensitivity F true +
            3 ⋅ jointSensitivity F true.
Proof
  Let TC = targetCandidates T A.label F q x
  Let GC = gateCandidates T A.label F q x
  Let SC = gateSinks T A.label F q x
  Let NC = SDiff.sdiff GC SC
  Let w = gateWitness T A.label F q x
  Let U = TC.biUnion fun i ↦ childChanges F (Fin.last H) x i (targetWitness F x (i :=
      i))
  Let V = NC.biUnion fun i ↦ childJointChanges F (gateIndex q) (Fin.last H) x (w i)
      (A.label i (w i))
  Let W = SC.biUnion fun i ↦ childChanges F (gateIndex q) x (w i) (A.label i (w i))
  We claim that (Finset.univ.filter fun p ↦
      recursiveFamily T A.label F q (flip x {p}) ≠ recursiveFamily T A.label F q x) ⊆
          U ∪ (V ∪ W), and call this covered
    Let p ∈ Finset.univ.filter (fun p ↦ recursiveFamily T A.label F q (flip x {p}) ≠
        recursiveFamily T A.label F q x)
    Let j = p.1.1
    Let c = p.1.2
    Let a = p.2
    By member_filter, recursiveFamily T A.label F q (flip x {((j, c), a)}) ≠
        recursiveFamily T A.label F q x
      := ((member_filter _ _).mp ‹p ∈ _›).2
    Hence recursiveFamily T A.label F q (flip x {((j, c), a)}) = true
      := by rw [‹recursiveFamily T A.label F q x = false›] at this; exact Bool.ne_false_iff.mp this
    By recursiveFamily_eq_true_iff, choose i such that rowClause T A.label F q (flip x
        {((j, c), a)}) i = true
      := (recursiveFamily_eq_true_iff T A.label F q _).mp this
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
      Then p ∈ U ∪ (V ∪ W), as desired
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
      We consider the cases of i ∈ SC
      Case i ∈ SC
        By values, F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
            F (gateIndex q) (recursiveChild x j (A.label i j))
          := by rw [values.1, values.2]; exact Bool.false_ne_true
        By chosenGate and gateRepair, c = A.label i (w i)
          := by rw [gateRepair.2.2.1, chosenGate]
        Because c = A.label i (w i), p.1 = (w i, A.label i (w i))
          := Prod.ext chosenGate ‹c = A.label i (w i)›
        By chosenGate, F (gateIndex q) (flip (recursiveChild x (w i) (A.label i (w i)))
            {p.2}) ≠ F (gateIndex q) (recursiveChild x (w i) (A.label i (w i)))
          := by rw [← chosenGate]; exact ‹F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠ F (gateIndex q) (recursiveChild x j (A.label i j))›
        Because p.1 = (w i, A.label i (w i)), p ∈ childChanges F (gateIndex q) x (w i) (A.label i (w
            i)) using member_childChanges
          := (member_childChanges F (gateIndex q) x (w i) (A.label i (w i)) p).mpr ⟨‹p.1 = (w i, A.label i (w i))›, this⟩
        Hence p ∈ W
          := (member_biUnion _ _ _).mpr ⟨i, ‹i ∈ SC›, this⟩
        We have p ∈ U ∨ p ∈ V ∪ W
          := Or.inr ((Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inr this))
        Then p ∈ U ∪ (V ∪ W), as desired
          := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr this
      Case i ∉ SC
        By gateRepair, chosenGate, values and nonsink_gate_repair_joint,
            F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠
                F (gateIndex q) (recursiveChild x j (A.label i j)) ∧
            F (Fin.last H) (flip (recursiveChild x j (A.label i j)) {a}) ≠
                F (Fin.last H) (recursiveChild x j (A.label i j))
          := nonsink_gate_repair_joint (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) (j := j) (a := a) ‹NestedFamily F› gateRepair.1 ‹i ∉ SC› chosenGate values.1 values.2
        By chosenGate and gateRepair, c = A.label i (w i)
          := by rw [gateRepair.2.2.1, chosenGate]
        Because c = A.label i (w i), p.1 = (w i, A.label i (w i))
          := Prod.ext chosenGate ‹c = A.label i (w i)›
        By chosenGate, F (gateIndex q) (flip (recursiveChild x (w i) (A.label i (w i)))
            {p.2}) ≠ F (gateIndex q) (recursiveChild x (w i) (A.label i (w i))) ∧
            F (Fin.last H) (flip (recursiveChild x (w i) (A.label i (w i))) {p.2}) ≠
            F (Fin.last H) (recursiveChild x (w i) (A.label i (w i)))
          := by rw [← chosenGate]; exact ‹F (gateIndex q) (flip (recursiveChild x j (A.label i j)) {a}) ≠ F (gateIndex q) (recursiveChild x j (A.label i j)) ∧ F (Fin.last H) (flip (recursiveChild x j (A.label i j)) {a}) ≠ F (Fin.last H) (recursiveChild x j (A.label i j))›
        Because p.1 = (w i, A.label i (w i)), p ∈ childJointChanges F (gateIndex q) (Fin.last H) x
            (w i) (A.label i (w i)) using member_childJointChanges
          := (member_childJointChanges F (gateIndex q) (Fin.last H) x (w i) (A.label i (w i)) p).mpr ⟨‹p.1 = (w i, A.label i (w i))›, this⟩
        By gateRepair and member_sdiff, i ∈ NC
          := (member_sdiff _ _ _).mpr ⟨gateRepair.1, ‹i ∉ SC›⟩
        Because i ∈ NC, p ∈ V using member_biUnion
          := (member_biUnion _ _ _).mpr ⟨i, ‹i ∈ NC›, ‹p ∈ childJointChanges F (gateIndex q) (Fin.last H) x (w i) (A.label i (w i))›⟩
        We have p ∈ U ∨ p ∈ V ∪ W
          := Or.inr ((Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inl this))
        Then p ∈ U ∪ (V ∪ W), as desired
          := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr this
  By target_change_union_bound, U.card ≤ 16 ⋅ sideSensitivity F false, and
      call this targetBound
    := target_change_union_bound (T := T) (A := A) (F := F) ‹NestedFamily F› ‹0 < r› q x
  We claim that ∀ i ∈ NC, (childJointChanges F (gateIndex q) (Fin.last H) x (w i) (A.label i (w
      i))).card ≤ jointSensitivity F true
    Let i ∈ NC
    By member_sdiff, i ∈ GC ∧ i ∉ SC, and call this candidate
      := (member_sdiff _ _ _).mp ‹i ∈ NC›
    By candidate and nonsink_gateWitness_mem, w i ∈ GC
      := nonsink_gateWitness_mem (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) ‹NestedFamily F› candidate.1 candidate.2
    By member_filter, targetFailures F x (w i) = ∅
      := ((member_filter _ _).mp this).2.1
    By targetFailures_empty_iff, F (Fin.last H) (recursiveChild x (w i) (A.label i (w
        i))) = true
      := (targetFailures_empty_iff F x (w i)).mp this (A.label i (w i))
    By gateIndex_lt_last, gateIndex q < Fin.last H
      := gateIndex_lt_last q
    By candidate and gateWitness_spec, F (gateIndex q) (recursiveChild x (w i) (A.label
        i (w i))) = true
      := (gateWitness_spec (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) candidate.1).2
    By jointSensitivityAt_le_jointSensitivity,
        jointSensitivityAt (F (gateIndex q)) (F (Fin.last H)) (recursiveChild x (w i)
            (A.label i (w i))) ≤ jointSensitivity F true
      := jointSensitivityAt_le_jointSensitivity (F := F) (b := true) ‹gateIndex q < Fin.last H› this ‹F (Fin.last H) (recursiveChild x (w i) (A.label i (w i))) = true›
    By childJointChanges_card, (childJointChanges F (gateIndex q) (Fin.last H) x (w i)
        (A.label i (w i))).card ≤ jointSensitivity F true, as desired
      := by rw [childJointChanges_card F (gateIndex q) (Fin.last H) x (w i) (A.label i (w i))]; exact this
  Because ∀ i ∈ NC, (childJointChanges F (gateIndex q) (Fin.last H) x (w i) (A.label i (w i))).card
      ≤ jointSensitivity F true, V.card ≤ NC.card ⋅ jointSensitivity F true using card_biUnion_le_mul
    := card_biUnion_le_mul (A := NC) ‹∀ i ∈ NC, (childJointChanges F (gateIndex q) (Fin.last H) x (w i) (A.label i (w i))).card ≤ jointSensitivity F true›
  By sdiff_subset, NC ⊆ GC
    := sdiff_subset GC SC
  By card_monotone, NC.card ≤ GC.card
    := card_monotone this
  By gateCandidates_card, GC.card ≤ 3
    := gateCandidates_card (T := T) (label := A.label) (F := F) ‹NestedFamily F› q x
  Hence V.card ≤ 3 ⋅ jointSensitivity F true
    := by linarith [‹V.card ≤ NC.card ⋅ jointSensitivity F true›,
      Nat.mul_le_mul_right (jointSensitivity F true) ‹NC.card ≤ GC.card›,
      Nat.mul_le_mul_right (jointSensitivity F true) this]
  We claim that ∀ i ∈ SC, (childChanges F (gateIndex q) x (w i) (A.label i (w i))).card ≤
      sideSensitivity F true
    Let i ∈ SC
    By member_filter, i ∈ GC
      := ((member_filter _ _).mp ‹i ∈ SC›).1
    By gateWitness_spec, F (gateIndex q) (recursiveChild x (w i) (A.label i (w i))) =
        true
      := (gateWitness_spec (T := T) (label := A.label) (F := F) (q := q) (x := x) (i := i) this).2
    By sensitivityAt_le_sideSensitivity, sensitivityAt (F (gateIndex q)) (recursiveChild
        x (w i) (A.label i (w i))) ≤ sideSensitivity F true
      := sensitivityAt_le_sideSensitivity (F := F) (b := true) this
    By childChanges_card, (childChanges F (gateIndex q) x (w i) (A.label i (w i))).card
        ≤ sideSensitivity F true, as desired
      := by rw [childChanges_card F (gateIndex q) x (w i) (A.label i (w i))]; exact this
  Because ∀ i ∈ SC, (childChanges F (gateIndex q) x (w i) (A.label i (w i))).card ≤ sideSensitivity
      F true, W.card ≤ SC.card ⋅ sideSensitivity F true using card_biUnion_le_mul
    := card_biUnion_le_mul (A := SC) ‹∀ i ∈ SC, (childChanges F (gateIndex q) x (w i) (A.label i (w i))).card ≤ sideSensitivity F true›
  By gateSinks_card, SC.card ≤ 1
    := gateSinks_card T A.label F q x
  Hence W.card ≤ 1 ⋅ sideSensitivity F true
    := by linarith [‹W.card ≤ SC.card ⋅ sideSensitivity F true›,
      Nat.mul_le_mul_right (sideSensitivity F true) this]
  Hence W.card ≤ sideSensitivity F true
    := by rw [Nat.one_mul] at this; exact this
  By covered and card_monotone, sensitivityAt (recursiveFamily T A.label F q) x ≤
      (U ∪ (V ∪ W)).card
    := card_monotone covered
  By card_union_le, (U ∪ (V ∪ W)).card ≤ U.card + (V ∪ W).card
    := card_union_le U (V ∪ W)
  By card_union_le, (V ∪ W).card ≤ V.card + W.card
    := card_union_le V W
  Hence sensitivityAt (recursiveFamily T A.label F q) x ≤ U.card + (V.card + W.card)
    := by omega
  By targetBound, U.card + (V.card + W.card) ≤ 16 ⋅ sideSensitivity F false + (3 ⋅ jointSensitivity
      F true + sideSensitivity F true)
    := by linarith only [targetBound, ‹V.card ≤ 3 ⋅ jointSensitivity F true›, ‹W.card ≤ sideSensitivity F true›]
  Hence sensitivityAt (recursiveFamily T A.label F q) x ≤ 16 ⋅ sideSensitivity F false + (3 ⋅
      jointSensitivity F true + sideSensitivity F true)
    := Nat.le_trans ‹sensitivityAt (recursiveFamily T A.label F q) x ≤ U.card + (V.card + W.card)› ‹U.card + (V.card + W.card) ≤ 16 ⋅ sideSensitivity F false + (3 ⋅ jointSensitivity F true + sideSensitivity F true)›
  Hence sensitivityAt (recursiveFamily T A.label F q) x ≤
      16 ⋅ sideSensitivity F false + sideSensitivity F true +
          3 ⋅ jointSensitivity F true, as desired
    := by rw [← Nat.add_assoc, Nat.add_right_comm] at this; exact this

Lemma recursive_side_zero
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let A : GoodLabeling T r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Suppose 0 < r.
  Then sideSensitivity (recursiveFamily T A.label F) false ≤
        16 ⋅ sideSensitivity F false + sideSensitivity F true +
            3 ⋅ jointSensitivity F true.
Proof
  By sideSensitivity_le, it suffices to show that ∀ q x,
      recursiveFamily T A.label F q x = false →
      sensitivityAt (recursiveFamily T A.label F q) x ≤ 16 ⋅ sideSensitivity F false +
          sideSensitivity F true + 3 ⋅ jointSensitivity F true
    := sideSensitivity_le (F := recursiveFamily T A.label F) (b := false)
  Let q : Fin H
  Let x : ((Fin k × Fin r) × I) → Bool
  Suppose recursiveFamily T A.label F q x = false
  By recursive_sensitivity_zero_at, sensitivityAt (recursiveFamily T A.label F q) x ≤
      16 ⋅ sideSensitivity F false + sideSensitivity F true +
          3 ⋅ jointSensitivity F true, as desired
    := recursive_sensitivity_zero_at (T := T) (A := A) (F := F) (q := q) (x := x) ‹NestedFamily F› ‹0 < r› this

end Paper320

end

end OAI
