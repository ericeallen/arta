-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.RecursiveSets

import ArtaReader

namespace OAI

open Arta.Almanac.Sets

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.FiniteSets

Lemma recursive_sensitivity_one_at
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let o ∈ ℕ.
  Suppose ∀ i, (Finset.univ.filter (T.Adj i)).card = o.
  Let q : Fin H.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Suppose recursiveFamily T label F q x = true.
  Then sensitivityAt (recursiveFamily T label F q) x ≤
        o ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true.
Proof
  By recursiveFamily_eq_true_iff, choose i such that rowClause T label F q x i = true
    := (recursiveFamily_eq_true_iff T label F q x).mp ‹recursiveFamily T label F q x = true›
  By rowClause_eq_true_iff, (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
      ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false, and
          call this conditions
    := (rowClause_eq_true_iff T label F q x i).mp ‹rowClause T label F q x i = true›
  Let U = Finset.univ.biUnion fun c ↦ childChanges F (Fin.last H) x i c
  Let V = (Finset.univ.filter (T.Adj i)).biUnion fun j ↦ childChanges F (gateIndex q) x
      j (label i j)
  We claim that (Finset.univ.filter fun p ↦
      recursiveFamily T label F q (flip x {p}) ≠ recursiveFamily T label F q x) ⊆ U ∪ V,
          and call this covered
    Let p ∈ Finset.univ.filter (fun p ↦ recursiveFamily T label F q (flip x {p}) ≠
        recursiveFamily T label F q x)
    Let j = p.1.1
    Let c = p.1.2
    Let a = p.2
    By member_filter, recursiveFamily T label F q (flip x {((j, c), a)}) ≠
        recursiveFamily T label F q x
      := ((member_filter (p := _) Finset.univ p).mp ‹p ∈ _›).2
    Hence recursiveFamily T label F q (flip x {((j, c), a)}) = false
      := by rw [‹recursiveFamily T label F q x = true›] at this; exact Bool.eq_false_iff.mpr this
    By recursiveFamily_eq_false_iff, rowClause T label F q (flip x {((j, c), a)}) i =
        false
      := (recursiveFamily_eq_false_iff T label F q _).mp this i
    Hence rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i
      := by rw [this, ‹rowClause T label F q x i = true›]; exact Bool.false_ne_true
    We consider the cases
        j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
            F (Fin.last H) (recursiveChild x j c) and
        T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
            F (gateIndex q) (recursiveChild x j c) using rowClause_flip_change
      := rowClause_flip_change (T := T) (label := label) (F := F) (q := q) (x := x) (i := i) (j := j) (c := c) (a := a) this
    Case j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c), and call this targetChange
      By targetChange, p.1 = (i, c)
        := Prod.ext targetChange.1 rfl
      By targetChange, F (Fin.last H) (flip (recursiveChild x i c) {p.2}) ≠
          F (Fin.last H) (recursiveChild x i c)
        := by rw [← targetChange.1]; exact targetChange.2
      Because p.1 = (i, c), p ∈ childChanges F (Fin.last H) x i c using member_childChanges
        := (member_childChanges F (Fin.last H) x i c p).mpr ⟨‹p.1 = (i, c)›, this⟩
      We have ∃ c ∈ Finset.univ, p ∈ childChanges F (Fin.last H) x i c
        := ⟨c, member_univ c, this⟩
      Hence p ∈ U
        := (member_biUnion _ _ _).mpr this
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inl this)
    Case T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
        F (gateIndex q) (recursiveChild x j c)
      We have T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c)
          {a}) ≠ F (gateIndex q) (recursiveChild x j c), and call this gateChange
        := ‹T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c)›
      By gateChange, p.1 = (j, label i j)
        := Prod.ext rfl gateChange.2.1
      By gateChange, F (gateIndex q) (flip (recursiveChild x j (label i j)) {p.2}) ≠
          F (gateIndex q) (recursiveChild x j (label i j))
        := by rw [← gateChange.2.1]; exact gateChange.2.2
      Because p.1 = (j, label i j), p ∈ childChanges F (gateIndex q) x j (label i j) using member_childChanges
        := (member_childChanges F (gateIndex q) x j (label i j) p).mpr ⟨‹p.1 = (j, label i j)›, this⟩
      By gateChange, j ∈ Finset.univ ∧ T.Adj i j
        := ⟨member_univ j, gateChange.1⟩
      Because j ∈ Finset.univ ∧ T.Adj i j, ∃ j ∈ Finset.univ.filter (T.Adj i), p ∈ childChanges F
          (gateIndex q) x j (label i j)
        := ⟨j, (member_filter _ _).mpr ‹j ∈ Finset.univ ∧ T.Adj i j›,
          ‹p ∈ childChanges F (gateIndex q) x j (label i j)›⟩
      Then p ∈ V
        := (member_biUnion _ _ _).mpr this
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inr this)
  We claim that ∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true
    Let c : Fin r
    By conditions, F (Fin.last H) (recursiveChild x i c) = true
      := conditions.1 c
    By sensitivityAt_le_sideSensitivity, sensitivityAt (F (Fin.last H)) (recursiveChild
        x i c) ≤ sideSensitivity F true
      := sensitivityAt_le_sideSensitivity (F := F) (b := true) this
    By childChanges_card, (childChanges F (Fin.last H) x i c).card ≤
        sideSensitivity F true, as desired
      := by rw [childChanges_card F (Fin.last H) x i c]; exact this
  Because ∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true, U.card ≤
      (Finset.univ : Finset (Fin r)).card ⋅ sideSensitivity F true using card_biUnion_le_mul
    := card_biUnion_le_mul (A := Finset.univ) (fun c _ ↦ ‹∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true› c)
  By card_univ_fin, U.card ≤ r ⋅ sideSensitivity F true
    := by rw [card_univ_fin] at this; exact this
  We claim that ∀ j ∈ Finset.univ.filter (T.Adj i), (childChanges F (gateIndex q) x j (label i
      j)).card ≤ sideSensitivity F false
    Let j ∈ Finset.univ.filter (T.Adj i)
    By member_filter, T.Adj i j
      := ((member_filter _ _).mp ‹j ∈ Finset.univ.filter (T.Adj i)›).2
    By conditions, F (gateIndex q) (recursiveChild x j (label i j)) = false
      := conditions.2 j this
    By sensitivityAt_le_sideSensitivity, sensitivityAt (F (gateIndex q)) (recursiveChild
        x j (label i j)) ≤ sideSensitivity F false
      := sensitivityAt_le_sideSensitivity (F := F) (b := false) this
    By childChanges_card, (childChanges F (gateIndex q) x j (label i j)).card ≤
        sideSensitivity F false, as desired
      := by rw [childChanges_card F (gateIndex q) x j (label i j)]; exact this
  Because ∀ j ∈ Finset.univ.filter (T.Adj i), (childChanges F (gateIndex q) x j (label i j)).card ≤
      sideSensitivity F false, V.card ≤ (Finset.univ.filter (T.Adj i)).card ⋅ sideSensitivity F
      false using card_biUnion_le_mul
    := card_biUnion_le_mul (A := Finset.univ.filter (T.Adj i)) ‹∀ j ∈ Finset.univ.filter (T.Adj i), (childChanges F (gateIndex q) x j (label i j)).card ≤ sideSensitivity F false›
  Hence V.card ≤ o ⋅ sideSensitivity F false
    := by rw [‹∀ i, (Finset.univ.filter (T.Adj i)).card = o› i] at this; exact this
  By covered and card_monotone, sensitivityAt (recursiveFamily T label F q) x ≤
      (U ∪ V).card
    := card_monotone covered
  By card_union_le, (U ∪ V).card ≤ U.card + V.card
    := card_union_le U V
  Hence sensitivityAt (recursiveFamily T label F q) x ≤ o ⋅ sideSensitivity F false + r ⋅
      sideSensitivity F true, as desired
    := by omega

Lemma recursive_side_one
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Let o ∈ ℕ.
  Suppose ∀ i, (Finset.univ.filter (T.Adj i)).card = o.
  Then sideSensitivity (recursiveFamily T label F) true ≤
        o ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true.
Proof
  By sideSensitivity_le, it suffices to show that ∀ q x, recursiveFamily T label F q x =
      true →
      sensitivityAt (recursiveFamily T label F q) x ≤ o ⋅ sideSensitivity F false +
          r ⋅ sideSensitivity F true
    := sideSensitivity_le (F := recursiveFamily T label F) (b := true)
  Let q : Fin H
  Let x : ((Fin k × Fin r) × I) → Bool
  Suppose recursiveFamily T label F q x = true
  By recursive_sensitivity_one_at, sensitivityAt (recursiveFamily T label F q) x ≤
      o ⋅ sideSensitivity F false + r ⋅ sideSensitivity F true, as desired
    := recursive_sensitivity_one_at (T := T) (label := label) (F := F) (o := o) (q := q) (x := x) ‹∀ i, (Finset.univ.filter (T.Adj i)).card = o› this

Lemma recursive_joint_one_at
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let o ∈ ℕ.
  Suppose ∀ i, (Finset.univ.filter (T.Adj i)).card = o.
  Let q, q' : Fin H.
  Suppose q < q'.
  Let x : ((Fin k × Fin r) × I) → Bool.
  Suppose recursiveFamily T label F q x = true.
  Suppose recursiveFamily T label F q' x = true.
  Then jointSensitivityAt (recursiveFamily T label F q) (recursiveFamily T label F q') x
      ≤
        o ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true.
Proof
  By recursiveFamily_eq_true_iff, choose i such that rowClause T label F q' x i = true
    := (recursiveFamily_eq_true_iff T label F q' x).mp ‹recursiveFamily T label F q' x = true›
  We have q ≤ q'
    := by omega
  By rowClause_nested, rowClause T label F q x i = true
    := rowClause_nested (T := T) (label := label) (F := F) ‹NestedFamily F› ‹q ≤ q'› ‹rowClause T label F q' x i = true›
  By rowClause_eq_true_iff, (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
      ∀ j, T.Adj i j → F (gateIndex q) (recursiveChild x j (label i j)) = false, and
          call this conditions
    := (rowClause_eq_true_iff T label F q x i).mp ‹rowClause T label F q x i = true›
  By rowClause_eq_true_iff, (∀ c, F (Fin.last H) (recursiveChild x i c) = true) ∧
      ∀ j, T.Adj i j → F (gateIndex q') (recursiveChild x j (label i j)) = false, and
          call this strongerConditions
    := (rowClause_eq_true_iff T label F q' x i).mp ‹rowClause T label F q' x i = true›
  Let U = Finset.univ.biUnion fun c ↦ childChanges F (Fin.last H) x i c
  Let V = (Finset.univ.filter (T.Adj i)).biUnion fun j ↦ childJointChanges F (gateIndex
      q') (gateIndex q) x j (label i j)
  We claim that (Finset.univ.filter fun p ↦
      recursiveFamily T label F q (flip x {p}) ≠ recursiveFamily T label F q x ∧
          recursiveFamily T label F q' (flip x {p}) ≠ recursiveFamily T label F q' x) ⊆
          U ∪ V, and call this covered
    Let p ∈ Finset.univ.filter (fun p ↦ recursiveFamily T label F q (flip x {p}) ≠
        recursiveFamily T label F q x ∧ recursiveFamily T label F q' (flip x {p}) ≠
        recursiveFamily T label F q' x)
    Let j = p.1.1
    Let c = p.1.2
    Let a = p.2
    By member_filter, (recursiveFamily T label F q (flip x {((j, c), a)}) ≠
        recursiveFamily T label F q x) ∧
        recursiveFamily T label F q' (flip x {((j, c), a)}) ≠
            recursiveFamily T label F q' x, and call this changes
      := ((member_filter (p := _) Finset.univ p).mp ‹p ∈ _›).2
    By changes, recursiveFamily T label F q (flip x {((j, c), a)}) ≠ true
      := by rw [← ‹recursiveFamily T label F q x = true›]; exact changes.1
    Hence recursiveFamily T label F q (flip x {((j, c), a)}) = false
      := Bool.eq_false_iff.mpr this
    By recursiveFamily_eq_false_iff, rowClause T label F q (flip x {((j, c), a)}) i =
        false
      := (recursiveFamily_eq_false_iff T label F q _).mp this i
    Hence rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i
      := by rw [this, ‹rowClause T label F q x i = true›]; exact Bool.false_ne_true
    By changes, recursiveFamily T label F q' (flip x {((j, c), a)}) ≠ true
      := by rw [← ‹recursiveFamily T label F q' x = true›]; exact changes.2
    Hence recursiveFamily T label F q' (flip x {((j, c), a)}) = false
      := Bool.eq_false_iff.mpr this
    By recursiveFamily_eq_false_iff, rowClause T label F q' (flip x {((j, c), a)}) i =
        false
      := (recursiveFamily_eq_false_iff T label F q' _).mp this i
    Hence rowClause T label F q' (flip x {((j, c), a)}) i ≠ rowClause T label F q' x i
      := by rw [this, ‹rowClause T label F q' x i = true›]; exact Bool.false_ne_true
    We consider the cases j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠ F (Fin.last H)
        (recursiveChild x j c) and T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild
        x j c) {a}) ≠ F (gateIndex q) (recursiveChild x j c) ∧ F (gateIndex q') (flip
        (recursiveChild x j c) {a}) ≠ F (gateIndex q') (recursiveChild x j c) using
        rowClause_joint_flip_change
      := rowClause_joint_flip_change (T := T) (label := label) (F := F) (q := q) (q' := q') (x := x) (i := i) (j := j) (c := c) (a := a) ‹rowClause T label F q (flip x {((j, c), a)}) i ≠ rowClause T label F q x i› ‹rowClause T label F q' (flip x {((j, c), a)}) i ≠ rowClause T label F q' x i›
    Case j = i ∧ F (Fin.last H) (flip (recursiveChild x j c) {a}) ≠
        F (Fin.last H) (recursiveChild x j c), and call this targetChange
      By targetChange, p.1 = (i, c)
        := Prod.ext targetChange.1 rfl
      By targetChange, F (Fin.last H) (flip (recursiveChild x i c) {p.2}) ≠
          F (Fin.last H) (recursiveChild x i c)
        := by rw [← targetChange.1]; exact targetChange.2
      Because p.1 = (i, c), p ∈ childChanges F (Fin.last H) x i c using member_childChanges
        := (member_childChanges F (Fin.last H) x i c p).mpr ⟨‹p.1 = (i, c)›, this⟩
      We have ∃ c ∈ Finset.univ, p ∈ childChanges F (Fin.last H) x i c
        := ⟨c, member_univ c, this⟩
      Hence p ∈ U
        := (member_biUnion _ _ _).mpr this
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inl this)
    Case T.Adj i j ∧ c = label i j ∧ F (gateIndex q) (flip (recursiveChild x j c) {a}) ≠
        F (gateIndex q) (recursiveChild x j c) ∧ F (gateIndex q') (flip (recursiveChild
        x j c) {a}) ≠ F (gateIndex q') (recursiveChild x j c), and call this gateChange
      By gateChange, p.1 = (j, label i j)
        := Prod.ext rfl gateChange.2.1
      By gateChange, F (gateIndex q') (flip (recursiveChild x j (label i j)) {p.2}) ≠
          F (gateIndex q') (recursiveChild x j (label i j)) ∧
          F (gateIndex q) (flip (recursiveChild x j (label i j)) {p.2}) ≠
              F (gateIndex q) (recursiveChild x j (label i j))
        := by rw [← gateChange.2.1]; exact ⟨gateChange.2.2.2, gateChange.2.2.1⟩
      Because p.1 = (j, label i j), p ∈ childJointChanges F (gateIndex q') (gateIndex q) x j (label
          i j) using member_childJointChanges
        := (member_childJointChanges F (gateIndex q') (gateIndex q) x j (label i j) p).mpr ⟨‹p.1 = (j, label i j)›, this⟩
      By gateChange, j ∈ Finset.univ ∧ T.Adj i j
        := ⟨member_univ j, gateChange.1⟩
      Because j ∈ Finset.univ ∧ T.Adj i j, ∃ j ∈ Finset.univ.filter (T.Adj i), p ∈ childJointChanges
          F (gateIndex q') (gateIndex q) x j (label i j)
        := ⟨j, (member_filter _ _).mpr ‹j ∈ Finset.univ ∧ T.Adj i j›,
          ‹p ∈ childJointChanges F (gateIndex q') (gateIndex q) x j (label i j)›⟩
      Then p ∈ V
        := (member_biUnion _ _ _).mpr this
      Then p ∈ U ∪ V, as desired
        := (Arta.Almanac.FiniteSums.member_union _ _ _).mpr (Or.inr this)
  We claim that ∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true
    Let c : Fin r
    By conditions, F (Fin.last H) (recursiveChild x i c) = true
      := conditions.1 c
    By sensitivityAt_le_sideSensitivity, sensitivityAt (F (Fin.last H)) (recursiveChild
        x i c) ≤ sideSensitivity F true
      := sensitivityAt_le_sideSensitivity (F := F) (b := true) this
    By childChanges_card, (childChanges F (Fin.last H) x i c).card ≤
        sideSensitivity F true, as desired
      := by rw [childChanges_card F (Fin.last H) x i c]; exact this
  Because ∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true, U.card ≤
      (Finset.univ : Finset (Fin r)).card ⋅ sideSensitivity F true using card_biUnion_le_mul
    := card_biUnion_le_mul (A := Finset.univ) (fun c _ ↦ ‹∀ c, (childChanges F (Fin.last H) x i c).card ≤ sideSensitivity F true› c)
  By card_univ_fin, U.card ≤ r ⋅ sideSensitivity F true
    := by rw [card_univ_fin] at this; exact this
  We claim that ∀ j ∈ Finset.univ.filter (T.Adj i), (childJointChanges F (gateIndex q') (gateIndex
      q) x j (label i j)).card ≤ jointSensitivity F false
    Let j ∈ Finset.univ.filter (T.Adj i)
    By member_filter, T.Adj i j
      := ((member_filter _ _).mp ‹j ∈ Finset.univ.filter (T.Adj i)›).2
    By conditions, F (gateIndex q) (recursiveChild x j (label i j)) = false
      := conditions.2 j this
    By strongerConditions, F (gateIndex q') (recursiveChild x j (label i j)) = false
      := strongerConditions.2 j ‹T.Adj i j›
    By gateIndex_strictAnti, gateIndex q' < gateIndex q
      := gateIndex_strictAnti ‹q < q'›
    By jointSensitivityAt_le_jointSensitivity, jointSensitivityAt (F (gateIndex q')) (F
        (gateIndex q)) (recursiveChild x j (label i j)) ≤ jointSensitivity F false
      := jointSensitivityAt_le_jointSensitivity (F := F) (b := false) this ‹F (gateIndex q') (recursiveChild x j (label i j)) = false› ‹F (gateIndex q) (recursiveChild x j (label i j)) = false›
    By childJointChanges_card, (childJointChanges F (gateIndex q') (gateIndex q) x j
        (label i j)).card ≤ jointSensitivity F false, as desired
      := by rw [childJointChanges_card F (gateIndex q') (gateIndex q) x j (label i j)]; exact this
  Because ∀ j ∈ Finset.univ.filter (T.Adj i), (childJointChanges F (gateIndex q') (gateIndex q) x j
      (label i j)).card ≤ jointSensitivity F false, V.card ≤ (Finset.univ.filter (T.Adj i)).card ⋅
      jointSensitivity F false using card_biUnion_le_mul
    := card_biUnion_le_mul (A := Finset.univ.filter (T.Adj i)) ‹∀ j ∈ Finset.univ.filter (T.Adj i), (childJointChanges F (gateIndex q') (gateIndex q) x j (label i j)).card ≤ jointSensitivity F false›
  Hence V.card ≤ o ⋅ jointSensitivity F false
    := by rw [‹∀ i, (Finset.univ.filter (T.Adj i)).card = o› i] at this; exact this
  By covered and card_monotone, jointSensitivityAt (recursiveFamily T label F q)
      (recursiveFamily T label F q') x ≤ (U ∪ V).card
    := card_monotone covered
  By card_union_le, (U ∪ V).card ≤ U.card + V.card
    := card_union_le U V
  Hence jointSensitivityAt (recursiveFamily T label F q) (recursiveFamily T label F q') x ≤ o ⋅
      jointSensitivity F false + r ⋅ sideSensitivity F true, as desired
    := by omega

Lemma recursive_joint_one
  Let k, r, H ∈ ℕ.
  Let I be a set.
  Suppose Fintype I.
  Let T : Tournament k.
  Let label : Fin k → Fin k → Fin r.
  Let F : Fin (H + 1) → (I → Bool) → Bool.
  Suppose NestedFamily F.
  Let o ∈ ℕ.
  Suppose ∀ i, (Finset.univ.filter (T.Adj i)).card = o.
  Then jointSensitivity (recursiveFamily T label F) true ≤
        o ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true.
Proof
  By jointSensitivity_le, it suffices to show that ∀ q q' x, q < q' →
      recursiveFamily T label F q x = true → recursiveFamily T label F q' x = true →
      jointSensitivityAt (recursiveFamily T label F q) (recursiveFamily T label F q') x
          ≤
        o ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true
    := jointSensitivity_le (F := recursiveFamily T label F) (b := true)
  Let q, q' : Fin H
  Let x : ((Fin k × Fin r) × I) → Bool
  Suppose q < q'
  Suppose recursiveFamily T label F q x = true
  Suppose recursiveFamily T label F q' x = true
  By recursive_joint_one_at, jointSensitivityAt (recursiveFamily T label F q)
      (recursiveFamily T label F q') x ≤
      o ⋅ jointSensitivity F false + r ⋅ sideSensitivity F true, as desired
    := recursive_joint_one_at (T := T) (label := label) (F := F) (o := o) (q := q) (q' := q') (x := x) ‹NestedFamily F› ‹∀ i, (Finset.univ.filter (T.Adj i)).card = o› ‹q < q'› ‹recursiveFamily T label F q x = true› this

end Paper320

end

end OAI
