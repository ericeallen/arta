import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import ArtaReader.Almanac.Naturals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Fintype.Powerset


open Arta.Almanac.Sets hiding Predicate.Nonempty

namespace Arta.Almanac.FiniteSets

open Arta.Almanac.Functions Arta.Almanac.Order


arta_chunk

attribute [local phrase "α has a zero"] Zero

open scoped Classical

export Finset (range)

Definition nonempty_finset
  Let X be a set.
  Let S : Finset X.
  S is nonempty iff S.Nonempty.

/-- Every proper subset is a subset. -/
Theorem finset_subset_of_proper_subset
  Let X be a set.
  Let A, B : Finset X.
  Suppose A ⊂ B.
  Then A ⊆ B.
Proof
  Because A ⊂ B, A ⊆ B, as desired
    := ‹A ⊂ B›.1

/-- A proper subset is a subset unequal to the containing set. -/
Theorem finset_proper_subset_iff_subset_ne
  Let X be a set.
  Let A, B : Finset X.
  Then A ⊂ B ↔ A ⊆ B ∧ A ≠ B.
Proof
  Then A ⊂ B ↔ A ⊆ B ∧ A ≠ B, as desired
    := Finset.ssubset_iff_subset_ne

/-- A proper subset has an inclusion with no reverse inclusion. -/
Theorem finset_proper_subset_iff_subset_not_subset
  Let X be a set.
  Let A, B : Finset X.
  Then A ⊂ B ↔ A ⊆ B ∧ ¬ B ⊆ A.
Proof
  By definition, A ⊂ B ↔ A ⊆ B ∧ ¬ B ⊆ A, as desired
    := Iff.rfl

/-- A proper subset omits an element of the containing set. -/
Theorem finset_exists_of_proper_subset
  Let X be a set.
  Let A, B : Finset X.
  Suppose A ⊂ B.
  Then there exists x ∈ B such that x ∉ A.
Proof
  Because A ⊂ B, there exists x ∈ B such that x ∉ A, as desired
    := Finset.exists_of_ssubset ‹A ⊂ B›

/-- A proper subset of a subset is a proper subset of the containing set. -/
Theorem finset_proper_subset_of_proper_subset_of_subset
  Let X be a set.
  Let A, B, C : Finset X.
  Suppose A ⊂ B and B ⊆ C.
  Then A ⊂ C.
Proof
  Then A ⊂ C, as desired
    := Finset.ssubset_of_ssubset_of_subset ‹A ⊂ B› ‹B ⊆ C›

/-- A subset of a proper subset is a proper subset of the containing set. -/
Theorem finset_proper_subset_of_subset_of_proper_subset
  Let X be a set.
  Let A, B, C : Finset X.
  Suppose A ⊆ B and B ⊂ C.
  Then A ⊂ C.
Proof
  Then A ⊂ C, as desired
    := Finset.ssubset_of_subset_of_ssubset ‹A ⊆ B› ‹B ⊂ C›

/-- Every proper superset is a superset. -/
Theorem finset_superset_of_proper_superset
  Let X be a set.
  Let A, B : Finset X.
  Suppose A ⊃ B.
  Then A ⊇ B.
Proof
  Because A ⊃ B, A ⊇ B, as desired
    := ‹A ⊃ B›.1

/-- A proper superset is a superset unequal to the contained set. -/
Theorem finset_proper_superset_iff_superset_ne
  Let X be a set.
  Let A, B : Finset X.
  Then A ⊃ B ↔ A ⊇ B ∧ A ≠ B.
Proof
  Then A ⊃ B ↔ A ⊇ B ∧ A ≠ B, as desired
    := lt_iff_le_and_ne' (a := A) (b := B)

/-- A proper superset has an inclusion with no reverse inclusion. -/
Theorem finset_proper_superset_iff_superset_not_superset
  Let X be a set.
  Let A, B : Finset X.
  Then A ⊃ B ↔ A ⊇ B ∧ ¬ B ⊇ A.
Proof
  By definition, A ⊃ B ↔ A ⊇ B ∧ ¬ B ⊇ A, as desired
    := Iff.rfl

/-- A proper superset contains an element omitted by the smaller set. -/
Theorem finset_exists_of_proper_superset
  Let X be a set.
  Let A, B : Finset X.
  Suppose A ⊃ B.
  Then there exists x ∈ A such that x ∉ B.
Proof
  Because A ⊃ B, there exists x ∈ A such that x ∉ B, as desired
    := Finset.exists_of_ssubset ‹A ⊃ B›

/-- A proper superset of a superset is a proper superset of the contained set. -/
Theorem finset_proper_superset_of_proper_superset_of_superset
  Let X be a set.
  Let A, B, C : Finset X.
  Suppose A ⊃ B and B ⊇ C.
  Then A ⊃ C.
Proof
  Then A ⊃ C, as desired
    := Finset.ssubset_of_subset_of_ssubset ‹B ⊇ C› ‹A ⊃ B›

/-- A superset of a proper superset is a proper superset of the contained set. -/
Theorem finset_proper_superset_of_superset_of_proper_superset
  Let X be a set.
  Let A, B, C : Finset X.
  Suppose A ⊇ B and B ⊃ C.
  Then A ⊃ C.
Proof
  Then A ⊃ C, as desired
    := Finset.ssubset_of_ssubset_of_subset ‹B ⊃ C› ‹A ⊇ B›

Theorem card_range
  Let n ∈ ℕ.
  Then (range n).card = n.
Proof
  Then (range n).card = n, as desired
    := Finset.card_range n

Theorem member_range
  Let n, k ∈ ℕ.
  Then k ∈ range n ↔ k < n.
Proof
  Then k ∈ range n ↔ k < n, as desired
    := Finset.mem_range

Theorem member_univ
  Let X be a set.
  Suppose Fintype X.
  Let x ∈ X.
  Then x ∈ Finset.univ.
Proof
  Then x ∈ Finset.univ, as desired
    := Finset.mem_univ x

Theorem member_filter
  Let X be a set.
  Let S : Finset X and p : X → Prop and x ∈ X.
  Suppose DecidablePred p.
  Then x ∈ S.filter p ↔ x ∈ S ∧ p x.
Proof
  Then x ∈ S.filter p ↔ x ∈ S ∧ p x, as desired
    := Finset.mem_filter

Theorem equiv_injective
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y.
  Then e is injective.
Proof
  Then e is injective, as desired
    := e.injective

Theorem inverse_apply
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y and x ∈ X.
  Then e.symm (e x) = x.
Proof
  Then e.symm (e x) = x, as desired
    := e.symm_apply_apply x

Theorem apply_inverse
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y and y ∈ Y.
  Then e (e.symm y) = y.
Proof
  Then e (e.symm y) = y, as desired
    := e.apply_symm_apply y



Theorem forall_two
  Let p : Fin 2 → Prop.
  Then (∀ k, p k) ↔ p 0 ∧ p 1.
Proof
  Then (∀ k, p k) ↔ p 0 ∧ p 1, as desired
    := Fin.forall_fin_two



-- `S is nonempty` must elaborate exactly like `S.Nonempty`, including the
-- decision instance an `if` selects. The line sits before a Lean command
-- because an `attribute` line would read a following ArtaReader heading as names.
attribute [reducible] nonempty_finset

/-- Enumerate a finite set of positions in increasing order. -/
noncomputable def orderedIndices {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n :=
  S.orderEmbOfFin rfl

Theorem exists_sublist_iff
  Let n ∈ ℕ and P : Fin n → Prop.
  Then ∃ r, ∃ e : Fin r → Fin n,
    e is strictly increasing ∧ ∀ j, j ∈ Set.range e ↔ P j.
Proof
  Define S = Finset.univ.filter P
  Take S.card
  Take (orderedIndices S)
  We have (orderedIndices S) is strictly increasing
    := (orderedIndices S).strictMono
  We claim that ∀ j, j ∈ Set.range (orderedIndices S) ↔ P j
    Let j ∈ Fin n
    Then j ∈ Set.range (orderedIndices S) ↔ P j
      := by
        rw [orderedIndices, Finset.range_orderEmbOfFin]
        simp [S]
  Thus (orderedIndices S) is strictly increasing ∧
      ∀ j, j ∈ Set.range (orderedIndices S) ↔ P j, as desired
    := ⟨‹StrictMono (orderedIndices S)›, this⟩

Theorem strictMono_fin_self
  Let n ∈ ℕ and e : Fin n → Fin n.
  Suppose e is strictly increasing.
  Then e = id.
Proof
  Because e is strictly increasing, e = id, as desired
    := (‹StrictMono e›).eq_id

Theorem greatest_finite_index
  Let m ∈ ℕ and P : Fin m → Prop.
  Suppose ∃ j, P j.
  Then ∃ k, P k ∧ ∀ j, P j → j ≤ k.
Proof
  Because ∃ j, P j, choose j ∈ Fin m such that P j
    := (‹∃ j, P j›)
  Define S = Finset.univ.filter P
  We have j ∈ (Finset.univ : Finset (Fin m)) ∧ P j
    := ⟨Finset.mem_univ j, ‹P j›⟩
  We have S is nonempty
    := ⟨j, Finset.mem_filter.mpr this⟩
  Choose k ∈ Fin m such that k ∈ S ∧ ∀ i ∈ S, i ≤ k, and call this hmax
    := Finset.exists_max_image S id this
  Take k
  By hmax, P k
    := (Finset.mem_filter.mp hmax.1).2
  We claim that ∀ i, P i → i ≤ k
    Let i ∈ Fin m
    Suppose P i
    Then i ≤ k using hmax
      := hmax.2 i (by simp [S, ‹P i›])
  Thus P k ∧ ∀ i, P i → i ≤ k, as desired
    := ⟨‹P k›, this⟩

section ListPositions

variable {A : Type*}

Theorem ofFn_take_length
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Then ((List.ofFn v).take k.val).length = k.val.
Proof
  Then ((List.ofFn v).take k.val).length = k.val, as desired
    := by simp only [List.length_take, List.length_ofFn, Nat.min_eq_left k.isLt.le]

def takeIndex {m : ℕ} (v : Fin m → A) (k : Fin m)
    (i : Fin (((List.ofFn v).take k.val).length)) : Fin m :=
  ⟨i.val, Nat.lt_trans (by simpa only [ofFn_take_length] using i.isLt) k.isLt⟩

Theorem takeIndex_val
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).take k.val).length).
  Then (takeIndex v k i).val = i.val.
Proof
  Then (takeIndex v k i).val = i.val, as desired
    := rfl

Theorem takeIndex_lt
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).take k.val).length).
  Then takeIndex v k i < k.
Proof
  By ofFn_take_length, ((List.ofFn v).take k.val).length = k.val
    := ofFn_take_length (v := v) (k := k)
  Then takeIndex v k i < k, as desired
    := (show i.val < k.val from lt_of_lt_of_eq i.isLt this)

Theorem get_takeIndex
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).take k.val).length).
  Then ((List.ofFn v).take k.val).get i = v (takeIndex v k i).
Proof
  Then ((List.ofFn v).take k.val).get i = v (takeIndex v k i), as desired
    := by simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn, takeIndex]

Theorem get_ofFn_take
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).take k.val).length) and j ∈ Fin m.
  Suppose i.val = j.val.
  Then ((List.ofFn v).take k.val).get i = v j.
Proof
  Because i.val = j.val, ((List.ofFn v).take k.val).get i = v j, as desired
    := by
      simp only [List.get_eq_getElem, List.getElem_take, List.getElem_ofFn]
      simp only [(‹i.val = j.val›), Fin.eta]

@[junk_condition]
Theorem ofFn_eraseIdx_length
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Then ((List.ofFn v).eraseIdx k.val).length = m - 1.
Proof
  Then ((List.ofFn v).eraseIdx k.val).length = m - 1, as desired
    := by
      rw [List.length_eraseIdx_of_lt (by simp)]
      exact congrArg (fun n ↦ n - 1) List.length_ofFn

Theorem ofFn_eraseIdx_succ_length
  Let n ∈ ℕ and v : Fin (n + 1) → A and k ∈ Fin (n + 1).
  Then ((List.ofFn v).eraseIdx k.val).length = n.
Proof
  Then ((List.ofFn v).eraseIdx k.val).length = n, as desired
    := by rw [ofFn_eraseIdx_length (v := v) (k := k), Nat.add_sub_cancel n 1]

def eraseIndex {m : ℕ} (v : Fin m → A) (k : Fin m)
    (i : Fin (((List.ofFn v).eraseIdx k.val).length)) : Fin m :=
  ⟨if i.val < k.val then i.val else i.val + 1, by
    have hi : i.val < m - 1 := (ofFn_eraseIdx_length (v := v) (k := k)) ▸ i.isLt
    have hk := k.isLt
    split <;> omega⟩

Theorem eraseIndex_val
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).eraseIdx k.val).length).
  Then (eraseIndex v k i).val = if i.val < k.val then i.val else i.val + 1.
Proof
  Then (eraseIndex v k i).val = if i.val < k.val then i.val else i.val + 1, as desired
    := rfl

Theorem get_eraseIndex
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).eraseIdx k.val).length).
  Then ((List.ofFn v).eraseIdx k.val).get i = v (eraseIndex v k i).
Proof
  We consider the cases of i.val < k.val
  Case i.val < k.val
    Then ((List.ofFn v).eraseIdx k.val).get i = v (eraseIndex v k i), as desired
      := by simp only [List.get_eq_getElem, List.getElem_eraseIdx,
        dite_eq_left ‹i.val < k.val›, List.getElem_ofFn, eraseIndex, ite_eq_left ‹i.val < k.val›]
  Case ¬ i.val < k.val
    Then ((List.ofFn v).eraseIdx k.val).get i = v (eraseIndex v k i), as desired
      := by simp only [List.get_eq_getElem, List.getElem_eraseIdx,
        dite_eq_right ‹¬ i.val < k.val›, List.getElem_ofFn, eraseIndex, ite_eq_right ‹¬ i.val < k.val›]

Theorem eraseIndex_ne
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).eraseIdx k.val).length).
  Then eraseIndex v k i ≠ k.
Proof
  We consider the cases of i.val < k.val
  Case i.val < k.val
    Then eraseIndex v k i ≠ k, as desired
      := by simp only [ne_eq, Fin.ext_iff, eraseIndex, ite_eq_left ‹i.val < k.val›]; omega
  Case ¬ i.val < k.val
    Then eraseIndex v k i ≠ k, as desired
      := by simp only [ne_eq, Fin.ext_iff, eraseIndex, ite_eq_right ‹¬ i.val < k.val›]; omega

Theorem ofFn_eraseIdx_index
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let i ∈ Fin (((List.ofFn v).eraseIdx k.val).length).
  Then ∃ j : Fin m, j ≠ k ∧ ((List.ofFn v).eraseIdx k.val).get i = v j.
Proof
  By eraseIndex_ne, eraseIndex v k i ≠ k
    := eraseIndex_ne (v := v) (k := k) i
  By get_eraseIndex, ((List.ofFn v).eraseIdx k.val).get i = v (eraseIndex v k i)
    := get_eraseIndex (v := v) (k := k) i
  Thus ∃ j : Fin m, j ≠ k ∧ ((List.ofFn v).eraseIdx k.val).get i = v j, as desired
    := ⟨eraseIndex v k i, ‹eraseIndex v k i ≠ k›, this⟩

Theorem ofFn_eraseIdx_position
  Let m ∈ ℕ and v : Fin m → A and k, j ∈ Fin m.
  Suppose j ≠ k.
  Then ∃ i : Fin (((List.ofFn v).eraseIdx k.val).length),
    ((List.ofFn v).eraseIdx k.val).get i = v j.
Proof
  By ofFn_eraseIdx_length, ((List.ofFn v).eraseIdx k.val).length = m - 1
    := ofFn_eraseIdx_length (v := v) (k := k)
  We consider the cases of j < k
  Case j < k
    Choose i ∈ Fin (((List.ofFn v).eraseIdx k.val).length) such that i.val = j.val
      := ⟨⟨j.val, by rw [‹((List.ofFn v).eraseIdx k.val).length = m - 1›]; omega⟩, rfl⟩
    Take i
    Then i.val < k.val
      := lt_of_eq_of_lt ‹i.val = j.val› ‹j < k›
    Hence eraseIndex v k i = j
      := by
        rw [Fin.ext_iff]
        simp only [eraseIndex, ite_eq_left ‹i.val < k.val›]
        exact ‹i.val = j.val›
    By get_eraseIndex, ((List.ofFn v).eraseIdx k.val).get i = v j, as desired
      := by rw [get_eraseIndex, ‹eraseIndex v k i = j›]
  Case ¬ j < k
    Because j ≠ k, k < j
      := by omega
    We have 0 < j.val
      := Nat.zero_lt_of_lt ‹k < j›
    We have j.val - 1 + 1 = j.val
      := by omega
    Choose i ∈ Fin (((List.ofFn v).eraseIdx k.val).length) such that i.val + 1 = j.val
      := ⟨⟨j.val - 1, by rw [‹((List.ofFn v).eraseIdx k.val).length = m - 1›]; omega⟩, this⟩
    Take i
    Then ¬ i.val < k.val
      := by omega
    Hence eraseIndex v k i = j
      := by
        rw [Fin.ext_iff]
        simp only [eraseIndex, ite_eq_right ‹¬ i.val < k.val›]
        exact ‹i.val + 1 = j.val›
    By get_eraseIndex, ((List.ofFn v).eraseIdx k.val).get i = v j, as desired
      := by rw [get_eraseIndex, ‹eraseIndex v k i = j›]

Theorem get_ofFn_eraseIdx
  Let n ∈ ℕ and v : Fin (n + 1) → A and k ∈ Fin (n + 1).
  Let i ∈ Fin (((List.ofFn v).eraseIdx k.val).length) and j ∈ Fin n.
  Suppose i.val = j.val.
  Then ((List.ofFn v).eraseIdx k.val).get i = v (k.succAbove j).
Proof
  We consider the cases of i.val < k.val
  Case i.val < k.val
    Because i.val = j.val, ((List.ofFn v).eraseIdx k.val).get i = v (k.succAbove j), as desired, since i.val < k.val
      := by
        simp only [List.get_eq_getElem, List.getElem_eraseIdx,
          dite_eq_left ‹i.val < k.val›, List.getElem_ofFn]
        rw [Fin.succAbove_of_castSucc_lt k j
          (show j.castSucc < k from by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
        simp only [(‹i.val = j.val›)]
        exact rfl
  Case ¬ i.val < k.val
    Because i.val = j.val, ((List.ofFn v).eraseIdx k.val).get i = v (k.succAbove j), as desired, since ¬ i.val < k.val
      := by
        simp only [List.get_eq_getElem, List.getElem_eraseIdx,
          dite_eq_right ‹¬ i.val < k.val›, List.getElem_ofFn]
        rw [Fin.succAbove_of_le_castSucc k j
          (show k ≤ j.castSucc from by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
        simp only [(‹i.val = j.val›)]
        exact rfl

Theorem ofFn_snoc_take
  Let n ∈ ℕ and u : Fin n → A and x ∈ A.
  Then (List.ofFn (Fin.snoc u x)).take n = List.ofFn u.
Proof
  Then (List.ofFn (Fin.snoc u x)).take n = List.ofFn u, as desired
    := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, List.take_append, List.length_ofFn,
        Nat.sub_self, List.take_zero, List.append_nil, List.take_of_length_le, le_refl]

Theorem snoc_last_value
  Let n ∈ ℕ and u : Fin n → A and x ∈ A.
  Then (Fin.snoc u x : Fin (n + 1) → A) (Fin.last n) = x.
Proof
  Then (Fin.snoc u x : Fin (n + 1) → A) (Fin.last n) = x, as desired
    := Fin.snoc_last (α := fun _ ↦ A) x u

Theorem insertion_prefix
  Let n, m, k ∈ ℕ and u : Fin m → A and B : Fin n → A.
  Let q ∈ Fin m and p ∈ Fin (n + 1).
  Suppose q.val = k.
  Suppose p.val = k.
  Suppose ∀ a : Fin n, ∀ b : Fin m,
    a.val = b.val → a.val < k → B a = u b.
  Then ∀ a : Fin (n + 1), ∀ b : Fin m, a.val = b.val → a.val < k + 1 →
    (Fin.insertNth p (u q) B : Fin (n + 1) → A) a = u b.
Proof
  Let a ∈ Fin (n + 1)
  Let b ∈ Fin m
  Suppose a.val = b.val
  Suppose a.val < k + 1
  We consider the cases a.val < k and a.val = k
    := by omega
  Case a.val < k
    Because p.val = k, a.val < n
      := by omega
    Choose j ∈ Fin n such that j.val = a.val
      := ⟨⟨a.val, this⟩, rfl⟩
    We have j.castSucc < p
      := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
    We have p.succAbove j = a
      := by rw [Fin.succAbove_of_castSucc_lt p j this]; exact Fin.ext ‹j.val = a.val›
    Because ∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k → B a = u b, B j = u b
      := (‹∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k → B a = u b›) j b (by omega) (by omega)
    Then (Fin.insertNth p (u q) B : Fin (n + 1) → A) a = u b, as desired
      := by rw [← ‹p.succAbove j = a›, Fin.insertNth_apply_succAbove]; exact this
  Case a.val = k
    Because p.val = k, a = p
      := Fin.ext (by omega)
    Because q.val = k, q = b
      := Fin.ext (by omega)
    Then (Fin.insertNth p (u q) B : Fin (n + 1) → A) a = u b, as desired
      := by rw [‹a = p›, Fin.insertNth_apply_same, this]

Theorem preservation_prefix_insert_remove
  Let n, m, k ∈ ℕ and u : Fin m → A and B : Fin n → A.
  Let q ∈ Fin m and p, i ∈ Fin (n + 1).
  Suppose q.val = k.
  Suppose p.val = k.
  Suppose k < i.val.
  Suppose ∀ a : Fin n, ∀ b : Fin m,
    a.val = b.val → a.val < k → B a = u b.
  Then ∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k + 1 →
    Fin.removeNth i ((Fin.insertNth p (u q) B : Fin (n + 1) → A)) a = u b.
Proof
  Let a ∈ Fin n
  Let b ∈ Fin m
  Suppose a.val = b.val
  Suppose a.val < k + 1
  By insertion_prefix, (Fin.insertNth p (u q) B : Fin (n + 1) → A) a.castSucc = u b
    := insertion_prefix (u := u) (B := B) (q := q) (p := p) (‹q.val = k›) (‹p.val = k›) (‹∀ a : Fin n, ∀ b : Fin m, a.val = b.val → a.val < k → B a = u b›) a.castSucc b
      ‹a.val = b.val› ‹a.val < k + 1›
  Because k < i.val, a.castSucc < i
    := by simp only [Fin.lt_def, Fin.val_castSucc]; omega
  Then Fin.removeNth i ((Fin.insertNth p (u q) B : Fin (n + 1) → A)) a = u b, as desired
    := by
      rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt i a this]
      exact ‹(Fin.insertNth p (u q) B : Fin (n + 1) → A) a.castSucc = u b›

Theorem index_eq_or_succAbove
  Let n ∈ ℕ and p, i ∈ Fin (n + 1).
  Then i = p ∨ ∃ j : Fin n, i = p.succAbove j.
Proof
  Then i = p ∨ ∃ j : Fin n, i = p.succAbove j, as desired
    := Fin.eq_self_or_eq_succAbove p i

Theorem exists_succAbove
  Let n ∈ ℕ and p, i ∈ Fin (n + 1).
  Suppose i ≠ p.
  Then ∃ j : Fin n, p.succAbove j = i.
Proof
  Because i ≠ p, ∃ j : Fin n, p.succAbove j = i, as desired
    := Fin.exists_succAbove_eq (‹i ≠ p›)



Theorem skip_index_injective
  Let n ∈ ℕ and p ∈ Fin (n + 1).
  Then p.succAbove is injective.
Proof
  Then p.succAbove is injective, as desired
    := Fin.succAbove_right_injective

Theorem skip_index_ne
  Let n ∈ ℕ and p ∈ Fin (n + 1) and i ∈ Fin n.
  Then p.succAbove i ≠ p.
Proof
  Then p.succAbove i ≠ p, as desired
    := Fin.succAbove_ne p i

Theorem snoc_forall
  Let n ∈ ℕ and P : A → Prop and u : Fin n → A and x ∈ A.
  Suppose ∀ j, P (u j).
  Suppose P x.
  Then ∀ i, P ((Fin.snoc u x : Fin (n + 1) → A) i).
Proof
  Because P x, P ((Fin.snoc u x : Fin (n + 1) → A) (Fin.last n))
    := by rw [Fin.snoc_last]; exact (‹P x›)
  We claim that ∀ j : Fin n, P ((Fin.snoc u x : Fin (n + 1) → A) j.castSucc)
    Let j ∈ Fin n
    Because ∀ j, P (u j), P ((Fin.snoc u x : Fin (n + 1) → A) j.castSucc)
      := by rw [Fin.snoc_castSucc]; exact (‹∀ j, P (u j)›) j
  Thus ∀ i, P ((Fin.snoc u x : Fin (n + 1) → A) i), as desired
    := Fin.lastCases ‹P ((Fin.snoc u x : Fin (n + 1) → A) (Fin.last n))› this

Theorem append_left
  Let m, n ∈ ℕ and u : Fin m → A and w : Fin n → A and i ∈ Fin m.
  Then Fin.append u w (Fin.castAdd n i) = u i.
Proof
  Then Fin.append u w (Fin.castAdd n i) = u i, as desired
    := Fin.append_left u w i

Theorem append_right
  Let m, n ∈ ℕ and u : Fin m → A and w : Fin n → A and i ∈ Fin n.
  Then Fin.append u w (Fin.natAdd m i) = w i.
Proof
  Then Fin.append u w (Fin.natAdd m i) = w i, as desired
    := Fin.append_right u w i

Theorem snoc_castSucc
  Let n ∈ ℕ and u : Fin n → A and x ∈ A and i ∈ Fin n.
  Then (Fin.snoc u x : Fin (n + 1) → A) i.castSucc = u i.
Proof
  Then (Fin.snoc u x : Fin (n + 1) → A) i.castSucc = u i, as desired
    := Fin.snoc_castSucc (α := fun _ ↦ A) x u i

Theorem snoc_last
  Let n ∈ ℕ and u : Fin n → A and x ∈ A.
  Then (Fin.snoc u x : Fin (n + 1) → A) (Fin.last n) = x.
Proof
  Then (Fin.snoc u x : Fin (n + 1) → A) (Fin.last n) = x, as desired
    := Fin.snoc_last (α := fun _ ↦ A) x u

Theorem insertNth_apply_same
  Let n ∈ ℕ and p ∈ Fin (n + 1) and x ∈ A and B : Fin n → A.
  Then (Fin.insertNth p x B : Fin (n + 1) → A) p = x.
Proof
  Then (Fin.insertNth p x B : Fin (n + 1) → A) p = x, as desired
    := Fin.insertNth_apply_same (α := fun _ ↦ A) p x B

Theorem insertNth_apply_succAbove
  Let n ∈ ℕ and p ∈ Fin (n + 1) and x ∈ A and B : Fin n → A and i ∈ Fin n.
  Then (Fin.insertNth p x B : Fin (n + 1) → A) (p.succAbove i) = B i.
Proof
  Then (Fin.insertNth p x B : Fin (n + 1) → A) (p.succAbove i) = B i, as desired
    := Fin.insertNth_apply_succAbove (α := fun _ ↦ A) p x B i

Theorem removeNth_apply
  Let n ∈ ℕ and p ∈ Fin (n + 1) and B : Fin (n + 1) → A and i ∈ Fin n.
  Then (Fin.removeNth p B) i = B (p.succAbove i).
Proof
  Then (Fin.removeNth p B : Fin n → A) i = B (p.succAbove i), as desired
    := rfl

section PaddingCoefficients

variable {R : Type*}
Throughout, suppose R has a zero.

def extendTakeCoeff {m : ℕ} (v : Fin m → A) (k : Fin m)
    (b : Fin (((List.ofFn v).take k.val).length) → R) (j : Fin m) : R :=
  if h : j.val < k.val then
    b ⟨j.val, by simpa only [ofFn_take_length] using h⟩
  else 0

Theorem extendTakeCoeff_at_takeIndex
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let b : Fin (((List.ofFn v).take k.val).length) → R.
  Let i ∈ Fin (((List.ofFn v).take k.val).length).
  Then extendTakeCoeff v k b (takeIndex v k i) = b i.
Proof
  By takeIndex_lt, takeIndex v k i < k
    := takeIndex_lt (v := v) (k := k) i
  Then extendTakeCoeff v k b (takeIndex v k i) = b i, as desired
    := dite_eq_left this

Theorem extendTakeCoeff_at_boundary
  Let m ∈ ℕ and v : Fin m → A and k ∈ Fin m.
  Let b : Fin (((List.ofFn v).take k.val).length) → R.
  Then extendTakeCoeff v k b k = 0.
Proof
  Then extendTakeCoeff v k b k = 0, as desired
    := dite_eq_right (by omega)

Theorem extendTakeCoeff_after
  Let m ∈ ℕ and v : Fin m → A and k, j ∈ Fin m.
  Let b : Fin (((List.ofFn v).take k.val).length) → R.
  Suppose k < j.
  Then extendTakeCoeff v k b j = 0.
Proof
  Because k < j, extendTakeCoeff v k b j = 0, as desired
    := dite_eq_right (‹k < j›).asymm

end PaddingCoefficients

end ListPositions

Theorem withBot_cases
  Let d ∈ WithBot ℕ.
  Then d = ⊥ ∨ ∃ n : ℕ, d = (n).
Proof
  Then d = ⊥ ∨ ∃ n : ℕ, d = (n : WithBot ℕ), as desired
    := Option.eq_none_or_eq_some d

Theorem withBot_coe_ne_bot
  Let n ∈ ℕ.
  Then (n : WithBot ℕ) ≠ ⊥.
Proof
  Then (n : WithBot ℕ) ≠ ⊥, as desired
    := WithBot.coe_ne_bot

Theorem withBot_coe_injective
  Let m, n ∈ ℕ.
  Suppose m = (n : WithBot ℕ).
  Then m = n.
Proof
  Because m = (n : WithBot ℕ), m = n, as desired
    := WithBot.coe_injective (‹m = (n : WithBot ℕ)›)




Theorem ofFn_take_succ
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X and k ∈ Fin n.
  Then (List.ofFn f).take (k.val + 1) = (List.ofFn f).take k.val ++ [f k].
Proof
  Then (List.ofFn f).take (k.val + 1) = (List.ofFn f).take k.val ++ [f k], as desired
    := by
      rw [List.take_succ_eq_append_getElem (by simp)]
      simp only [List.getElem_ofFn]

Theorem ofFn_take_all
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X.
  Then (List.ofFn f).take n = List.ofFn f.
Proof
  Then (List.ofFn f).take n = List.ofFn f, as desired
    := List.take_of_length_le List.length_ofFn.le

Theorem enumerate_values
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X.
  Then ∃ m : ℕ, ∃ g : Fin m → X,
    g is injective ∧ ∀ x, (∃ i, f i = x) ↔ ∃ j, g j = x.
Proof
  Define S = Finset.univ.image f
  Define g = fun j : Fin S.card ↦ ((S.equivFin.symm j) : X)
  We claim that g is injective
    Let i, j ∈ Fin S.card
    Suppose g i = g j
    Then S.equivFin.symm i = S.equivFin.symm j
      := Subtype.ext this
    Then i = j, as desired
      := S.equivFin.symm.injective this
  We claim that ∀ x, (∃ i, f i = x) ↔ ∃ j, g j = x
    Let x ∈ X
    First suppose ∃ i, f i = x
      Choose i ∈ Fin n such that f i = x
        := this
      We have ∃ i ∈ (Finset.univ : Finset (Fin n)), f i = x
        := ⟨i, Finset.mem_univ i, this⟩
      We have x ∈ S
        := Finset.mem_image.mpr this
      Choose y ∈ {z : X // z ∈ S} such that y = x
        := ⟨⟨x, this⟩, rfl⟩
      Then g (S.equivFin y) = x
        := by simp only [g_def, Equiv.symm_apply_apply]; exact this
      Then ∃ j, g j = x, as desired
        := ⟨S.equivFin y, this⟩
    Conversely, suppose ∃ j, g j = x
      Choose j ∈ Fin S.card such that g j = x
        := this
      We have g j ∈ S
        := (S.equivFin.symm j).property
      Then x ∈ S
        := by rw [← ‹g j = x›]; exact this
      Choose i ∈ Fin n such that i ∈ Finset.univ ∧ f i = x
        := Finset.mem_image.mp this
      Then ∃ i, f i = x, as desired
        := ⟨i, ‹i ∈ Finset.univ ∧ f i = x›.2⟩
  Then ∃ m : ℕ, ∃ g : Fin m → X,
      g is injective ∧ ∀ x, (∃ i, f i = x) ↔ ∃ j, g j = x, as desired
    := ⟨S.card, g, ‹Function.Injective g›, this⟩

Theorem map_ofFn
  Let X be a set.
  Let Y be a set.
  Let n ∈ ℕ and f : Fin n → X and g : X → Y.
  Then (List.ofFn f).map g = List.ofFn (fun i ↦ g (f i)).
Proof
  Then (List.ofFn f).map g = List.ofFn (fun i ↦ g (f i)), as desired
    := List.map_ofFn

Theorem forall_append_indices
  Let n, m ∈ ℕ and P : Fin (n + m) → Prop.
  Suppose ∀ i : Fin n, P (Fin.castAdd m i).
  Suppose ∀ i : Fin m, P (Fin.natAdd n i).
  Then ∀ i, P i.
Proof
  Because ∀ i : Fin n, P (Fin.castAdd m i), ∀ i, P i, as desired, since ∀ i : Fin m, P (Fin.natAdd n i)
    := Fin.addCases (‹∀ i : Fin n, P (Fin.castAdd m i)›) (‹∀ i : Fin m, P (Fin.natAdd n i)›)




/-- Extend a finite family by zero, or restrict it to a shorter initial segment. -/
def padFinite {R : Type*} [Zero R] {m : ℕ} (a : Fin m → R) (n : ℕ) (i : Fin n) : R :=
  if h : i.val < m then a ⟨i.val, h⟩ else 0

Theorem padFinite_value
  Let R be a set.
  Suppose R has a zero.
  Let m, n ∈ ℕ and a : Fin m → R and i ∈ Fin n and j ∈ Fin m.
  Suppose i.val = j.val.
  Then padFinite a n i = a j.
Proof
  Because i.val = j.val, padFinite a n i = a j, as desired
    := by simp [padFinite, (‹i.val = j.val›)]

Theorem padFinite_zero
  Let R be a set.
  Suppose R has a zero.
  Let m, n ∈ ℕ and a : Fin m → R and i ∈ Fin n.
  Suppose m ≤ i.val.
  Then padFinite a n i = 0.
Proof
  Because m ≤ i.val, padFinite a n i = 0, as desired
    := by simp [padFinite, Nat.not_lt.mpr (‹m ≤ i.val›)]

Theorem singleton_card
  Let X be a set.
  Let x ∈ X.
  Then ({x} : Finset X).card = 1.
Proof
  Then ({x} : Finset X).card = 1, as desired
    := Finset.card_singleton x

Theorem insert_card_le
  Let X be a set.
  Suppose DecidableEq X.
  Let S : Finset X and x ∈ X.
  Then (insert x S).card ≤ S.card + 1.
Proof
  Then (insert x S).card ≤ S.card + 1, as desired
    := Finset.card_insert_le x S

Theorem withBot_bot_le
  Let n ∈ ℕ.
  Then (⊥) ≤ (n : WithBot ℕ).
Proof
  Then (⊥) ≤ (n : WithBot ℕ)
    := bot_le

Theorem append_index_cases
  Let m, n ∈ ℕ and i ∈ Fin (m + n).
  Then (∃ j : Fin m, i = Fin.castAdd n j) ∨ ∃ j : Fin n, i = Fin.natAdd m j.
Proof
  We consider the cases of i.val < m
  Case i.val < m
    Choose j ∈ Fin m such that j.val = i.val
      := ⟨⟨i.val, this⟩, rfl⟩
    Then (∃ j : Fin m, i = Fin.castAdd n j) ∨ ∃ j : Fin n, i = Fin.natAdd m j
      := Or.inl ⟨j, Fin.ext this.symm⟩
  Case ¬ i.val < m
    Choose j ∈ Fin n such that j.val = i.val - m
      := ⟨⟨i.val - m, by omega⟩, rfl⟩
    We have i.val = (Fin.natAdd m j).val
      := by simp only [Fin.val_natAdd]; omega
    Then (∃ j : Fin m, i = Fin.castAdd n j) ∨ ∃ j : Fin n, i = Fin.natAdd m j
      := Or.inr ⟨j, Fin.ext this⟩

Theorem withBot_coe_lt_iff
  Let m, n ∈ ℕ.
  Then m < (n : WithBot ℕ) ↔ m < n.
Proof
  Then m < (n : WithBot ℕ) ↔ m < n
    := WithBot.coe_lt_coe

Theorem least_finite_index
  Let m ∈ ℕ and P : Fin m → Prop.
  Suppose ∃ j, P j.
  Then ∃ k, P k ∧ ∀ j, P j → k ≤ j.
Proof
  Because ∃ j, P j, choose j ∈ Fin m such that P j
    := (‹∃ j, P j›)
  Define S = Finset.univ.filter P
  We have j ∈ Finset.univ ∧ P j
    := ⟨Finset.mem_univ j, ‹P j›⟩
  We have S is nonempty
    := ⟨j, Finset.mem_filter.mpr this⟩
  Choose k ∈ Fin m such that k ∈ S ∧ ∀ i ∈ S, k ≤ i, and call this hmin
    := Finset.exists_min_image S id this
  Take k
  By hmin, P k
    := (Finset.mem_filter.mp hmin.1).2
  We claim that ∀ i, P i → k ≤ i
    Let i ∈ Fin m
    Suppose P i
    We have i ∈ (Finset.univ : Finset (Fin m)) ∧ P i
      := ⟨Finset.mem_univ i, ‹P i›⟩
    We have i ∈ S
      := Finset.mem_filter.mpr this
    Then k ≤ i using hmin
      := hmin.2 i this
  Thus P k ∧ ∀ i, P i → k ≤ i, as desired
    := ⟨‹P k›, this⟩

Theorem finite_index_positive
  Let n ∈ ℕ and i ∈ Fin (n + 1).
  Suppose i ≠ 0.
  Then 0 < i.val.
Proof
  Because i ≠ 0, 0 < i.val
    := by rw [Nat.pos_iff_ne_zero]; exact Fin.val_ne_iff.mpr (‹i ≠ 0›)

section ListPermutationFacts

variable {X Y : Type*}

Theorem list_map_nil
  Let f : X → Y.
  Then ([]).map f = [].
Proof
  Then ([] : List X).map f = []
    := rfl

Theorem list_map_cons
  Let f : X → Y and a ∈ X and l : List X.
  Then (a :: l).map f = f a :: l.map f.
Proof
  Then (a :: l).map f = f a :: l.map f
    := rfl

Theorem list_map_member
  Let f : X → Y and l : List X and b ∈ Y.
  Then b ∈ l.map f ↔ ∃ a ∈ l, f a = b.
Proof
  Then b ∈ l.map f ↔ ∃ a ∈ l, f a = b
    := List.mem_map

Theorem list_member_cons_permutation
  Let a ∈ X and l : List X.
  Suppose a ∈ l.
  Then ∃ r : List X, l.Perm (a :: r).
Proof
  Because a ∈ l, ∃ r : List X, l.Perm (a :: r)
    := ⟨l.erase a, List.perm_cons_erase (‹a ∈ l›)⟩

Theorem list_permutation_map
  Let l, r : List X and f : X → Y.
  Suppose l.Perm r.
  Then (l.map f).Perm (r.map f).
Proof
  Because l.Perm r, (l.map f).Perm (r.map f)
    := List.Perm.map f (‹l.Perm r›)

Theorem list_permutation_cons
  Let l, r : List X and a ∈ X.
  Suppose l.Perm r.
  Then (a :: l).Perm (a :: r).
Proof
  Because l.Perm r, (a :: l).Perm (a :: r)
    := List.Perm.cons a (‹l.Perm r›)

Theorem list_permutation_transitive
  Let l, r, s : List X.
  Suppose l.Perm r and r.Perm s.
  Then l.Perm s.
Proof
  Then l.Perm s
    := List.Perm.trans ‹l.Perm r› ‹r.Perm s›

Theorem list_permutation_symmetric
  Let l, r : List X.
  Suppose l.Perm r.
  Then r.Perm l.
Proof
  Because l.Perm r, r.Perm l
    := List.Perm.symm (‹l.Perm r›)

Theorem list_cases
  Let l : List X.
  Then l = [] ∨ ∃ a : X, ∃ r : List X, l = a :: r.
Proof
  We consider the cases of l = []
  Case l = []
    Then l = [] ∨ ∃ a : X, ∃ r : List X, l = a :: r
      := Or.inl this
  Case ¬ l = []
    Then l = [] ∨ ∃ a : X, ∃ r : List X, l = a :: r
      := Or.inr (List.exists_cons_of_ne_nil this)

Theorem cons_last
  Let n ∈ ℕ and a : Fin (n + 1) → X and c ∈ X.
  Then Fin.cons (α := fun _ : Fin (n + 2) ↦ X) c a (Fin.last (n + 1)) = a (Fin.last n).
Proof
  Then Fin.cons (α := fun _ : Fin (n + 2) ↦ X) c a (Fin.last (n + 1)) = a (Fin.last n)
    := Fin.cons_last (α := fun _ : Fin (n + 2) ↦ X) c a

end ListPermutationFacts

section MoreListFacts

variable {X Y Z : Type*}

Theorem list_member_cons
  Let a, b ∈ X and l : List X.
  Then a ∈ b :: l ↔ a = b ∨ a ∈ l.
Proof
  Then a ∈ b :: l ↔ a = b ∨ a ∈ l
    := List.mem_cons

Theorem list_member_nil
  Let a ∈ X.
  Then a ∉ ([]).
Proof
  Then a ∉ ([] : List X)
    := List.not_mem_nil

Theorem list_map_compose
  Let l : List X and f : X → Y and g : Y → Z.
  Then (l.map f).map g = l.map (fun x ↦ g (f x)).
Proof
  Then (l.map f).map g = l.map (fun x ↦ g (f x))
    := List.map_map

Theorem list_map_equal
  Let l : List X and f, g : X → Y.
  Suppose ∀ x ∈ l, f x = g x.
  Then l.map f = l.map g.
Proof
  Because ∀ x ∈ l, f x = g x, l.map f = l.map g
    := List.map_congr_left (‹∀ x ∈ l, f x = g x›)

Theorem list_map_append
  Let l, r : List X and f : X → Y.
  Then (l ++ r).map f = l.map f ++ r.map f.
Proof
  Then (l ++ r).map f = l.map f ++ r.map f
    := List.map_append

Theorem list_nil_append
  Let l : List X.
  Then [] ++ l = l.
Proof
  Then [] ++ l = l
    := rfl

Theorem list_append_nil
  Let l : List X.
  Then l ++ [] = l.
Proof
  Then l ++ [] = l
    := List.append_nil l

Theorem list_filterMap_nil
  Let f : X → Option Y.
  Then ([]).filterMap f = [].
Proof
  Then ([] : List X).filterMap f = []
    := rfl

Theorem list_filterMap_none
  Let a ∈ X and l : List X and f : X → Option Y.
  Suppose f a = none.
  Then (a :: l).filterMap f = l.filterMap f.
Proof
  Because f a = none, (a :: l).filterMap f = l.filterMap f
    := List.filterMap_cons_none (‹f a = none›)

Theorem list_filterMap_some
  Let a ∈ X and b ∈ Y and l : List X and f : X → Option Y.
  Suppose f a = some b.
  Then (a :: l).filterMap f = b :: l.filterMap f.
Proof
  Because f a = some b, (a :: l).filterMap f = b :: l.filterMap f
    := List.filterMap_cons_some (‹f a = some b›)

Theorem list_filterMap_append
  Let l, r : List X and f : X → Option Y.
  Then (l ++ r).filterMap f = l.filterMap f ++ r.filterMap f.
Proof
  Then (l ++ r).filterMap f = l.filterMap f ++ r.filterMap f
    := List.filterMap_append

Theorem list_permutation_filterMap
  Let l, r : List X and f : X → Option Y.
  Suppose l.Perm r.
  Then (l.filterMap f).Perm (r.filterMap f).
Proof
  Because l.Perm r, (l.filterMap f).Perm (r.filterMap f)
    := List.Perm.filterMap f (‹l.Perm r›)

end MoreListFacts



noncomputable section
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]

def fixedCoordinatesEquiv (s : Finset α) (v : α → β) :
    {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i ↦ if h : i ∈ s then v i else f ⟨i,h⟩, by
    intro i hi
    simp only [dite_eq_left hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp only [dite_eq_left hi]
      exact (f.property i hi).symm
    · simp only [dite_eq_right hi]
  right_inv f := by
    funext i
    simp only [dite_eq_right i.property]

@[junk_condition]
Theorem card_le_type
  Let I be a set.
  Suppose Fintype I.
  Let s : Finset I.
  Then s.card ≤ Fintype.card I.
Proof
  Then s.card ≤ Fintype.card I, as desired
    := Finset.card_le_univ s

Theorem card_fixedCoordinates
  Let s : Finset α and v : α → β.
  Suppose DecidablePred (fun f : α → β ↦ ∀ i ∈ s, f i = v i).
  Then (Finset.univ.filter fun f : α → β ↦ ∀ i ∈ s, f i = v i).card =
    Fintype.card β ^ (Fintype.card α - s.card).
Proof
  Then (Finset.univ.filter fun f : α → β ↦ ∀ i ∈ s, f i = v i).card =
      Fintype.card β ^ (Fintype.card α - s.card), as desired
    := by rw [← Fintype.card_subtype, Fintype.card_congr (fixedCoordinatesEquiv s v),
      Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

end

Theorem card_biUnion_le_mul
  Let J be a set.
  Let I be a set.
  Let A : Finset J and B : J → Finset I and n ∈ ℕ.
  Suppose DecidableEq I and ∀ j ∈ A, (B j).card ≤ n.
  Then (A.biUnion B).card ≤ A.card ⋅ n.
Proof
  Then (A.biUnion B).card ≤ ∑ j ∈ A, (B j).card
    := Finset.card_biUnion_le
  Then ∑ j ∈ A, (B j).card ≤ ∑ _j ∈ A, n
    := Finset.sum_le_sum ‹∀ j ∈ A, (B j).card ≤ n›
  We have (∑ _j ∈ A, n) = A.card ⋅ n
    := by simp
  Hence (A.biUnion B).card ≤ A.card ⋅ n, as desired
    := by omega



Theorem member_empty
  Let X be a set.
  Let x ∈ X.
  Then x ∉ (∅ : Finset X).
Proof
  Then x ∉ (∅ : Finset X), as desired
    := Finset.notMem_empty x

Theorem member_singleton
  Let X be a set.
  Let x, y ∈ X.
  Suppose DecidableEq X.
  Then x ∈ ({y} : Finset X) ↔ x = y.
Proof
  Then x ∈ ({y} : Finset X) ↔ x = y, as desired
    := Finset.mem_singleton

Theorem member_insert
  Let X be a set.
  Let x, y ∈ X and s : Finset X.
  Suppose DecidableEq X.
  Then x ∈ insert y s ↔ x = y ∨ x ∈ s.
Proof
  Then x ∈ insert y s ↔ x = y ∨ x ∈ s, as desired
    := Finset.mem_insert

Theorem card_filter_le
  Let X be a set.
  Let s : Finset X and p : X → Prop.
  Suppose DecidablePred p.
  Then (s.filter p).card ≤ s.card.
Proof
  Then (s.filter p).card ≤ s.card, as desired
    := Finset.card_filter_le s p

Theorem card_monotone
  Let X be a set.
  Let s, t : Finset X.
  Suppose s ⊆ t.
  Then s.card ≤ t.card.
Proof
  Then s.card ≤ t.card, as desired
    := Finset.card_le_card ‹s ⊆ t›

Theorem member_image
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and f : X → Y and y ∈ Y.
  Suppose DecidableEq Y.
  Then y ∈ s.image f ↔ ∃ x ∈ s, f x = y.
Proof
  Then y ∈ s.image f ↔ ∃ x ∈ s, f x = y, as desired
    := Finset.mem_image

Theorem filter_ext
  Let X be a set.
  Let s : Finset X and p, q : X → Prop.
  Suppose DecidablePred p and DecidablePred q.
  Suppose ∀ x ∈ s, p x ↔ q x.
  Then s.filter p = s.filter q.
Proof
  Then s.filter p = s.filter q, as desired
    := Finset.filter_congr ‹∀ x ∈ s, p x ↔ q x›

Theorem card_image_injective
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and f : X → Y.
  Suppose DecidableEq Y and f is injective.
  Then (s.image f).card = s.card.
Proof
  Then (s.image f).card = s.card, as desired
    := Finset.card_image_of_injective s ‹Function.Injective f›

Theorem card_univ_fin
  Let n ∈ ℕ.
  Then (Finset.univ : Finset (Fin n)).card = n.
Proof
  Then (Finset.univ : Finset (Fin n)).card = n, as desired
    := by simp

Theorem card_fin_function
  Let a, b ∈ ℕ.
  Then (Finset.univ : Finset (Fin a → Fin b)).card = b ^ a.
Proof
  Then (Finset.univ : Finset (Fin a → Fin b)).card = b ^ a, as desired
    := by simp

Theorem card_fin_pair_function
  Let k, r ∈ ℕ.
  Then (Finset.univ : Finset ((Fin k × Fin k) → Fin r)).card = r ^ (k ⋅ k).
Proof
  Then (Finset.univ : Finset ((Fin k × Fin k) → Fin r)).card = r ^ (k ⋅ k), as desired
    := by simp

Theorem exists_outside_of_card_lt
  Let X be a set.
  Let s, t : Finset X.
  Suppose s.card < t.card.
  Then ∃ a ∈ t, a ∉ s.
Proof
  Then ∃ a ∈ t, a ∉ s, as desired
    := Finset.exists_mem_notMem_of_card_lt_card ‹s.card < t.card›

Theorem enumerate_finset
  Let X be a set.
  Let s : Finset X and n ∈ ℕ.
  Suppose s.card = n.
  Then Nonempty (Fin n ≃ s).
Proof
  Then Nonempty (Fin n ≃ s), as desired
    := ⟨(Finset.equivFinOfCardEq ‹s.card = n›).symm⟩

Theorem le_sup
  Let X be a set.
  Let s : Finset X and f : X → ℕ and x ∈ X.
  Suppose x ∈ s.
  Then f x ≤ s.sup f.
Proof
  Then f x ≤ s.sup f, as desired
    := Finset.le_sup ‹x ∈ s›

Theorem sup_le
  Let X be a set.
  Let s : Finset X and f : X → ℕ and n ∈ ℕ.
  Suppose ∀ x ∈ s, f x ≤ n.
  Then s.sup f ≤ n.
Proof
  Then s.sup f ≤ n, as desired
    := Finset.sup_le ‹∀ x ∈ s, f x ≤ n›

Theorem exists_maximum
  Let X be a set.
  Let s : Finset X and f : X → ℕ.
  Suppose s is nonempty.
  Then ∃ x ∈ s, s.sup f = f x.
Proof
  Then ∃ x ∈ s, s.sup f = f x, as desired
    := Finset.exists_mem_eq_sup s ‹s.Nonempty› f

Theorem univ_nonempty
  Let X be a set.
  Suppose Fintype X and Nonempty X.
  Then (Finset.univ : Finset X) is nonempty.
Proof
  Then (Finset.univ : Finset X) is nonempty, as desired
    := Finset.univ_nonempty

Theorem card_positive
  Let X be a set.
  Let s : Finset X.
  Then 0 < s.card ↔ s is nonempty.
Proof
  Then 0 < s.card ↔ s is nonempty, as desired
    := Finset.card_pos

Theorem filter_empty_iff
  Let X be a set.
  Let s : Finset X and p : X → Prop.
  Suppose DecidablePred p.
  Then s.filter p = ∅ ↔ ∀ x ∈ s, ¬ p x.
Proof
  Then s.filter p = ∅ ↔ ∀ x ∈ s, ¬ p x, as desired
    := Finset.filter_eq_empty_iff

Theorem card_zero_iff
  Let X be a set.
  Let s : Finset X.
  Then s.card = 0 ↔ s = ∅.
Proof
  Then s.card = 0 ↔ s = ∅, as desired
    := Finset.card_eq_zero

Theorem card_fin
  Let n ∈ ℕ.
  Then Fintype.card (Fin n) = n.
Proof
  Then Fintype.card (Fin n) = n, as desired
    := Fintype.card_fin n

Theorem card_fin_pair
  Let k ∈ ℕ.
  Then Fintype.card (Fin k × Fin k) = k ⋅ k.
Proof
  Then Fintype.card (Fin k × Fin k) = k ⋅ k, as desired
    := by simp

Theorem member_biUnion
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and f : X → Finset Y and y ∈ Y.
  Suppose DecidableEq Y.
  Then y ∈ s.biUnion f ↔ ∃ x ∈ s, y ∈ f x.
Proof
  Then y ∈ s.biUnion f ↔ ∃ x ∈ s, y ∈ f x, as desired
    := Finset.mem_biUnion

Theorem card_empty
  Let X be a set.
  Then (∅ : Finset X).card = 0.
Proof
  Then (∅ : Finset X).card = 0, as desired
    := Finset.card_empty

Theorem le_sup_of_le
  Let X be a set.
  Let s : Finset X and f : X → ℕ and x ∈ X and n ∈ ℕ.
  Suppose x ∈ s and n ≤ f x.
  Then n ≤ s.sup f.
Proof
  Then n ≤ s.sup f, as desired
    := Finset.le_sup_of_le ‹x ∈ s› ‹n ≤ f x›

Theorem guarded_sup_le
  Let X be a set.
  Let s : Finset X and p : X → Prop and f : X → ℕ and n ∈ ℕ.
  Suppose DecidablePred p and ∀ x ∈ s, p x → f x ≤ n.
  Then s.sup (fun x ↦ if p x then f x else 0) ≤ n.
Proof
  By sup_le, it suffices to show that ∀ x ∈ s, (if p x then f x else 0) ≤ n
    := fun this ↦ sup_le this
  Let x ∈ s
  We consider the cases of p x
  Case p x
    Then f x ≤ n, as desired
      := ‹∀ x ∈ s, p x → f x ≤ n› x ‹x ∈ s› ‹p x›
  Case ¬ p x
    Then 0 ≤ n, as desired
      := by omega

Theorem finite_set_induction
  Let X be a set.
  Let p : Finset X → Prop.
  Suppose DecidableEq X and p ∅.
  Suppose ∀ i s, i ∉ s → p s → p (insert i s).
  Then ∀ s, p s.
Proof
  Let s : Finset X
  Then p s, as desired
    := Finset.induction_on s ‹p ∅› ‹∀ i s, i ∉ s → p s → p (insert i s)›

@[junk_condition]
Theorem fin_injective_choose_bound
  Let n, k ∈ ℕ and v : Fin n → Fin k.
  Suppose v is injective.
  Then n.choose 2 ≤ k ⋅ k.
Proof
  We have Fintype.card (Fin n) ≤ Fintype.card (Fin k)
    := Fintype.card_le_of_injective v ‹Function.Injective v›
  We have n ≤ k
    := by simp only [Fintype.card_fin] at this; exact this
  We have n.choose 2 ≤ n ^ 2
    := Nat.choose_le_pow n 2
  Then n.choose 2 ≤ k ⋅ k, as desired
    := by nlinarith



Theorem fin_reverse_lt_last
  Let H ∈ ℕ and q : Fin H.
  Then (Fin.rev q).castSucc < Fin.last H.
Proof
  Then (Fin.rev q).castSucc < Fin.last H, as desired
    := Fin.castSucc_lt_last _

Theorem fin_reverse_antitone
  Let H ∈ ℕ and q, q' : Fin H.
  Suppose q ≤ q'.
  Then (Fin.rev q').castSucc ≤ (Fin.rev q).castSucc.
Proof
  Then (Fin.rev q').castSucc ≤ (Fin.rev q).castSucc, as desired
    := Fin.rev_le_rev.mpr ‹q ≤ q'›

Theorem fin_reverse_strict
  Let H ∈ ℕ and q, q' : Fin H.
  Suppose q < q'.
  Then (Fin.rev q').castSucc < (Fin.rev q).castSucc.
Proof
  Then (Fin.rev q').castSucc < (Fin.rev q).castSucc, as desired
    := Fin.rev_lt_rev.mpr ‹q < q'›

Theorem card_product_type
  Let X be a set.
  Let Y be a set.
  Suppose Fintype X and Fintype Y.
  Then Fintype.card (X × Y) = Fintype.card X ⋅ Fintype.card Y.
Proof
  Then Fintype.card (X × Y) = Fintype.card X ⋅ Fintype.card Y, as desired
    := Fintype.card_prod X Y

Theorem member_map
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and f : Function.Embedding X Y and y ∈ Y.
  Then y ∈ s.map f ↔ ∃ x ∈ s, f x = y.
Proof
  Then y ∈ s.map f ↔ ∃ x ∈ s, f x = y, as desired
    := Finset.mem_map

Theorem card_map
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and f : Function.Embedding X Y.
  Then (s.map f).card = s.card.
Proof
  Then (s.map f).card = s.card, as desired
    := Finset.card_map f

Theorem card_product
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and t : Finset Y.
  Then (s.product t).card = s.card ⋅ t.card.
Proof
  Then (s.product t).card = s.card ⋅ t.card, as desired
    := Finset.card_product s t

Theorem card_at_most_one
  Let X be a set.
  Let s : Finset X.
  Suppose ∀ i ∈ s, ∀ j ∈ s, i = j.
  Then s.card ≤ 1.
Proof
  Then s.card ≤ 1, as desired
    := Finset.card_le_one.mpr ‹∀ i ∈ s, ∀ j ∈ s, i = j›

Theorem card_union_le
  Let X be a set.
  Let s, t : Finset X.
  Suppose DecidableEq X.
  Then (s ∪ t).card ≤ s.card + t.card.
Proof
  Then (s ∪ t).card ≤ s.card + t.card, as desired
    := Finset.card_union_le s t

Theorem member_sdiff
  Let X be a set.
  Let s, t : Finset X and x ∈ X.
  Suppose DecidableEq X.
  Then x ∈ (SDiff.sdiff s t) ↔ x ∈ s ∧ x ∉ t.
Proof
  Then x ∈ (SDiff.sdiff s t) ↔ x ∈ s ∧ x ∉ t, as desired
    := Finset.mem_sdiff

Theorem sdiff_subset
  Let X be a set.
  Let s, t : Finset X.
  Suppose DecidableEq X.
  Then (SDiff.sdiff s t) ⊆ s.
Proof
  Then (SDiff.sdiff s t) ⊆ s, as desired
    := Finset.sdiff_subset

Theorem singleton_of_card_one
  Let X be a set.
  Let s : Finset X and a ∈ X.
  Suppose DecidableEq X and s.card = 1 and a ∈ s.
  Then s = {a}.
Proof
  We claim that ∀ x ∈ s, x = a
    Let x ∈ s
    Then x = a, as desired
      := Finset.card_le_one.mp (by omega) x ‹x ∈ s› a ‹a ∈ s›
  Then s = {a}, as desired
    := Finset.eq_singleton_iff_unique_mem.mpr ⟨‹a ∈ s›, this⟩

Theorem empty_iff_forall_not_member
  Let X be a set.
  Let s : Finset X.
  Then s = ∅ ↔ ∀ x, x ∉ s.
Proof
  Then s = ∅ ↔ ∀ x, x ∉ s, as desired
    := Finset.eq_empty_iff_forall_notMem



Theorem member_map_equiv
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and e : X ≃ Y and y ∈ Y.
  Then y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s.
Proof
  Then y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s, as desired
    := Finset.mem_map_equiv

Theorem map_singleton
  Let X be a set.
  Let Y be a set.
  Let e : Function.Embedding X Y and x ∈ X.
  Then ({x} : Finset X).map e = {e x}.
Proof
  Then ({x} : Finset X).map e = {e x}, as desired
    := Finset.map_singleton e x

Theorem map_nonempty
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and e : Function.Embedding X Y.
  Suppose s is nonempty.
  Then (s.map e) is nonempty.
Proof
  Then (s.map e) is nonempty, as desired
    := Finset.Nonempty.map ‹s.Nonempty›

Theorem disjoint_map_iff
  Let X be a set.
  Let Y be a set.
  Let s, t : Finset X and e : Function.Embedding X Y.
  Then Disjoint (s.map e) (t.map e) ↔ Disjoint s t.
Proof
  Then Disjoint (s.map e) (t.map e) ↔ Disjoint s t, as desired
    := Finset.disjoint_map e

Theorem card_subtype
  Let X be a set.
  Let s : Finset X.
  Then Fintype.card s = s.card.
Proof
  Then Fintype.card s = s.card, as desired
    := Fintype.card_coe s

Theorem card_unit
  Fintype.card Unit = 1.
Proof
  Then Fintype.card Unit = 1, as desired
    := Fintype.card_unique

Theorem card_univ
  Let X be a set.
  Suppose Fintype X.
  Then (Finset.univ : Finset X).card = Fintype.card X.
Proof
  Then (Finset.univ : Finset X).card = Fintype.card X, as desired
    := Finset.card_univ

Theorem singleton_nonempty
  Let X be a set.
  Let x ∈ X.
  Then ({x} : Finset X) is nonempty.
Proof
  Then ({x} : Finset X) is nonempty, as desired
    := Finset.singleton_nonempty x

Theorem disjoint_singletons
  Let X be a set.
  Let x, y ∈ X.
  Suppose DecidableEq X and x ≠ y.
  Then Disjoint ({x} : Finset X) {y}.
Proof
  Then Disjoint ({x} : Finset X) {y}, as desired
    := Finset.disjoint_singleton.mpr ‹x ≠ y›

Theorem product_nonempty
  Let X be a set.
  Let Y be a set.
  Let s : Finset X and t : Finset Y.
  Suppose s is nonempty.
  Suppose t is nonempty.
  Then (s ×ˢ t) is nonempty.
Proof
  Choose x ∈ X such that x ∈ s
    := ‹s.Nonempty›
  Choose y ∈ Y such that y ∈ t
    := ‹t.Nonempty›
  Then (s ×ˢ t) is nonempty, as desired
    := ⟨(x, y), Finset.mem_product.mpr ⟨‹x ∈ s›, ‹y ∈ t›⟩⟩

Theorem pairwise_products
  Let X be a set.
  Let Y be a set.
  Let P be a set.
  Let Q be a set.
  Let C : P → Finset X and D : Q → Finset Y.
  Suppose Pairwise (fun p p' ↦ Disjoint (C p) (C p')).
  Suppose Pairwise (fun q q' ↦ Disjoint (D q) (D q')).
  Then Pairwise (fun p q : P × Q ↦ Disjoint (C p.1 ×ˢ D p.2) (C q.1 ×ˢ D q.2)).
Proof
  Let p, q ∈ P × Q
  Suppose p ≠ q
  It suffices to show that ∀ x ∈ C p.1 ×ˢ D p.2, x ∉ C q.1 ×ˢ D q.2
    := Finset.disjoint_left.mpr
  Let x ∈ C p.1 ×ˢ D p.2
  Suppose x ∈ C q.1 ×ˢ D q.2
  We have x.1 ∈ C p.1 ∧ x.2 ∈ D p.2
    := Finset.mem_product.mp ‹x ∈ C p.1 ×ˢ D p.2›
  We have x.1 ∈ C q.1 ∧ x.2 ∈ D q.2
    := Finset.mem_product.mp ‹x ∈ C q.1 ×ˢ D q.2›
  We consider the cases of p.1 = q.1
  Case p.1 = q.1
    We claim that p.2 ≠ q.2
      Suppose p.2 = q.2
      We have p = q
        := Prod.ext ‹p.1 = q.1› ‹p.2 = q.2›
      This is a contradiction
    Because Pairwise (fun q q' ↦ Disjoint (D q) (D q')), Disjoint (D p.2) (D q.2), since p.2 ≠ q.2
      := (‹Pairwise (fun q q' ↦ Disjoint (D q) (D q'))›) this
    Then x.2 ∉ D q.2, a contradiction
      := Finset.disjoint_left.mp this ‹x.1 ∈ C p.1 ∧ x.2 ∈ D p.2›.2
  Case p.1 ≠ q.1
    Because Pairwise (fun p p' ↦ Disjoint (C p) (C p')), Disjoint (C p.1) (C q.1), since p.1 ≠ q.1
      := (‹Pairwise (fun p p' ↦ Disjoint (C p) (C p'))›) ‹p.1 ≠ q.1›
    Then x.1 ∉ C q.1, a contradiction
      := Finset.disjoint_left.mp this ‹x.1 ∈ C p.1 ∧ x.2 ∈ D p.2›.1

Theorem embedding_apply
  Let X be a set.
  Let Y be a set.
  Let e : X ≃ Y and x ∈ X.
  Then e.toEmbedding x = e x.
Proof
  Then e.toEmbedding x = e x, as desired
    := rfl

Theorem withBot_coe_less
  Let m, n ∈ ℕ.
  Suppose m < n.
  Then m < (n : WithBot ℕ).
Proof
  Because m < n, m < (n : WithBot ℕ), as desired
    := WithBot.coe_lt_coe.mpr (‹m < n›)

Theorem withBot_bottom_less
  Let n ∈ ℕ.
  Then (⊥) < (n : WithBot ℕ).
Proof
  Then (⊥) < (n : WithBot ℕ), as desired
    := WithBot.bot_lt_coe n

Theorem withBot_coe_le_iff
  Let m, n ∈ ℕ.
  Then m ≤ (n : WithBot ℕ) ↔ m ≤ n.
Proof
  Then m ≤ (n : WithBot ℕ) ↔ m ≤ n, as desired
    := WithBot.coe_le_coe

Theorem withBot_coe_add
  Let m, n ∈ ℕ.
  Then m + (n : WithBot ℕ) = ((m + n : ℕ)).
Proof
  Then m + (n : WithBot ℕ) = ((m + n : ℕ)), as desired
    := rfl

Theorem withBot_le_not_gt
  Let a, b ∈ WithBot ℕ.
  Suppose a ≤ b.
  Then ¬ b < a.
Proof
  Because a ≤ b, ¬ b < a, as desired
    := not_lt_of_ge (‹a ≤ b›)

Theorem withBot_le_antisymm
  Let a, b ∈ WithBot ℕ.
  Suppose a ≤ b.
  Suppose b ≤ a.
  Then a = b.
Proof
  Because a ≤ b, a = b, as desired, since b ≤ a
    := le_antisymm (‹a ≤ b›) (‹b ≤ a›)

Theorem withBot_le_transitive
  Let a, b, c ∈ WithBot ℕ.
  Suppose a ≤ b.
  Suppose b ≤ c.
  Then a ≤ c.
Proof
  Because a ≤ b, a ≤ c, as desired, since b ≤ c
    := le_trans (‹a ≤ b›) (‹b ≤ c›)



Theorem list_enumeration
  Let X be a set.
  Let l ∈ List X.
  Then List.ofFn l.get = l.
Proof
  Then List.ofFn l.get = l, as desired
    := List.ofFn_get l

Theorem sublist_distinct
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X and l ∈ List X.
  Suppose f is injective.
  Suppose l.Sublist (List.ofFn f).
  Then l.get is injective.
Proof
  Because f is injective, (List.ofFn f).Nodup
    := List.nodup_ofFn.mpr (‹Function.Injective f›)
  By this, l.get is injective, as desired
    := ((‹l.Sublist (List.ofFn f)›).nodup this).injective_get

Theorem distinct_enumeration
  Let X be a set.
  Let n ∈ ℕ and f : Fin n → X.
  Suppose f is injective.
  Then (List.ofFn f).Nodup.
Proof
  Because f is injective, (List.ofFn f).Nodup, as desired
    := List.nodup_ofFn.mpr (‹Function.Injective f›)



Theorem member_erase
  Let X be a set.
  Suppose DecidableEq X.
  Let S : Finset X and x, y ∈ X.
  Then x ∈ S.erase y ↔ x ≠ y ∧ x ∈ S.
Proof
  Then x ∈ S.erase y ↔ x ≠ y ∧ x ∈ S
    := Finset.mem_erase



Theorem filter_card_zero
  Let X be a set.
  Let S : Finset X and p : X → Prop.
  Suppose DecidablePred p.
  Then (S.filter p).card = 0 ↔ ∀ x ∈ S, ¬ p x.
Proof
  Then (S.filter p).card = 0 ↔ ∀ x ∈ S, ¬ p x, as desired
    := Finset.card_filter_eq_zero_iff

Theorem filtered_tuple_indices
  Let X be a set.
  Let m, n ∈ ℕ and s : Fin m → X and t : Fin n → X and p : X → Bool.
  Suppose List.ofFn s = (List.ofFn t).filter p.
  Then ∃ q : Fin m → Fin n, q is injective ∧
    (∀ k, t (q k) = s k) ∧ ∀ i, p (t i) = true ↔ i ∈ Set.range q.
Proof
  Define positions = (List.finRange n).filter (p ∘ t)
  Because List.ofFn s = (List.ofFn t).filter p, positions.map t = List.ofFn s
    := by rw [(‹List.ofFn s = (List.ofFn t).filter p›), List.ofFn_eq_map, List.filter_map]
  Hence (positions.map t).length = (List.ofFn s).length
    := congrArg List.length this
  Hence positions.length = m
    := by simp only [List.length_map, List.length_ofFn] at this; exact this
  We have m = positions.length
    := this.symm
  Substituting positions.length for m
    := this
  We have positions.Nodup
    := (List.nodup_finRange n).filter (p ∘ t)
  Hence positions.get is injective
    := this.injective_get
  We have List.ofFn (t ∘ positions.get) = List.ofFn s
    := by rw [← List.map_ofFn, List.ofFn_get]; exact ‹positions.map t = List.ofFn s›
  Hence t ∘ positions.get = s
    := List.ofFn_injective this
  We claim that (∀ k, t (positions.get k) = s k)
    Let k ∈ Fin positions.length
    Then t (positions.get k) = s k
      := congrFun ‹t ∘ positions.get = s› k
  We claim that (∀ i, p (t i) = true ↔ i ∈ Set.range positions.get)
    Let i ∈ Fin n
    We have i ∈ positions ↔ p (t i) = true
      := by simp only [positions, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply]
    Then p (t i) = true ↔ i ∈ Set.range positions.get
      := this.symm.trans List.mem_iff_get
  Take positions.get
  Then positions.get is injective ∧
      (∀ k, t (positions.get k) = s k) ∧ ∀ i, p (t i) = true ↔ i ∈ Set.range positions.get
    := ⟨‹Function.Injective positions.get›, ‹∀ k, t (positions.get k) = s k›, this⟩

Theorem filtered_tuple_exists
  Let X be a set.
  Let n ∈ ℕ and t : Fin n → X and p : X → Bool.
  Then ∃ m : ℕ, ∃ s : Fin m → X, (∀ k, p (s k) = true) ∧
    List.ofFn s = (List.ofFn t).filter p ∧
      m = (Finset.univ.filter (fun k ↦ p (t k) = true)).card.
Proof
  Define positions = (List.finRange n).filter (p ∘ t)
  Define values = (List.ofFn t).filter p
  We have positions.map t = values
    := by simp only [values, positions, List.ofFn_eq_map, List.filter_map, Function.comp_def]
  Hence (positions.map t).length = values.length
    := congrArg List.length this
  Hence positions.length = values.length
    := by simp only [List.length_map] at this; exact this
  We claim that (∀ k, k ∈ positions.toFinset ↔ k ∈ Finset.univ.filter (fun i ↦ p (t i) = true))
    Let k ∈ Fin n
    Then k ∈ positions.toFinset ↔ k ∈ Finset.univ.filter (fun i ↦ p (t i) = true)
      := by simp only [List.mem_toFinset, positions, List.mem_filter, List.mem_finRange,
        Function.comp_apply, Finset.mem_filter, Finset.mem_univ]
  Hence positions.toFinset = Finset.univ.filter (fun i ↦ p (t i) = true),
      and call this indices
    := Finset.ext this
  We have positions.Nodup
    := (List.nodup_finRange n).filter (p ∘ t)
  Hence positions.toFinset.card = positions.length
    := List.toFinset_card_of_nodup this
  By indices, values.length = (Finset.univ.filter (fun i ↦ p (t i) = true)).card,
      and call this length
    := by rw [← ‹positions.length = values.length›, ← this, indices]
  We claim that (∀ k, p (values.get k) = true)
    Let k ∈ Fin values.length
    We have values.get k ∈ values
      := values.get_mem k
    Then p (values.get k) = true
      := (List.mem_filter.mp this).2
  Take values.length
  Take values.get
  By length, (∀ k, p (values.get k) = true) ∧
      List.ofFn values.get = (List.ofFn t).filter p ∧
        values.length = (Finset.univ.filter (fun k ↦ p (t k) = true)).card, as desired
    := ⟨this, List.ofFn_get values, length⟩

section OrderedTuples

variable {A : Type*}
Throughout, suppose A is linearly ordered.

Theorem descending_permutation
  Let n ∈ ℕ and f : Fin n → A.
  Then ∃ e : Equiv.Perm (Fin n), ∀ i j, i ≤ j → f (e j) ≤ f (e i).
Proof
  Take Tuple.sort (OrderDual.toDual ∘ f)
  Let i, j ∈ Fin n
  Suppose i ≤ j
  Then f (Tuple.sort (OrderDual.toDual ∘ f) j) ≤ f (Tuple.sort (OrderDual.toDual ∘ f) i), as desired
    := Tuple.monotone_sort (OrderDual.toDual ∘ f) this

Theorem tuple_fiber_card
  Let n ∈ ℕ and f : Fin n → A and a ∈ A.
  Then (Finset.univ.filter (fun k ↦ f k = a)).card = (List.ofFn f).count a.
Proof
  We have (Finset.univ.filter (fun k ↦ (List.Vector.ofFn f).get k = a)).card =
      (List.Vector.ofFn f).toList.count a
    := (List.Vector.count_toList a (List.Vector.ofFn f)).symm
  Then (Finset.univ.filter (fun k ↦ f k = a)).card = (List.ofFn f).count a, as desired
    := by simp only [List.Vector.get_ofFn, List.Vector.toList_ofFn] at this; exact this

Theorem descending_equal_of_fiber_cards
  Let n ∈ ℕ and f, g : Fin n → A.
  Suppose ∀ i j, i ≤ j → f j ≤ f i.
  Suppose ∀ i j, i ≤ j → g j ≤ g i.
  Suppose ∀ a, (Finset.univ.filter (fun k ↦ f k = a)).card =
    (Finset.univ.filter (fun k ↦ g k = a)).card.
  Then f = g.
Proof
  We claim that (∀ a, (List.ofFn f).count a = (List.ofFn g).count a)
    Let a ∈ A
    By tuple_fiber_card, (List.ofFn f).count a = (List.ofFn g).count a,
        since ∀ b, (Finset.univ.filter (fun k ↦ f k = b)).card =
          (Finset.univ.filter (fun k ↦ g k = b)).card
      := by rw [← tuple_fiber_card f a, ← tuple_fiber_card g a]; exact (‹∀ a, (Finset.univ.filter (fun k ↦ f k = a)).card = (Finset.univ.filter (fun k ↦ g k = a)).card›) a
  We have (List.ofFn f).Perm (List.ofFn g)
    := List.perm_iff_count.mpr this
  Because (∀ i j, i ≤ j → g j ≤ g i) ∧ (List.ofFn f).Perm (List.ofFn g),
      List.ofFn f = List.ofFn g, since ∀ i j, i ≤ j → f j ≤ f i
    := (‹(∀ i j, i ≤ j → g j ≤ g i) ∧ (List.ofFn f).Perm (List.ofFn g)›).2.eq_of_pairwise'
      (show Antitone f from (‹∀ i j, i ≤ j → f j ≤ f i›)).sortedGE_ofFn.pairwise
      (show Antitone g from (‹(∀ i j, i ≤ j → g j ≤ g i) ∧ (List.ofFn f).Perm (List.ofFn g)›).1).sortedGE_ofFn.pairwise
  Thus f = g, as desired
    := List.ofFn_injective this

Theorem descending_filter
  Let m, n ∈ ℕ and s : Fin m → A and t : Fin n → A and p : A → Bool.
  Suppose ∀ i j, i ≤ j → t j ≤ t i.
  Suppose List.ofFn s = (List.ofFn t).filter p.
  Then ∀ i j, i ≤ j → s j ≤ s i.
Proof
  Because ∀ i j, i ≤ j → t j ≤ t i, (List.ofFn t).Pairwise (fun a b ↦ b ≤ a)
    := (show Antitone t from (‹∀ i j, i ≤ j → t j ≤ t i›)).sortedGE_ofFn.pairwise
  We have ((List.ofFn t).filter p).Pairwise (fun a b ↦ b ≤ a)
    := this.filter p
  Because List.ofFn s = (List.ofFn t).filter p, (List.ofFn s).Pairwise (fun a b ↦ b ≤ a)
    := by rw [(‹List.ofFn s = (List.ofFn t).filter p›)]; exact this
  Hence ∀ i j : Fin m, i < j → s j ≤ s i, and call this strict_indices
    := fun _ _ h ↦ List.pairwise_ofFn.mp this h
  Let i, j ∈ Fin m
  Suppose i ≤ j
  We consider the cases of i = j
  Case i = j
    Then s j ≤ s i, as desired
      := by rw [this]
  Case i ≠ j
    We have i < j
      := lt_of_le_of_ne ‹i ≤ j› this
    By strict_indices, s j ≤ s i, as desired
      := strict_indices i j this

end OrderedTuples

Theorem prefix_embedding
  Let k, m ∈ ℕ.
  Suppose k ≤ m.
  Then ∃ q : Fin k → Fin m, q is injective ∧
    (∀ i, (q i).val = i.val) ∧ ∀ j, j ∈ Set.range q ↔ j.val < k.
Proof
  Choose q ∈ Fin k → Fin m such that ∀ i, (q i).val = i.val
    := ⟨Fin.castLE ‹k ≤ m›, fun _ ↦ rfl⟩
  We claim that q is injective, and call this injective
    Let i, j ∈ Fin k
    Suppose q i = q j
    Hence i.val = j.val
      := by
        rw [← ‹∀ i, (q i).val = i.val› i, ← ‹∀ i, (q i).val = i.val› j]
        exact congrArg (fun a : Fin m ↦ a.val) this
    Thus i = j, as desired
      := Fin.ext this
  We claim that (∀ j, j ∈ Set.range q ↔ j.val < k), and call this range
    Let j ∈ Fin m
    First suppose j ∈ Set.range q
      Choose i ∈ Fin k such that q i = j
        := this
      Then j.val < k
        := by rw [← this, ‹∀ i, (q i).val = i.val›]; exact i.isLt
    Conversely, suppose j.val < k
      Choose i ∈ Fin k such that i.val = j.val
        := ⟨⟨j.val, this⟩, rfl⟩
      Hence q i = j
        := Fin.ext (by rw [‹∀ i, (q i).val = i.val›]; exact this)
      Then j ∈ Set.range q
        := ⟨i, this⟩
  Take q
  By injective and range,
      q is injective ∧ (∀ i, (q i).val = i.val) ∧ ∀ j, j ∈ Set.range q ↔ j.val < k, as desired
    := ⟨injective, ‹∀ i, (q i).val = i.val›, range⟩

Theorem filtered_tuple_all
  Let n ∈ ℕ and t : Fin n → ℝ and p : ℝ → Bool.
  Suppose ∀ k, p (t k) = true.
  Then (List.ofFn t).filter p = List.ofFn t.
Proof
  We claim that (∀ a ∈ List.ofFn t, p a = true)
    Let a ∈ List.ofFn t
    Choose k ∈ Fin n such that t k = a, and call this index
      := List.mem_ofFn.mp ‹a ∈ List.ofFn t›
    Because ∀ k, p (t k) = true, p a = true, as desired using index
      := by rw [← index]; exact (‹∀ k, p (t k) = true›) k
  Thus (List.ofFn t).filter p = List.ofFn t, as desired
    := List.filter_eq_self.mpr this



Theorem sublist_constant
  Let X be a set.
  Let l ∈ List X and n ∈ ℕ and a ∈ X.
  Suppose l.Sublist (List.replicate n a).
  Then ∃ m, m ≤ n ∧ l = List.replicate m a.
Proof
  Then ∃ m, m ≤ n ∧ l = List.replicate m a, as desired
    := List.sublist_replicate_iff.mp ‹l.Sublist (List.replicate n a)›

Theorem list_of_constant
  Let X be a set.
  Let n ∈ ℕ and a ∈ X.
  Then List.ofFn (fun _ : Fin n ↦ a) = List.replicate n a.
Proof
  Then List.ofFn (fun _ : Fin n ↦ a) = List.replicate n a, as desired
    := List.ofFn_const n a

Theorem ordered_complement_card
  Let n, r ∈ ℕ and e ∈ Fin r → Fin n and P ∈ Fin n → Prop.
  Suppose DecidablePred P.
  Suppose e is strictly increasing.
  Suppose ∀ j, j ∈ Set.range e ↔ P j.
  Then r + (Finset.univ.filter (fun k ↦ ¬ P k)).card = n.
Proof
  We have e is injective
    := ‹StrictMono e›.injective
  We have (Finset.univ.image e).card = r
    := by rw [Finset.card_image_of_injective Finset.univ this, Finset.card_fin]
  We claim that ∀ k, k ∈ Finset.univ.image e ↔ k ∈ Finset.univ.filter P
    Let k ∈ Fin n
    Then k ∈ Finset.univ.image e ↔ k ∈ Finset.univ.filter P, as desired
      := by simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]; exact ‹∀ j, j ∈ Set.range e ↔ P j› k
  We have Finset.univ.image e = Finset.univ.filter P
    := Finset.ext this
  Then (Finset.univ.filter P).card = r
    := by rw [← this]; exact ‹(Finset.univ.image e).card = r›
  Then r + (Finset.univ.filter (fun k ↦ ¬ P k)).card = n, as desired
    := by rw [← this, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

Theorem positive_of_index_exists
  Let n ∈ ℕ.
  Let P ∈ Fin n → Prop.
  Suppose ∃ i, P i.
  Then 0 < n.
Proof
  Then 0 < n, as desired
    := Fin.pos_iff_nonempty.mpr ‹∃ i, P i›.nonempty



section FinitePermutations

variable {X Y : Type*} [DecidableEq X]

Theorem permutation_induction
  Suppose Fintype X.
  Let σ ∈ Equiv.Perm X and P : Equiv.Perm X → Prop.
  Suppose P 1.
  Suppose ∀ τ : Equiv.Perm X, ∀ j k : X, j ≠ k → P τ → P (τ ⋅ Equiv.swap j k).
  Then P σ.
Proof
  Because P 1, P σ,
      since ∀ τ : Equiv.Perm X, ∀ j k : X, j ≠ k → P τ → P (τ ⋅ Equiv.swap j k)
    := Equiv.Perm.swap_induction_on' σ (‹P 1›) (‹∀ τ : Equiv.Perm X, ∀ j k : X, j ≠ k → P τ → P (τ ⋅ Equiv.swap j k)›)

Theorem compose_swap
  Let f : X → Y and j, k ∈ X.
  Suppose j ≠ k.
  Then (fun i ↦ f (Equiv.swap j k i)) = Function.update (Function.update f j (f k)) k (f j).
Proof
  We have f ∘ Equiv.swap j k = Function.update (Function.update f k (f j)) j (f k)
    := Equiv.comp_swap_eq_update j k f
  Then (fun i ↦ f (Equiv.swap j k i)) = Function.update (Function.update f j (f k)) k (f j)
    := by rw [Function.update_comm ‹j ≠ k› (f k) (f j) f]; exact this

omit [DecidableEq X] in

Theorem permutation_bijective
  Let σ ∈ Equiv.Perm X.
  Then (fun i ↦ σ i) is a bijection.
Proof
  Then (fun i ↦ σ i) is a bijection
    := σ.bijective

omit [DecidableEq X] in

Theorem permutation_of_bijective
  Let σ : X → X.
  Suppose σ is a bijection.
  Then ∃ τ : Equiv.Perm X, ∀ i, τ i = σ i.
Proof
  Then ∃ τ : Equiv.Perm X, ∀ i, τ i = σ i
    := ⟨Equiv.ofBijective σ ‹Function.Bijective σ›, fun _ ↦ rfl⟩

end FinitePermutations



section TupleUpdates

variable {A B : Type*}

Theorem tuple_cons_update
  Let n ∈ ℕ and x, y ∈ A and v : Fin n → A and k ∈ Fin n.
  Then Fin.cons (α := fun _ ↦ A) x (Function.update v k y) = Function.update (Fin.cons (α := fun _ ↦ A) x v) k.succ y.
Proof
  Then Fin.cons (α := fun _ ↦ A) x (Function.update v k y) = Function.update (Fin.cons (α := fun _ ↦ A) x v) k.succ y
    := Fin.cons_update (α := fun _ ↦ A) x v k y

Theorem tuple_update_zero
  Let n ∈ ℕ and x, y ∈ A and v : Fin n → A.
  Then Function.update (Fin.cons (α := fun _ ↦ A) x v) 0 y = Fin.cons (α := fun _ ↦ A) y v.
Proof
  Then Function.update (Fin.cons (α := fun _ ↦ A) x v) 0 y = Fin.cons (α := fun _ ↦ A) y v
    := Fin.update_cons_zero (α := fun _ ↦ A) x v y

Theorem tuple_cons_tail
  Let n ∈ ℕ and v : Fin (n + 1) → A.
  Then Fin.cons (α := fun _ ↦ A) (v 0) (fun k ↦ v k.succ) = v.
Proof
  Then Fin.cons (α := fun _ ↦ A) (v 0) (fun k ↦ v k.succ) = v
    := Fin.cons_self_tail v

Theorem tuple_map_cons
  Let n ∈ ℕ and f : A → B and x ∈ A and v : Fin n → A.
  Then (fun k ↦ f (Fin.cons (α := fun _ ↦ A) x v k)) = Fin.cons (α := fun _ ↦ B) (f x) (fun k ↦ f (v k)).
Proof
  Define w = fun k ↦ f (Fin.cons (α := fun _ ↦ A) x v k)
  We have Fin.cons (α := fun _ ↦ B) (w 0) (fun k ↦ w k.succ) = w
    := Fin.cons_self_tail w
  Then (fun k ↦ f (Fin.cons (α := fun _ ↦ A) x v k)) = Fin.cons (α := fun _ ↦ B) (f x) (fun k ↦ f (v k))
    := this.symm

Theorem empty_tuple_equal
  Let v, w : Fin 0 → A.
  Then v = w.
Proof
  Then v = w
    := Subsingleton.elim v w

end TupleUpdates

Theorem nonbijective_collision
  Let n ∈ ℕ and f : Fin n → Fin n.
  Suppose ¬ (f is a bijection).
  Then ∃ j k, f j = f k ∧ j ≠ k.
Proof
  We have ¬ (f is injective)
    := mt Finite.injective_iff_bijective.mp ‹¬ Function.Bijective f›
  Then ∃ j k, f j = f k ∧ j ≠ k
    := Function.not_injective_iff.mp this


section PermutationFunctions

variable {A B : Type*}

Theorem tuple_map_update
  Let n ∈ ℕ and g : Fin n → A → B and v : Fin n → A and k ∈ Fin n and x ∈ A.
  Then (fun i ↦ g i (Function.update v k x i)) = Function.update (fun i ↦ g i (v i)) k (g k x).
Proof
  We claim that (∀ i, g i (Function.update v k x i) = Function.update (fun i ↦ g i (v i)) k (g k x) i)
    Let i ∈ Fin n
    We consider the cases i = k and i ≠ k
      := Classical.em (i = k)
    Case i = k
      Then g i (Function.update v k x i) = Function.update (fun i ↦ g i (v i)) k (g k x) i
        := by rw [‹i = k›, Function.update_self, Function.update_self]
    Case i ≠ k
      Then g i (Function.update v k x i) = Function.update (fun i ↦ g i (v i)) k (g k x) i
        := by rw [Function.update_of_ne ‹i ≠ k›, Function.update_of_ne ‹i ≠ k›]
  Then (fun i ↦ g i (Function.update v k x i)) = Function.update (fun i ↦ g i (v i)) k (g k x)
    := funext this

Theorem swap_keeps_equal
  Let n ∈ ℕ and v : Fin n → A and j, k ∈ Fin n.
  Suppose v j = v k.
  Then (fun i ↦ v (Equiv.swap j k i)) = v.
Proof
  We have v ∘ Equiv.swap j k = Function.update (Function.update v k (v j)) j (v k)
    := Equiv.comp_swap_eq_update j k v
  Then (fun i ↦ v (Equiv.swap j k i)) = v
    := by rw [‹v j = v k›, Function.update_eq_self, ← ‹v j = v k›, Function.update_eq_self] at this; exact this

Theorem permutation_swap_equiv
  Let n ∈ ℕ and j, k ∈ Fin n.
  Then ∃ E : Equiv.Perm {f : Fin n → Fin n // f is a bijection},
    ∀ σ i, (E σ).val i = σ.val (Equiv.swap j k i).
Proof
  We claim that (∀ σ : {f : Fin n → Fin n // f is a bijection},
      (σ.val ∘ Equiv.swap j k) is a bijection)
    Let σ ∈ {f : Fin n → Fin n // f is a bijection}
    We have (Equiv.swap j k) is a bijection
      := (Equiv.swap j k).bijective
    Then (σ.val ∘ Equiv.swap j k) is a bijection
      := σ.property.comp this
  Define S = fun σ : {f : Fin n → Fin n // f is a bijection} ↦
    (⟨σ.val ∘ Equiv.swap j k, this σ⟩ : {f : Fin n → Fin n // f is a bijection})
  We have ∀ σ i, (S σ).val i = σ.val (Equiv.swap j k i), and call this applySwap
    := fun _ _ ↦ rfl
  We claim that (∀ σ, S (S σ) = σ)
    Let σ ∈ {f : Fin n → Fin n // f is a bijection}
    We claim that (∀ i, (S (S σ)).val i = σ.val i)
      Let i ∈ Fin n
      By applySwap, (S (S σ)).val i = σ.val i
        := by rw [applySwap, applySwap, Equiv.swap_apply_self]
    Then (S (S σ)).val = σ.val
      := funext this
    Then S (S σ) = σ
      := Subtype.ext this
  Choose E ∈ Equiv.Perm {f : Fin n → Fin n // f is a bijection} such that ∀ σ, E σ = S σ
    := ⟨⟨S, S, this, this⟩, fun _ ↦ rfl⟩
  Take E
  Let σ ∈ {f : Fin n → Fin n // f is a bijection}
  Let i ∈ Fin n
  By applySwap, (E σ).val i = σ.val (Equiv.swap j k i), as desired
    := by rw [‹∀ σ, E σ = S σ›, applySwap]

end PermutationFunctions



Theorem index_finite_family
  Let m ∈ ℕ and n : Fin m → ℕ.
  Then Nonempty (Fin (∏ k, n k) ≃ ((k : Fin m) → Fin (n k))).
Proof
  We have Fintype.card (Fin (∏ k, n k)) = Fintype.card ((k : Fin m) → Fin (n k))
    := by rw [Fintype.card_fin, Fintype.card_pi]; simp only [Fintype.card_fin]
  Hence Nonempty (Fin (∏ k, n k) ≃ ((k : Fin m) → Fin (n k)))
    := ⟨Fintype.equivOfCardEq this⟩

Theorem card_finite_family
  Let m, N ∈ ℕ and n : Fin m → ℕ and e : Fin N ≃ ((k : Fin m) → Fin (n k)).
  Then N = ∏ k, n k.
Proof
  We have Fintype.card (Fin N) = Fintype.card ((k : Fin m) → Fin (n k))
    := Fintype.card_congr e
  Hence N = ∏ k, n k
    := by rw [Fintype.card_fin, Fintype.card_pi] at this; simp only [Fintype.card_fin] at this; exact this



Theorem filter_card_two_excluded
  Let n ∈ ℕ and P : Fin n → Prop and i, j ∈ Fin n.
  Suppose DecidablePred P.
  Suppose i ≠ j.
  Suppose ¬ P i.
  Suppose ¬ P j.
  Then (Finset.univ.filter P).card + 2 ≤ n.
Proof
  Define S = Finset.univ.filter P
  Define J = ({i, j} : Finset (Fin n))
  We claim that (∀ x ∈ S, x ∉ J)
    Let x ∈ S
    We have P x
      := (Finset.mem_filter.mp ‹x ∈ S›).2
    Suppose x ∈ J
    We have x = i ∨ x = j
      := by simp only [J, Finset.mem_insert, Finset.mem_singleton] at ‹x ∈ J›; exact ‹x = i ∨ x = j›
    We consider the cases x = i and x = j
      := this
    Case x = i
      We have P i
        := by rw [← this]; exact ‹P x›
      This is a contradiction
    Case x = j
      We have P j
        := by rw [← this]; exact ‹P x›
      This is a contradiction
  We have Disjoint S J
    := Finset.disjoint_left.mpr this
  Because i ≠ j, i ∉ ({j} : Finset (Fin n))
    := by simp only [Finset.mem_singleton]; exact (‹i ≠ j›)
  We have J.card = 2
    := by simp only [J, Finset.card_insert_of_notMem this, Finset.card_singleton]
  We have (S ∪ J).card = S.card + 2
    := by rw [Finset.card_union_of_disjoint ‹Disjoint S J›, this]
  We have (S ∪ J).card ≤ Fintype.card (Fin n)
    := Finset.card_le_univ (S ∪ J)
  Hence (S ∪ J).card ≤ n
    := by rw [Fintype.card_fin] at this; exact this
  Hence (Finset.univ.filter P).card + 2 ≤ n
    := by rw [‹(S ∪ J).card = S.card + 2›] at this; exact this

/-- The initial segment preceding an index, viewed in its original finite set. -/
def lowerIndex {n : ℕ} (j : Fin n) (i : Fin j.val) : Fin n :=
  ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

/-- Two presentations of the pairs of indices in increasing order. -/
def lowerPairEquiv (n : ℕ) : ((j : Fin n) × Fin j.val) ≃ {p : Fin n × Fin n // p.1 < p.2} where
  toFun q := ⟨(lowerIndex q.1 q.2, q.1), q.2.isLt⟩
  invFun p := ⟨p.val.2, ⟨p.val.1.val, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- `Finset` is a monad, as `Finset (Finset I)` reads its powersets' finsets.
arta_plumbing "finsets form a monad" Finset.instMonad

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "Prop-valued instances"
  Pi.finite
arta_plumbing "data that holds proofs"
  Equiv.Perm.instMul, Equiv.Perm.instOne, Positive.instMulSubtypeLtOfNat_mathlib,
  Positive.instOneSubtypeLtOfNat_mathlib
-- END scope plumbing

end Arta.Almanac.FiniteSets

namespace Arta.Almanac.Degrees

/-- The natural numbers together with the degree of the zero polynomial. Books opt in by
opening this scope; ordinary unions and unary negation retain their existing syntax. -/
scoped notation:max "ℕ" " ∪ " "{" "-∞" "}" => WithBot ℕ
scoped notation "-∞" => (⊥ : WithBot ℕ)

end Arta.Almanac.Degrees
