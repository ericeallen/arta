import ArtaReader.Almanac.Naturals
import ArtaReader.Almanac.IntegerArithmetic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi

/-!
Finite families use `Fin n → A`, with positions numbered from zero. Concatenation
is the existing `Fin.append`; the facts here expose its lengths, positions and
finite sums and products without requiring a book to reprove index arithmetic.
A shifted interval is half-open, so its length is `last - first`, including zero
when the endpoints are reversed.
-/

namespace Arta.Almanac.FiniteFamilies

arta_chunk

-- The shifted-range statements use this finite set, whose construction carries
-- its membership proofs. Make that data dependency explicit in a book's scope.
arta_plumbing "finite half-open intervals" Finset.Ico

open scoped BigOperators

attribute [local phrase "M is an additive commutative monoid"] AddCommMonoid
attribute [local phrase "M is a commutative monoid"] CommMonoid

section Positions

variable {A : Type*}

Theorem append_length
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A.
  Then (List.ofFn (Fin.append u v)).length = m + n.
Proof
  We have List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v
    := by rw [List.ofFn_add]; simp only [Fin.append_left', Fin.append_right]
  Hence (List.ofFn (Fin.append u v)).length = m + n
    := by rw [this, List.length_append, List.length_ofFn, List.length_ofFn]

Theorem append_left
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A and i ∈ Fin m.
  Then Fin.append u v (Fin.castAdd n i) = u i.
Proof
  The desired result follows from the definition of Fin.append
    := by simp only [Fin.append, Fin.addCases_left]

Theorem append_right
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A and i ∈ Fin n.
  Then Fin.append u v (Fin.natAdd m i) = v i.
Proof
  The desired result follows from the definition of Fin.append
    := by simp only [Fin.append, Fin.addCases_right]

Theorem append_at_left
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A.
  Let i ∈ Fin (m + n) and j ∈ Fin m.
  Suppose i.val = j.val.
  Then Fin.append u v i = u j.
Proof
  Because i.val = j.val, i = Fin.castAdd n j
    := Fin.ext (‹i.val = j.val›)
  Hence Fin.append u v i = u j using append_left
    := by rw [this, append_left]

Theorem append_at_right
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A.
  Let i ∈ Fin (m + n) and j ∈ Fin n.
  Suppose i.val = m + j.val.
  Then Fin.append u v i = v j.
Proof
  Because i.val = m + j.val, i = Fin.natAdd m j
    := Fin.ext (‹i.val = m + j.val›)
  Hence Fin.append u v i = v j using append_right
    := by rw [this, append_right]

Theorem exists_append
  Let m, n ∈ ℕ and f : Fin (m + n) → A.
  Then ∃ u : Fin m → A, ∃ v : Fin n → A, f = Fin.append u v.
Proof
  Define u = fun i : Fin m ↦ f (Fin.castAdd n i)
  Define v = fun i : Fin n ↦ f (Fin.natAdd m i)
  We have f = Fin.append u v
    := Fin.append_castAdd_natAdd.symm
  Hence ∃ u : Fin m → A, ∃ v : Fin n → A, f = Fin.append u v
    := ⟨u, v, this⟩

end Positions

section Sums

variable {A B : Type*}
Throughout, suppose A is an additive commutative monoid.

Theorem sum_split
  Let m, n ∈ ℕ and f : Fin (m + n) → A.
  Then (∑ i, f i) = (∑ i : Fin m, f (Fin.castAdd n i)) +
    ∑ i : Fin n, f (Fin.natAdd m i).
Proof
  We have (∑ i, f i) = ∑ j : Fin m ⊕ Fin n, f (finSumFinEquiv j)
    := (finSumFinEquiv.sum_comp f).symm
  Hence (∑ i, f i) = (∑ i : Fin m, f (Fin.castAdd n i)) +
    ∑ i : Fin n, f (Fin.natAdd m i)
    := by rw [this, Fintype.sum_sum_type]; simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

Theorem sum_append
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A.
  Then (∑ i, Fin.append u v i) = (∑ i, u i) + ∑ i, v i.
Proof
  The desired result follows from sum_split, append_left and append_right
    := by rw [sum_split]; simp only [append_left, append_right]

Theorem sum_append_map
  Let m, n ∈ ℕ and u : Fin m → B and v : Fin n → B and f : B → A.
  Then (∑ i, f (Fin.append u v i)) = (∑ i, f (u i)) + ∑ i, f (v i).
Proof
  The desired result follows from sum_split, append_left and append_right
    := by rw [sum_split]; simp only [append_left, append_right]

Theorem sum_shift
  Let first, last ∈ ℕ and f : ℕ → A.
  Then, under truncated natural subtraction, (∑ i ∈ Finset.Ico first last, f i) =
    ∑ i : Fin (last - first), f (first + i.val).
Proof
  We have (∑ i ∈ Finset.Ico first last, f i) =
      ∑ i ∈ Finset.range (last - first), f (first + i)
    := Finset.sum_Ico_eq_sum_range f first last
  Hence (∑ i ∈ Finset.Ico first last, f i) =
    ∑ i : Fin (last - first), f (first + i.val)
    := by rw [this]; exact (Fin.sum_univ_eq_sum_range (fun i ↦ f (first + i)) (last - first)).symm

Theorem sum_range_split
  Let m, n ∈ ℕ and f : ℕ → A.
  Then (∑ i ∈ Finset.range (m + n), f i) =
    (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m + i).
Proof
  We have (∑ i ∈ Finset.range (m + n), f i) = ∑ i : Fin (m + n), f i.val
    := (Fin.sum_univ_eq_sum_range f (m + n)).symm
  By sum_split, (∑ i ∈ Finset.range (m + n), f i) =
    (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m + i)
    := by rw [this, sum_split]; simp only [Fin.val_castAdd, Fin.val_natAdd]; rw [Fin.sum_univ_eq_sum_range f m, Fin.sum_univ_eq_sum_range (fun i ↦ f (m + i)) n]

end Sums

section PairedSums

variable {A B X C : Type*}
Throughout, suppose C is an additive commutative monoid.

Theorem sum_append_pairs_apply
  Let m, n ∈ ℕ and a : Fin m → A and b : Fin n → A and u : Fin m → B and v : Fin n → B.
  Let f : A → B → X → C and x ∈ X.
  Then (∑ i, f (Fin.append a b i) (Fin.append u v i)) x =
    (∑ i, f (a i) (u i) x) + ∑ i, f (b i) (v i) x.
Proof
  The desired result follows from sum_split, append_left and append_right
    := by
      rw [Finset.sum_apply, sum_split]
      simp only [append_left, append_right]

end PairedSums

section Products

variable {A B : Type*}
Throughout, suppose A is a commutative monoid.

Theorem product_split
  Let m, n ∈ ℕ and f : Fin (m + n) → A.
  Then (∏ i, f i) = (∏ i : Fin m, f (Fin.castAdd n i)) ⋅
    ∏ i : Fin n, f (Fin.natAdd m i).
Proof
  We have (∏ i, f i) = ∏ j : Fin m ⊕ Fin n, f (finSumFinEquiv j)
    := (finSumFinEquiv.prod_comp f).symm
  Hence (∏ i, f i) = (∏ i : Fin m, f (Fin.castAdd n i)) ⋅
    ∏ i : Fin n, f (Fin.natAdd m i)
    := by rw [this, Fintype.prod_sum_type]; simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

Theorem product_append
  Let m, n ∈ ℕ and u : Fin m → A and v : Fin n → A.
  Then (∏ i, Fin.append u v i) = (∏ i, u i) ⋅ ∏ i, v i.
Proof
  The desired result follows from product_split, append_left and append_right
    := by rw [product_split]; simp only [append_left, append_right]

Theorem product_append_map
  Let m, n ∈ ℕ and u : Fin m → B and v : Fin n → B and f : B → A.
  Then (∏ i, f (Fin.append u v i)) = (∏ i, f (u i)) ⋅ ∏ i, f (v i).
Proof
  The desired result follows from product_split, append_left and append_right
    := by rw [product_split]; simp only [append_left, append_right]

Theorem product_shift
  Let first, last ∈ ℕ and f : ℕ → A.
  Then, under truncated natural subtraction, (∏ i ∈ Finset.Ico first last, f i) =
    ∏ i : Fin (last - first), f (first + i.val).
Proof
  We have (∏ i ∈ Finset.Ico first last, f i) =
      ∏ i ∈ Finset.range (last - first), f (first + i)
    := Finset.prod_Ico_eq_prod_range f first last
  Hence (∏ i ∈ Finset.Ico first last, f i) =
    ∏ i : Fin (last - first), f (first + i.val)
    := by rw [this]; exact (Fin.prod_univ_eq_prod_range (fun i ↦ f (first + i)) (last - first)).symm

Theorem product_range_split
  Let m, n ∈ ℕ and f : ℕ → A.
  Then (∏ i ∈ Finset.range (m + n), f i) =
    (∏ i ∈ Finset.range m, f i) ⋅ ∏ i ∈ Finset.range n, f (m + i).
Proof
  We have (∏ i ∈ Finset.range (m + n), f i) = ∏ i : Fin (m + n), f i.val
    := (Fin.prod_univ_eq_prod_range f (m + n)).symm
  By product_split, (∏ i ∈ Finset.range (m + n), f i) =
    (∏ i ∈ Finset.range m, f i) ⋅ ∏ i ∈ Finset.range n, f (m + i)
    := by rw [this, product_split]; simp only [Fin.val_castAdd, Fin.val_natAdd]; rw [Fin.prod_univ_eq_prod_range f m, Fin.prod_univ_eq_prod_range (fun i ↦ f (m + i)) n]

end Products

end Arta.Almanac.FiniteFamilies
