import ArtaReader.Almanac.FiniteSums
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Arta.Almanac.FiniteSums

arta_chunk



section RealSums
open Arta.Almanac.Sets
Throughout, let X be a set.
variable [Fintype X]

Theorem sum_negate
  Let f : X → ℝ.
  Then ∑ x, -f x = -(∑ x, f x).
Proof
  By sum_map, (fun r : ℝ ↦ -r) (∑ x, f x) = ∑ x, -f x
    := sum_map (S := Finset.univ) (f := fun r : ℝ ↦ -r) (g := f) (neg_zero) (fun a b ↦ neg_add a b)

Theorem rational_cast_sum
  Let f : X → ℚ.
  Then ((∑ x, f x)) = ∑ x, (f x : ℝ).
Proof
  The desired result follows from sum_map, Arta.Almanac.Reals.rational_zero_cast and Arta.Almanac.Reals.rational_cast_add
    := sum_map (S := Finset.univ) (f := fun q : ℚ ↦ (q : ℝ)) (g := f)
      Arta.Almanac.Reals.rational_zero_cast
      (fun a b ↦ Arta.Almanac.Reals.rational_cast_add a b)


Theorem exponential_sum
  Let f : X → ℝ.
  Then Real.exp (∑ x, f x) = ∏ x, Real.exp (f x).
Proof
  We claim that ∀ S : Finset X, Real.exp (∑ x ∈ S, f x) = ∏ x ∈ S, Real.exp (f x)
    Let S : Finset X
    We use induction on S using Finset.cons_induction_on
    Case empty
      We have Real.exp (0 : ℝ) = 1
        := Real.exp_zero
      Hence Real.exp (∑ x ∈ (∅ : Finset X), f x) = ∏ x ∈ (∅ : Finset X), Real.exp (f x)
        := by rw [Finset.sum_empty, Finset.prod_empty, this]
    Case cons x S outside
      By outside, Real.exp (∑ y ∈ insert x S, f y) = Real.exp (f x) ⋅ Real.exp (∑ y ∈ S, f y)
        := by rw [Finset.sum_insert outside, Real.exp_add]
      By the induction hypothesis for S, Real.exp (∑ y ∈ insert x S, f y) = ∏ y ∈ insert x S, Real.exp (f y)
        := by rw [this, Finset.prod_insert outside, ihS]
        which shows that the desired result holds
          := by rw [Finset.cons_eq_insert]; exact this
  Hence Real.exp (∑ x, f x) = ∏ x, Real.exp (f x)
    := this Finset.univ

Theorem product_positive
  Let f : X → ℝ.
  Suppose ∀ x, 0 < f x.
  Then 0 < ∏ x, f x.
Proof
  Because ∀ x, 0 < f x, 0 < ∏ x, f x, as desired
    := Finset.prod_pos (fun x _ ↦ (‹∀ x, 0 < f x›) x)

end RealSums

section Reindexing
open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let Y be a set.
variable [Fintype X] [Fintype Y]

Theorem product_equivalence
  Let e : X ≃ Y and f : Y → ℝ.
  Then ∏ x, f (e x) = ∏ y, f y.
Proof
  The desired result follows from product_reindex
    := product_reindex e f

Theorem product_sum_type
  Let f : X ⊕ Y → ℝ.
  Then ∏ z, f z = (∏ x, f (Sum.inl x)) ⋅ ∏ y, f (Sum.inr y).
Proof
  We have (Finset.univ : Finset (X ⊕ Y)) =
      (Finset.univ : Finset X).disjSum (Finset.univ : Finset Y)
    := rfl
  Hence ∏ z, f z = (∏ x, f (Sum.inl x)) ⋅ ∏ y, f (Sum.inr y)
    := by rw [this, Finset.prod_disjSum]

end Reindexing


open Arta.Almanac.Sets
attribute [junk_condition] product_positive

section AdditiveReindexing
Throughout, let X be a set.
Throughout, let Y be a set.
variable [Fintype X] [Fintype Y]

-- Reindex the additive reading of a declaration along a finite equivalence.
Theorem sum_equivalence
  Let e : X ≃ Y and f : Y → ℝ.
  Then ∑ x, f (e x) = ∑ y, f y.
Proof
  The desired result follows from sum_reindex
    := sum_reindex e f

end AdditiveReindexing

section Logarithms
open Arta.Almanac.Sets
Throughout, let X be a set.
variable [Fintype X]

Theorem logarithm_finite_product
  Let f : X → ℝ.
  Suppose ∀ x, 0 < f x.
  Then Real.log (∏ x, f x) = ∑ x, Real.log (f x).
Proof
  Because ∀ x, 0 < f x, Real.log (∏ x, f x) = ∑ x, Real.log (f x), as desired
    := Real.log_prod (fun x _ ↦ ((‹∀ x, 0 < f x›) x).ne')

end Logarithms


section AdditiveSumTypes
open Arta.Almanac.Sets
Throughout, let X be a set.
Throughout, let Y be a set.
Throughout, let A be a set.
variable [Fintype X] [Fintype Y]
Throughout, suppose AddCommMonoid A.

Theorem sum_sum_type
  Let f : X ⊕ Y → A.
  Then ∑ z, f z = (∑ x, f (Sum.inl x)) + ∑ y, f (Sum.inr y).
Proof
  We have (Finset.univ : Finset (X ⊕ Y)) =
      (Finset.univ : Finset X).disjSum (Finset.univ : Finset Y)
    := rfl
  Hence ∑ z, f z = (∑ x, f (Sum.inl x)) + ∑ y, f (Sum.inr y)
    := by rw [this, Finset.sum_disjSum]

end AdditiveSumTypes
end Arta.Almanac.FiniteSums
