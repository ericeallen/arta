import ArtaReader.Almanac.Polynomial
import ArtaReader.Almanac.PolynomialFunctions.Predicates
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
Polynomials as functions, represented by finite lists of coefficients. The public
predicate and degree relation use functions, rather than bundled polynomials.
Uniqueness needs an infinite field; the representation itself does not.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets
open scoped BigOperators Classical

variable {F : Type*}
Throughout, suppose _root_.Field F.

Definition fromCoefficients
  Let m ∈ ℕ and a : Fin (m + 1) → F.
  Define fromCoefficients a = ∑ k, _root_.Polynomial.C (a k) ⋅ _root_.Polynomial.X ^ k.val.

Theorem fromCoefficients_eval
  Let m ∈ ℕ and a : Fin (m + 1) → F and z ∈ F.
  Then (fromCoefficients a).eval z = ∑ k, a k ⋅ z ^ k.val.
Proof
  The desired result follows from the definition of fromCoefficients
    := by simp only [fromCoefficients, _root_.Polynomial.eval_finsetSum,
      _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X]

Theorem fromCoefficients_coeff
  Let m ∈ ℕ and a : Fin (m + 1) → F and k ∈ ℕ.
  Then (fromCoefficients a).coeff k = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j.
Proof
  The desired result follows from the definition of fromCoefficients
    := by simp [fromCoefficients, Finset.sum_filter, eq_comm]

Theorem fromCoefficients_coeff_at
  Let m ∈ ℕ and a : Fin (m + 1) → F and i ∈ Fin (m + 1).
  Then (fromCoefficients a).coeff i.val = a i.
Proof
  The desired result follows from the definition of fromCoefficients
    := by simp [fromCoefficients, Fin.val_inj]

Theorem fromCoefficients_coeff_above
  Let m ∈ ℕ and a : Fin (m + 1) → F and k ∈ ℕ.
  Suppose m < k.
  Then (fromCoefficients a).coeff k = 0.
Proof
  We claim that ∀ j : Fin (m + 1), j.val ≠ k
    Let j ∈ Fin (m + 1)
    Then j.val ≠ k
      := by omega
  By fromCoefficients_coeff, the desired result holds
    := by simp [fromCoefficients_coeff, this]

section InfiniteField

Throughout, suppose Infinite F.

Theorem polynomial_coefficients_unique
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val.
  Then (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
    (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
    (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j).
Proof
  We claim that ∀ z : F, (fromCoefficients a).eval z = (fromCoefficients b).eval z
    Let z ∈ F
    By fromCoefficients_eval, the desired result holds
      := by simpa only [fromCoefficients_eval] using (‹∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val›) z
  We have fromCoefficients a = fromCoefficients b, and call this coefficients
    := _root_.Polynomial.funext this
  We claim that ∀ i : Fin (m + 1), n < i.val → a i = 0
    Let i ∈ Fin (m + 1)
    Suppose n < i.val
    By coefficients, fromCoefficients_coeff_at and fromCoefficients_coeff_above,
      a i = 0
      := by rw [← fromCoefficients_coeff_at a i, coefficients,
        fromCoefficients_coeff_above b this]
  We claim that ∀ j : Fin (n + 1), m < j.val → b j = 0
    Let j ∈ Fin (n + 1)
    Suppose m < j.val
    By coefficients, fromCoefficients_coeff_at and fromCoefficients_coeff_above,
      b j = 0
      := by rw [← fromCoefficients_coeff_at b j, ← coefficients,
        fromCoefficients_coeff_above a this]
  We claim that ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j
    Let i ∈ Fin (m + 1) and j ∈ Fin (n + 1)
    Suppose i.val = j.val
    By coefficients and fromCoefficients_coeff_at, a i = b j
      := by rw [← fromCoefficients_coeff_at a i, coefficients, this,
        fromCoefficients_coeff_at]
  Hence (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j)
    := ⟨‹∀ i : Fin (m + 1), n < i.val → a i = 0›,
      ‹∀ j : Fin (n + 1), m < j.val → b j = 0›, this⟩

end InfiniteField

end Arta.Almanac.PolynomialFunctions
