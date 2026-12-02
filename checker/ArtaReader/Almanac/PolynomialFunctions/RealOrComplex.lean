import ArtaReader.Almanac.PolynomialFunctions.Monic
import ArtaReader.Almanac.PolynomialFunctions.Coefficients
import ArtaReader.Almanac.PolynomialFunctions.FromRootBound
import ArtaReader.Almanac.RealOrComplex
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.List

/-!
Polynomial functions over real or complex scalars: continuity, real and complex
coefficient representations, and elementary conjugate-factor calculations.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open Arta.Almanac.Complex Arta.Almanac.Reals
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree
attribute [local phrase "p is a polynomial"] PolynomialFunction

section Continuity

open Arta.Almanac.RealOrComplex

variable {F : Type*}
Throughout, suppose F is ℝ or ℂ.

Theorem polynomial_continuous
  Let p ∈ polynomials (F := F).
  Then Continuous p.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials (F := F)›
  Choose a : Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Define v = fun i : Fin (m + 1) ↦ fun z : F ↦ a i ⋅ z ^ i.val
  We claim that ∀ i : Fin (m + 1), Continuous (v i)
    Let i ∈ Fin (m + 1)
    By continuous_id, Continuous (fun z : F ↦ z)
      := continuous_id
    By Continuous.pow, Continuous (fun z : F ↦ z ^ i.val)
      := Continuous.pow this i.val
    By continuous_const, Continuous (fun _ : F ↦ a i)
      := continuous_const
    By Continuous.mul, Continuous (v i)
      := Continuous.mul this ‹Continuous (fun z : F ↦ z ^ i.val)›
  Define q = fun z : F ↦ ∑ i, v i z
  By continuous_finsetSum, Continuous q
    := continuous_finsetSum Finset.univ (fun i _ ↦ this i)
  We have p = q
    := funext ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  Then Continuous p
    := by rw [this]; exact ‹Continuous q›

end Continuity

section ComplexFacts

Theorem complexified_sum_real_value
  Let n ∈ ℕ and a : Fin (n + 1) → ℝ and x ∈ ℝ.
  Then (∑ i, (a i) ⋅ (x : ℂ) ^ i.val) = ((∑ i, a i ⋅ x ^ i.val)).
Proof
  We claim that ∀ i : Fin (n + 1), (a i) ⋅ (x : ℂ) ^ i.val = ((a i ⋅ x ^ i.val : ℝ))
    Let i ∈ Fin (n + 1)
    By real_cast_multiply and real_cast_power,
        (a i) ⋅ (x : ℂ) ^ i.val = ((a i ⋅ x ^ i.val : ℝ))
      := by rw [real_cast_multiply, real_cast_power]
  By sum_equal, (∑ i, (a i) ⋅ (x : ℂ) ^ i.val) =
      ∑ i, ((a i ⋅ x ^ i.val : ℝ) : ℂ)
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  By sum_map, real_cast_zero and real_cast_add,
      (∑ i, (a i) ⋅ (x : ℂ) ^ i.val) = ((∑ i, a i ⋅ x ^ i.val))
    := by
      rw [this]
      exact (sum_map (S := Finset.univ) (f := fun r : ℝ ↦ (r : ℂ))
        (g := fun i ↦ a i ⋅ x ^ i.val) real_cast_zero real_cast_add).symm

Theorem imaginary_sum_real_argument
  Let n ∈ ℕ and a : Fin (n + 1) → ℂ and x ∈ ℝ.
  Then (∑ i, a i ⋅ x ^ i.val).im = ∑ i, (a i).im ⋅ x ^ i.val.
Proof
  We claim that ∀ i : Fin (n + 1), (a i ⋅ x ^ i.val).im = (a i).im ⋅ x ^ i.val
    Let i ∈ Fin (n + 1)
    By real_cast_power, imaginary_part_multiply, real_part_real and imaginary_part_real,
        (a i ⋅ x ^ i.val).im = (a i).im ⋅ x ^ i.val
      := by rw [← real_cast_power, imaginary_part_multiply, real_part_real, imaginary_part_real]; ring
  By imaginary_part_real and real_cast_zero, (0 : ℂ).im = 0
    := by rw [← real_cast_zero]; exact imaginary_part_real 0
  By sum_map and imaginary_part_add,
      (∑ i, a i ⋅ x ^ i.val).im = ∑ i, (a i ⋅ x ^ i.val).im
    := sum_map (S := Finset.univ) (f := fun z : ℂ ↦ z.im)
      (g := fun i ↦ a i ⋅ x ^ i.val) this imaginary_part_add
  By sum_equal, (∑ i, a i ⋅ x ^ i.val).im = ∑ i, (a i).im ⋅ x ^ i.val
    := by
      rw [this]
      exact sum_equal (S := Finset.univ) (fun i _ ↦
        ‹∀ i : Fin (n + 1), (a i ⋅ x ^ i.val).im = (a i).im ⋅ x ^ i.val› i)

Theorem real_coefficients_of_real_values
  Let n ∈ ℕ and a : Fin (n + 1) → ℂ.
  Suppose ∀ x : ℝ, (∑ i, a i ⋅ x ^ i.val).im = 0.
  Then ∀ i, ((a i).re) = a i.
Proof
  We claim that ∀ x : ℝ, (∑ i, (a i).im ⋅ x ^ i.val) = 0
    Let x ∈ ℝ
    By imaginary_sum_real_argument, (∑ i, (a i).im ⋅ x ^ i.val) = 0
      := by
        rw [← imaginary_sum_real_argument a x]
        exact ‹∀ x : ℝ, (∑ i, a i ⋅ x ^ i.val).im = 0› x
  We claim that ∀ x : ℝ, (∑ i, (a i).im ⋅ x ^ i.val) =
      ∑ i : Fin (n + 1), 0 ⋅ x ^ i.val
    Let x ∈ ℝ
    By zero_mul, the desired result holds
      := by
        simp only [zero_mul, Finset.sum_const_zero]
        exact ‹∀ x : ℝ, (∑ i, (a i).im ⋅ x ^ i.val) = 0› x
  By polynomial_coefficients_unique, ∀ i, (a i).im = 0
    := fun i ↦ (polynomial_coefficients_unique (F := ℝ)
      (m := n) (n := n) (a := fun j ↦ (a j).im)
      (b := fun _ : Fin (n + 1) ↦ 0) this).2.2 i i rfl
  Let i ∈ Fin (n + 1)
  By real_part_real, ((a i).re : ℂ).re = (a i).re
    := real_part_real _
  We have ((a i).re : ℂ).im = (a i).im using imaginary_part_real
    := by rw [imaginary_part_real, ‹∀ i, (a i).im = 0› i]
  By equal_of_parts, ((a i).re) = a i
    := equal_of_parts ‹((a i).re : ℂ).re = (a i).re› this

Theorem real_polynomial_extension
  Let p ∈ polynomials (F := ℝ) and n ∈ ℕ.
  Suppose p has degree n.
  Then ∃ P ∈ polynomials (F := ℂ), P has degree n ∧
    (∀ x : ℝ, P x = (p x)) ∧
    ∃ a : Fin (n + 1) → ℝ, ∀ z : ℂ, P z = ∑ i, (a i) ⋅ z ^ i.val.
Proof
  Choose a : Fin (n + 1) → ℝ such that a (Fin.last n) ≠ 0 ∧
      ∀ x : ℝ, p x = ∑ i, a i ⋅ x ^ i.val
    := ‹HasDegree p n›
  Define A = fun i : Fin (n + 1) ↦ (a i : ℂ)
  Define P = fun z : ℂ ↦ ∑ i, A i ⋅ z ^ i.val
  We have P ∈ polynomials (F := ℂ)
    := ⟨n, A, fun _ ↦ rfl⟩
  We claim that (a (Fin.last n) : ℂ) ≠ 0
    Suppose (a (Fin.last n) : ℂ) = 0
    We have (a (Fin.last n)) = ((0 : ℝ) : ℂ) using real_cast_zero
      := by rw [this, real_cast_zero]
    By real_cast_injective, a (Fin.last n) = 0
      := real_cast_injective this
    This is a contradiction
  We have P has degree n
    := ⟨A, this, fun _ ↦ rfl⟩
  We claim that ∀ x : ℝ, P x = (p x)
    Let x ∈ ℝ
    By complexified_sum_real_value, P x = (p x)
      := by
        rw [‹a (Fin.last n) ≠ 0 ∧ ∀ x : ℝ, p x = ∑ i, a i ⋅ x ^ i.val›.2 x]
        exact complexified_sum_real_value a x
  Then ∃ P ∈ polynomials (F := ℂ), P has degree n ∧
      (∀ x : ℝ, P x = (p x)) ∧
      ∃ a : Fin (n + 1) → ℝ, ∀ z : ℂ, P z = ∑ i, (a i) ⋅ z ^ i.val
    := ⟨P, ‹P ∈ polynomials (F := ℂ)›, ‹HasDegree P n›, this, a, fun _ ↦ rfl⟩

Theorem real_polynomial_restriction
  Let P ∈ polynomials (F := ℂ) and n ∈ ℕ.
  Suppose P has degree n.
  Suppose ∀ x : ℝ, (P x).im = 0.
  Then ∃ p ∈ polynomials (F := ℝ), p has degree n ∧ ∀ x : ℝ, P x = (p x).
Proof
  Choose a : Fin (n + 1) → ℂ such that a (Fin.last n) ≠ 0 ∧
      ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val
    := ‹HasDegree P n›
  We claim that ∀ x : ℝ, (∑ i, a i ⋅ x ^ i.val).im = 0
    Let x ∈ ℝ
    Then (∑ i, a i ⋅ x ^ i.val).im = 0
      := by
        rw [← ‹a (Fin.last n) ≠ 0 ∧ ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val›.2 x]
        exact ‹∀ x : ℝ, (P x).im = 0› x
  By real_coefficients_of_real_values, ∀ i, ((a i).re) = a i
    := real_coefficients_of_real_values this
  Define p = fun x : ℝ ↦ ∑ i, (a i).re ⋅ x ^ i.val
  We have p ∈ polynomials (F := ℝ)
    := ⟨n, fun i ↦ (a i).re, fun _ ↦ rfl⟩
  We claim that (a (Fin.last n)).re ≠ 0
    Suppose (a (Fin.last n)).re = 0
    By real_cast_zero, a (Fin.last n) = 0
      := by rw [← ‹∀ i, ((a i).re) = a i› (Fin.last n), this, real_cast_zero]
    This is a contradiction
  We have p has degree n
    := ⟨fun i ↦ (a i).re, this, fun _ ↦ rfl⟩
  We claim that ∀ x : ℝ, P x = (p x)
    Let x ∈ ℝ
    We claim that ∀ i : Fin (n + 1), a i ⋅ x ^ i.val = ((a i).re) ⋅ x ^ i.val
      Let i ∈ Fin (n + 1)
      Then a i ⋅ x ^ i.val = ((a i).re) ⋅ x ^ i.val
        := by rw [‹∀ i, ((a i).re) = a i› i]
    By sum_equal, P x = ∑ i, ((a i).re : ℂ) ⋅ x ^ i.val
      := by
        rw [‹a (Fin.last n) ≠ 0 ∧ ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val›.2 x]
        exact sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By complexified_sum_real_value, P x = (p x)
      := by rw [this]; exact complexified_sum_real_value (fun i ↦ (a i).re) x
  Then ∃ p ∈ polynomials (F := ℝ), p has degree n ∧ ∀ x : ℝ, P x = (p x)
    := ⟨p, ‹p ∈ polynomials (F := ℝ)›, ‹HasDegree p n›, this⟩

Theorem conjugate_parts
  Let z ∈ ℂ.
  Then (star z).re = z.re ∧ (star z).im = -z.im.
Proof
  By _root_.Complex.conj_re and _root_.Complex.conj_im, the desired result holds
    := ⟨_root_.Complex.conj_re z, _root_.Complex.conj_im z⟩

Theorem conjugate_product_cartesian
  Let z ∈ ℂ.
  Then z ⋅ star z = ((z.re ^ 2 + z.im ^ 2 : ℝ)).
Proof
  By conjugate_parts and real_part_multiply,
      (z ⋅ star z).re = z.re ^ 2 + z.im ^ 2
    := by rw [real_part_multiply, (conjugate_parts z).1, (conjugate_parts z).2]; ring
  By real_part_real, (z ⋅ star z).re = (((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)).re
    := by rw [real_part_real]; exact this
  By conjugate_parts and imaginary_part_multiply, (z ⋅ star z).im = 0
    := by rw [imaginary_part_multiply, (conjugate_parts z).1, (conjugate_parts z).2]; ring
  By imaginary_part_real, (z ⋅ star z).im = (((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)).im
    := by rw [imaginary_part_real]; exact this
  By equal_of_parts, z ⋅ star z = ((z.re ^ 2 + z.im ^ 2 : ℝ))
    := equal_of_parts ‹(z ⋅ star z).re = (((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)).re› this

Theorem conjugate_quadratic
  Let α, z ∈ ℂ.
  Then (z - α) ⋅ (z - star α) =
    z ^ 2 + ((-2 ⋅ α.re : ℝ)) ⋅ z + ((α.re ^ 2 + α.im ^ 2 : ℝ)).
Proof
  We have (α + star α).re = (2 ⋅ (α.re : ℂ)).re
      using conjugate_parts, real_part_add, real_part_multiply,
        real_part_real and imaginary_part_real
    := by
      simp only [real_part_add, real_part_multiply, real_part_real,
        imaginary_part_real, (conjugate_parts α).1]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      ring
  We have (α + star α).im = (2 ⋅ (α.re : ℂ)).im
      using conjugate_parts, imaginary_part_add, imaginary_part_multiply,
        real_part_real and imaginary_part_real
    := by
      simp only [imaginary_part_add, imaginary_part_multiply, real_part_real,
        imaginary_part_real, (conjugate_parts α).2]
      simp only [Complex.re_ofNat, Complex.im_ofNat]
      ring
  By equal_of_parts, α + star α = 2 ⋅ α.re
    := equal_of_parts ‹(α + star α).re = (2 ⋅ (α.re : ℂ)).re› this
  We have (z - α) ⋅ (z - star α) = z ^ 2 - (α + star α) ⋅ z + α ⋅ star α
    := by ring
  By conjugate_product_cartesian,
      (z - α) ⋅ (z - star α) =
        z ^ 2 - 2 ⋅ α.re ⋅ z + ((α.re ^ 2 + α.im ^ 2 : ℝ))
    := by rw [this, ‹α + star α = 2 ⋅ α.re›, conjugate_product_cartesian]
  By real_cast_multiply, real_cast_neg and real_cast_numeral,
      ((-2 ⋅ α.re : ℝ)) = -2 ⋅ (α.re : ℂ)
    := by rw [real_cast_multiply, real_cast_neg, real_cast_numeral (n := 2)]
  Then (z - α) ⋅ (z - star α) =
      z ^ 2 + ((-2 ⋅ α.re : ℝ)) ⋅ z + ((α.re ^ 2 + α.im ^ 2 : ℝ))
    := by rw [this, ‹(z - α) ⋅ (z - star α) =
      z ^ 2 - 2 ⋅ α.re ⋅ z + ((α.re ^ 2 + α.im ^ 2 : ℝ))›]; ring

Theorem nonreal_pair_irreducible
  Let α ∈ ℂ.
  Suppose α.im ≠ 0.
  Then (-2 ⋅ α.re) ^ 2 < 4 ⋅ (α.re ^ 2 + α.im ^ 2).
Proof
  We claim that 0 < α.im ^ 2
    Suppose for a contradiction that ¬ 0 < α.im ^ 2
    We have α.im = 0
      := by nlinarith
    This is a contradiction
  Then (-2 ⋅ α.re) ^ 2 < 4 ⋅ (α.re ^ 2 + α.im ^ 2)
    := by nlinarith

Theorem irreducible_quadratic_positive
  Let b, c, x ∈ ℝ.
  Suppose b ^ 2 < 4 ⋅ c.
  Then 0 < x ^ 2 + b ⋅ x + c.
Proof
  By real_square_nonnegative, 0 ≤ (x + b / 2) ^ 2
    := real_square_nonnegative (x + b / 2)
  Then 0 < x ^ 2 + b ⋅ x + c
    := by linarith only [this, ‹b ^ 2 < 4 ⋅ c›]

Theorem nonreal_pair_quotient_real
  Let p : ℝ → ℝ and P, q : ℂ → ℂ and α ∈ ℂ.
  Suppose α.im ≠ 0.
  Suppose ∀ x : ℝ, P x = (p x).
  Suppose ∀ z : ℂ, P z = (z - α) ⋅ (z - star α) ⋅ q z.
  Then ∀ x : ℝ, (q x).im = 0.
Proof
  Let x ∈ ℝ
  Define d = x ^ 2 + (-2 ⋅ α.re) ⋅ x + (α.re ^ 2 + α.im ^ 2)
  By nonreal_pair_irreducible, (-2 ⋅ α.re) ^ 2 < 4 ⋅ (α.re ^ 2 + α.im ^ 2)
    := nonreal_pair_irreducible ‹α.im ≠ 0›
  By irreducible_quadratic_positive, 0 < d
    := irreducible_quadratic_positive x this
  By real_cast_add, real_cast_multiply and real_cast_power,
      d = x ^ 2 + ((-2 ⋅ α.re : ℝ)) ⋅ x +
        ((α.re ^ 2 + α.im ^ 2 : ℝ) : ℂ)
    := by unfold d; rw [real_cast_add, real_cast_add, real_cast_multiply, real_cast_power]
  By conjugate_quadratic, (p x) = d ⋅ q x
    := by rw [← ‹∀ x : ℝ, P x = (p x)› x,
      ‹∀ z : ℂ, P z = (z - α) ⋅ (z - star α) ⋅ q z› x,
      conjugate_quadratic, ← this]
  We have ((p x : ℂ)).im = (d ⋅ q x).im
    := congrArg (fun z : ℂ ↦ z.im) this
  By imaginary_part_real, imaginary_part_multiply and real_part_real,
      0 = d ⋅ (q x).im
    := by rw [imaginary_part_real, imaginary_part_multiply, real_part_real,
      imaginary_part_real] at this; rw [this]; ring
  Then (q x).im = 0
    := by nlinarith

Theorem real_linear_product
  Let l : List ℂ.
  Suppose ∀ α ∈ l, α.im = 0.
  Let x ∈ ℝ.
  Then (l.map (fun α ↦ (x : ℂ) - α)).prod =
    (((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod).
Proof
  We claim that ∀ α ∈ l, x - α = ((x - α.re : ℝ))
    Let α ∈ l
    By real_part_real, (α.re : ℂ).re = α.re
      := real_part_real _
    We have (α.re : ℂ).im = α.im using imaginary_part_real
      := by rw [imaginary_part_real, ‹∀ α ∈ l, α.im = 0› α ‹α ∈ l›]
    By equal_of_parts, α.re = α
      := equal_of_parts ‹(α.re : ℂ).re = α.re› this
    By real_cast_subtract, x - α = ((x - α.re : ℝ))
      := by rw [real_cast_subtract, this]
  By list_map_equal, l.map (fun α ↦ (x : ℂ) - α) = l.map (fun α ↦ ((x - α.re : ℝ) : ℂ))
    := list_map_equal this
  By list_map_compose, l.map (fun α ↦ (x : ℂ) - α) =
      (((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).map (fun r : ℝ ↦ (r : ℂ)))
    := by rw [list_map_compose, list_map_compose]; exact this
  By list_product_map, real_cast_one and real_cast_multiply,
      (l.map (fun α ↦ (x : ℂ) - α)).prod =
        (((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod)
    := by rw [this, list_product_map (f := fun r : ℝ ↦ (r : ℂ))
      (l := (l.map (fun α ↦ α.re)).map (fun a ↦ x - a)) real_cast_one real_cast_multiply]

Theorem complex_polynomial_zero_on_reals
  Let P ∈ polynomials (F := ℂ).
  Suppose ∀ x : ℝ, P x = 0.
  Then P = 0.
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → ℂ, ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val
    := ‹P ∈ polynomials (F := ℂ)›
  Choose a : Fin (n + 1) → ℂ such that ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val,
      and call this coefficients
    := this
  We claim that ∀ x : ℝ, (∑ i, a i ⋅ x ^ i.val).im = 0
    Let x ∈ ℝ
    By coefficients, real_cast_zero and imaginary_part_real,
        (∑ i, a i ⋅ x ^ i.val).im = 0
      := by rw [← coefficients x, ‹∀ x : ℝ, P x = 0› x,
        ← real_cast_zero, imaginary_part_real]
  By real_coefficients_of_real_values, ∀ i, ((a i).re) = a i
    := real_coefficients_of_real_values this
  We claim that ∀ x : ℝ, (∑ i, (a i).re ⋅ x ^ i.val) = 0
    Let x ∈ ℝ
    We claim that ∀ i : Fin (n + 1), ((a i).re) ⋅ x ^ i.val = a i ⋅ x ^ i.val
      Let i ∈ Fin (n + 1)
      Then ((a i).re) ⋅ x ^ i.val = a i ⋅ x ^ i.val
        := by rw [‹∀ i, ((a i).re) = a i› i]
    By sum_equal, (∑ i, ((a i).re) ⋅ (x : ℂ) ^ i.val) = ∑ i, a i ⋅ x ^ i.val
      := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By complexified_sum_real_value and coefficients,
        (((∑ i, (a i).re ⋅ x ^ i.val : ℝ) : ℂ)) = 0
      := by
        rw [← complexified_sum_real_value (fun i ↦ (a i).re) x, this, ← coefficients x]
        exact ‹∀ x : ℝ, P x = 0› x
    We have (((∑ i, (a i).re ⋅ x ^ i.val))) = ((0 : ℝ) : ℂ) using real_cast_zero
      := by rw [this, real_cast_zero]
    By real_cast_injective, (∑ i, (a i).re ⋅ x ^ i.val) = 0
      := real_cast_injective this
  We claim that ∀ x : ℝ, (∑ i, (a i).re ⋅ x ^ i.val) =
      ∑ i : Fin (n + 1), 0 ⋅ x ^ i.val
    Let x ∈ ℝ
    By zero_mul, the desired result holds
      := by
        simp only [zero_mul, Finset.sum_const_zero]
        exact ‹∀ x : ℝ, (∑ i, (a i).re ⋅ x ^ i.val) = 0› x
  By polynomial_coefficients_unique, ∀ i, (a i).re = 0
    := fun i ↦ (polynomial_coefficients_unique (F := ℝ)
      (m := n) (n := n) (a := fun j ↦ (a j).re)
      (b := fun _ : Fin (n + 1) ↦ 0) this).2.2 i i rfl
  We claim that ∀ i : Fin (n + 1), a i = 0
    Let i ∈ Fin (n + 1)
    By real_cast_zero, a i = 0
      := by rw [← ‹∀ i, ((a i).re) = a i› i, ‹∀ i, (a i).re = 0› i, real_cast_zero]
  We claim that ∀ z : ℂ, P z = 0
    Let z ∈ ℂ
    We claim that ∀ i : Fin (n + 1), a i ⋅ z ^ i.val = 0
      Let i ∈ Fin (n + 1)
      Then a i ⋅ z ^ i.val = 0
        := by rw [‹∀ i : Fin (n + 1), a i = 0› i]; ring
    By sum_equal, (∑ i, a i ⋅ z ^ i.val) = ∑ _i : Fin (n + 1), 0
      := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By coefficients and sum_zero, P z = 0
      := by rw [coefficients z, this]; exact sum_zero Finset.univ
  Then P = 0
    := funext this

Theorem complex_polynomials_equal_on_reals
  Let P, Q ∈ polynomials (F := ℂ).
  Suppose ∀ x : ℝ, P x = Q (x).
  Then P = Q.
Proof
  Define r = fun z : ℂ ↦ (-1) ⋅ Q z
  By polynomial_scalar_mul, r ∈ polynomials (F := ℂ)
    := polynomial_scalar_mul ‹Q ∈ polynomials (F := ℂ)› (-1)
  By polynomial_add, P + r ∈ polynomials (F := ℂ)
    := polynomial_add ‹P ∈ polynomials (F := ℂ)› this
  We claim that ∀ x : ℝ, (P + r) x = 0
    Let x ∈ ℝ
    We have (P + r) x = P x + (-1) ⋅ Q x
      := rfl
    Then (P + r) x = 0
      := by rw [this, ‹∀ x : ℝ, P x = Q x› x]; ring
  By complex_polynomial_zero_on_reals, P + r = 0
    := complex_polynomial_zero_on_reals ‹P + r ∈ polynomials (F := ℂ)› this
  We claim that ∀ z : ℂ, P z = Q z
    Let z ∈ ℂ
    We have P z + (-1) ⋅ Q z = 0
      := congrFun ‹P + r = 0› z
    We have P z - Q z = P z + (-1) ⋅ Q z
      := by ring
    Hence P z - Q z = 0
      := this.trans ‹P z + (-1) ⋅ Q z = 0›
    By sub_eq_zero, P z = Q z
      := sub_eq_zero.mp this
  Then P = Q
    := funext this

end ComplexFacts

end Arta.Almanac.PolynomialFunctions
