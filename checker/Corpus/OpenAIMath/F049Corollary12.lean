-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F049Theorem11
import ArtaReader.Almanac.RingIdentities
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat

open MvPolynomial Arta.Almanac.Algebra Arta.Almanac.Polynomial
open Arta.Almanac.Complex (zero_not_unit)

set_option maxHeartbeats 3000000

namespace Corpus.OpenAIMath.F049Book

arta_book

Lemma critical_fibre
  eval ![2, 0, -1 / 2, 1 / 2] F = -1.
Proof
  By the definition of F, eval ![2, 0, -1 / 2, 1 / 2] F = -1, as desired
    := by norm_num [F, p, x, y, s, S, hom_add, hom_sub, hom_mul, hom_pow, hom_neg,
      hom_one, hom_ofNat, Arta.Almanac.Polynomial.evaluation_variable,
      vector_zero, vector_one, vector_at_two, vector_three, vector_head, vector_tail]

Corollary smooth_zero_fibre
  Algebra.Smooth ℂ (R ⧸ Ideal.span {F}).
Proof
  By 1.1, Algebra.Smooth ℂ (R ⧸ Ideal.span {F}), as desired
    := smooth_of_polynomial_equiv main.1

Definition triangular_derivation
  Define D = ((X 0 : R) • pderiv 1 - (3 ⋅ (X 1 : R) ^ 2) • pderiv 2 +
    (2 ⋅ (X 1 : R)) • pderiv 3 : Derivation ℂ R R).

Lemma triangular_h
  D (X 0) = 0.
Proof
  By the definition of D, D (X 0) = 0, as desired
    := by simp only [D, derivation_add_apply, derivation_sub_apply, derivation_smul_apply,
        scalar_multiply, derivative_variable, single_apply, Fin.isValue, Fin.reduceEq, ite_false]; ring

Lemma triangular_x
  D x = 0.
Proof
  By the definition of D, D x = 0, as desired
    := by simp only [D, x, derivation_add_apply, derivation_sub_apply,
        derivation_smul_apply, scalar_multiply, derivative_add, derivative_mul,
        derivative_pow, derivative_variable, single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; ring

Lemma triangular_y
  D y = 0.
Proof
  By the definition of D, D y = 0, as desired
    := by simp only [D, y, derivation_add_apply, derivation_sub_apply,
        derivation_smul_apply, scalar_multiply, derivative_add, derivative_mul,
        derivative_neg, derivative_pow, derivative_variable, single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; ring

Lemma triangular_s
  D s = 0.
Proof
  By the definition of D, D s = 0, as desired
    := by simp only [D, s, S, derivation_add_apply, derivation_sub_apply,
        derivation_smul_apply, scalar_multiply, derivative_add, derivative_sub, derivative_mul,
        derivative_pow, derivative_ofNat, derivative_variable, single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]; ring

Corollary 1.2 every_dimension
  Let n ∈ ℕ.
  Suppose 4 ≤ n.
  Then there exists f ∈ MvPolynomial (Fin n) ℂ such that
    Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {f}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ) ∧ ¬ (f is a coordinate).
Proof
  Define f = rename (fun i ↦ initialVariables (m := 4) (n := n) i) F
  Take f
  By 1.1, Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {f}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ)
    := adjoin_quotient_variables F main.1 (by omega) (by omega)
  Define P : Fin 4 → ℂ = ![2, 0, -1 / 2, 1 / 2]
  Define P' = extendPoint (n := n) P
  Note that ∀ i : Fin n, 4 ≤ i.val → pderiv i f = 0
    := derivative_unused F (by omega)
  By 1.1, ∀ i : Fin 4,
      eval P' (pderiv (initialVariables (m := 4) (n := n) i) f) = 0
    := extended_derivatives F P (by omega) main.2.1
  Hence ∀ i, eval P' (pderiv i f) = 0
    := all_extended_derivatives F P (by omega) this
      ‹∀ i : Fin n, 4 ≤ i.val → pderiv i f = 0›
  We claim that ¬ (f is a coordinate)
    Suppose for a contradiction that f is a coordinate
    Choose e ∈ (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) such that
        ∃ i : Fin n, i.val = 0 ∧ e (X i) = f
      := this
    Choose i ∈ Fin n such that i.val = 0 ∧ e (X i) = f
      := ‹∃ i : Fin n, i.val = 0 ∧ e (X i) = f›
    Because e (X i) = f, ∀ j, jacobian e P' i j = 0
      := by simpa only [jacobian, ‹e (X i) = f›] using ‹∀ i, eval P' (pderiv i f) = 0›
    Then (jacobian e P').det = 0
      := Arta.Almanac.Matrix.determinant_zero_row i this
    But IsUnit (jacobian e P')
      := jacobian_isUnit e P'
    Then IsUnit (0 : ℂ), which contradicts zero_not_unit
      := by
        rw [Arta.Almanac.Matrix.matrix_unit_det] at this
        rw [‹(jacobian e P').det = 0›] at this
        exact this
  Thus Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {f}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ) ∧ ¬ (f is a coordinate), as desired
    := ⟨‹Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {f}) ≃ₐ[ℂ]
      MvPolynomial (Fin (n - 1)) ℂ)›, this⟩

end Corpus.OpenAIMath.F049Book
