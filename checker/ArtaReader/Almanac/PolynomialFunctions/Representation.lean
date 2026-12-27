import ArtaReader.Almanac.PolynomialFunctions.Degree
import ArtaReader.Almanac.PolynomialFunctions.Coefficients
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
The connection to formal polynomials. Books continue to state their results about
functions; this chunk makes the finite-coefficient representation available to
library proofs. Its extensionality results require an infinite field.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree

-- A finite representation of zero still has one position, holding its zero coefficient.
register_junk_convention "zero polynomial coefficient-list length"
    for "Polynomial.natDegree" on AddMonoidAlgebra at "x0 = 0"
  natural_degree_of_zero : ∀ (S : Type) [Semiring S],
      _root_.Polynomial.natDegree (0 : _root_.Polynomial S) = 0 :=
    fun _ _ ↦ _root_.Polynomial.natDegree_zero

variable {F : Type*}
Throughout, suppose _root_.Field F

Theorem evaluation_representation
  Let P : _root_.Polynomial F and z ∈ F
  Then, under zero polynomial coefficient-list length,
    P.eval z = ∑ i : Fin (P.natDegree + 1), P.coeff i.val ⋅ z ^ i.val
Proof
  We have P.eval z = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i ⋅ z ^ i
    := _root_.Polynomial.eval_eq_sum_range z
  Hence P.eval z = ∑ i : Fin (P.natDegree + 1), P.coeff i.val ⋅ z ^ i.val
    := by rw [this, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ P.coeff i ⋅ z ^ i)]

Theorem evaluation_is_polynomial
  Let P : _root_.Polynomial F
  Then, under zero polynomial coefficient-list length,
    (fun z : F ↦ P.eval z) is a polynomial function
Proof
  Take P.natDegree
  Take fun i : Fin (P.natDegree + 1) ↦ P.coeff i.val
  By evaluation_representation, the desired result holds
    := evaluation_representation P

Definition toPolynomial
  Let p : F → F
  Define toPolynomial p = if p is a polynomial function then
    fromCoefficients (coefficientRepresentation p).2 else 0

Theorem toPolynomial_eval
  Let p : F → F
  Suppose p is a polynomial function
  Let z ∈ F
  Then (toPolynomial p).eval z = p z
Proof
  By coefficientRepresentation_spec and fromCoefficients_eval, the desired result holds
    := by rw [toPolynomial, ite_eq_left ‹PolynomialFunction p›, fromCoefficients_eval,
      coefficientRepresentation_spec ‹PolynomialFunction p›]

section InfiniteField

Throughout, suppose Infinite F

Theorem toPolynomial_of_representation
  Let m ∈ ℕ and p : F → F and a : Fin (m + 1) → F
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
  Then toPolynomial p = fromCoefficients a
Proof
  We have p is a polynomial function
    := ⟨m, a, ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›⟩
  We claim that ∀ z : F, (toPolynomial p).eval z = (fromCoefficients a).eval z
    Let z ∈ F
    By toPolynomial_eval and fromCoefficients_eval, the desired result holds
      := by rw [toPolynomial_eval ‹PolynomialFunction p›, fromCoefficients_eval,
        ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›]
  Hence toPolynomial p = fromCoefficients a
    := _root_.Polynomial.funext this

Theorem toPolynomial_evaluation
  Let P : _root_.Polynomial F
  Then toPolynomial (fun z : F ↦ P.eval z) = P
Proof
  We have (fun z : F ↦ P.eval z) is a polynomial function
    := evaluation_is_polynomial P
  We claim that ∀ z : F, (toPolynomial (fun y : F ↦ P.eval y)).eval z = P.eval z
    Let z ∈ F
    By toPolynomial_eval, the desired result holds
      := toPolynomial_eval ‹PolynomialFunction (fun z : F ↦ P.eval z)› z
  Hence toPolynomial (fun z : F ↦ P.eval z) = P
    := _root_.Polynomial.funext this

Theorem degree_evaluation
  Let P : _root_.Polynomial F
  Then, under total polynomial degree,
    degree (fun z : F ↦ P.eval z) = P.degree
Proof
  We consider the cases P = 0 and ¬ P = 0
  Case P = 0
    We have (fun z : F ↦ P.eval z) = 0
      := by simp only [this, _root_.Polynomial.eval_zero, Pi.zero_def]
    By degree, degree (fun z : F ↦ P.eval z) = ⊥
      := (degree_spec _).1 this
    Hence degree (fun z : F ↦ P.eval z) = P.degree
      := by rw [this, ‹P = 0›, _root_.Polynomial.degree_zero]
  Case ¬ P = 0
    We have P.coeff P.natDegree ≠ 0
      := _root_.Polynomial.leadingCoeff_ne_zero.mpr this
    We have (fun z : F ↦ P.eval z) has degree P.natDegree
      := ⟨fun i ↦ P.coeff i.val, this, evaluation_representation P⟩
    By degree, degree (fun z : F ↦ P.eval z) = (P.natDegree : WithBot ℕ)
      := by rw [← (degree_spec _).2.1 P.natDegree]; exact this
    Hence degree (fun z : F ↦ P.eval z) = P.degree
      := by rw [this, _root_.Polynomial.degree_eq_natDegree ‹P ≠ 0›]

Theorem toPolynomial_degree
  Let p : F → F
  Suppose p is a polynomial function
  Then, under total polynomial degree, (toPolynomial p).degree = degree p
Proof
  We claim that ∀ z : F, (toPolynomial p).eval z = p z
    Let z ∈ F
    By toPolynomial_eval, the desired result holds
      := toPolynomial_eval ‹PolynomialFunction p› z
  We have (fun z : F ↦ (toPolynomial p).eval z) = p
    := funext this
  By degree_evaluation, the desired result holds
    := by rw [← degree_evaluation, this]

Theorem toPolynomial_coefficient
  Let p : F → F and k ∈ ℕ
  Then (toPolynomial p).coeff k = polynomialCoefficient p k
Proof
  We consider the cases p is a polynomial function and ¬ p is a polynomial function
  Case p is a polynomial function
    By coefficientRepresentation_spec, ∀ z : F,
      p z = ∑ i, (coefficientRepresentation p).2 i ⋅ z ^ i.val
      := coefficientRepresentation_spec ‹PolynomialFunction p›
    By polynomialCoefficient, polynomialCoefficient p k =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), (coefficientRepresentation p).2 j
      := (polynomialCoefficient_spec p k).1 ‹PolynomialFunction p› _ _ this
    By fromCoefficients_coeff, the desired result holds
      := by rw [toPolynomial, ite_eq_left ‹PolynomialFunction p›, fromCoefficients_coeff, this]
  Case ¬ p is a polynomial function
    By polynomialCoefficient, polynomialCoefficient p k = 0
      := (polynomialCoefficient_spec p k).2 this
    The desired result follows from the definition of toPolynomial
      := by rw [toPolynomial, ite_eq_right ‹¬ PolynomialFunction p›, _root_.Polynomial.coeff_zero, this]

end InfiniteField

end Arta.Almanac.PolynomialFunctions
