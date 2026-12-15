import Corpus.Axler.Ch7A

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical Arta.Almanac.Degrees

open Arta.Almanac.Identifications

open Arta.Almanac.PolynomialFunctions (linear_factors_monic monic_constant_one monic_has_degree monic_product monic_scalar_factor
  quadratic_factors_monic quadratic_polynomial_degree quadratic_polynomial_representation)

open scoped Arta.Almanac.PolynomialFunctions

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.
Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂".
Throughout, we think of ℝ as a subfield of ℂ.
-- LADR 1.6, line 731: "𝐅 stands for either 𝐑 or 𝐂", together with 1.1.
Throughout, we think of ℝ as a subfield of F.
-- LADR 2.11, lines 1952 and 1955: "degree −∞" and "−∞ < 𝑚".
Throughout, we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}.
open Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets

Throughout, let V be an inner product space over F.

Theorem inner_add_left
  Let u, v, w ∈ V.
  Then ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫.
Proof
  Then ⟪u + v, w⟫ = ⟪u, w⟫ + ⟪v, w⟫
    := InnerProductSpace.inner_product_laws.2.2.1 u v w

Theorem inner_scale_left
  Let a ∈ F and u, v ∈ V.
  Then ⟪a • u, v⟫ = a ⋅ ⟪u, v⟫.
Proof
  Then ⟪a • u, v⟫ = a ⋅ ⟪u, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.1 a u v

Theorem inner_scale_right
  Let a ∈ F and u, v ∈ V.
  Then ⟪u, a • v⟫ = star a ⋅ ⟪u, v⟫.
Proof
  Then ⟪u, a • v⟫ = star a ⋅ ⟪u, v⟫ using 6.6
    := inner_basic.2.2.2.2 a u v

Theorem norm_square_inner
  Let v ∈ V.
  Then ‖v‖ ^ 2 = re ⟪v, v⟫.
Proof
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  By Arta.Almanac.Reals.sqrt_square, ‖v‖ ^ 2 = re ⟪v, v⟫
    := Arta.Almanac.Reals.sqrt_square this

Theorem norm_positive
  Let v ∈ V.
  Suppose v ≠ 0.
  Then 0 < ‖v‖.
Proof
  We have 0 ≤ re ⟪v, v⟫
    := inner_self_nonnegative v
  We have 0 ≤ ‖v‖ using Arta.Almanac.Reals.sqrt_nonnegative
    := Arta.Almanac.Reals.sqrt_nonnegative this
  We have ‖v‖ = 0 → v = 0 using 6.9
    := (norm_basic v).1.mp
  We have ‖v‖ ≠ 0
    := mt this ‹v ≠ 0›
  Suppose for a contradiction that ¬ 0 < ‖v‖
  We have ‖v‖ = 0
    := by linarith
  This is a contradiction

Theorem operator_square_apply
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then (T ^ 2) v = T (T v).
Proof
  Then (T ^ 2) v = T (T v)
    := rfl

Theorem invertible_of_nonzero
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Suppose ∀ v : V, v ≠ 0 → T v ≠ 0.
  Then T is invertible.
Proof
  We claim that ∀ v ∈ null T, v = 0
    Let v ∈ null T
    Suppose for a contradiction that v ≠ 0
    Because v ∈ null T, T v = 0
      := ‹v ∈ null T›
    Because v ≠ 0, T v ≠ 0, a contradiction
      := ‹∀ v : V, v ≠ 0 → T v ≠ 0› v ‹v ≠ 0›
  We have 0 ∈ null T using 3.10
    := linear_map_zero T
  We have null T = {0} using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton (null T) 0).mpr ⟨this, ‹∀ v ∈ null T, v = 0›⟩
  Thus T is injective using 3.15
    := (injective_iff_null T).mpr this
  By 3.65, T is invertible, as desired
    := (invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V›
      rfl T).1.mpr this

Theorem 7.26 quadratic_invertible (invertible quadratic expressions)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Let b, c ∈ ℝ.
  Suppose b ^ 2 < 4 ⋅ c.
  Then (T ^ 2 + (b : F) • T + (c : F) • I) is invertible.
Proof
  Define Q = T ^ 2 + (b : F) • T + (c : F) • I
  We claim that ∀ v : V, v ≠ 0 → Q v ≠ 0
    Let v ∈ V
    Suppose v ≠ 0
    We have ⟪Q v, v⟫ = ⟪T (T v), v⟫ + b ⋅ ⟪T v, v⟫ + c ⋅ ⟪v, v⟫
        using inner_add_left and inner_scale_left
      := by rw [map_add_apply, map_add_apply, map_smul_apply, map_smul_apply,
        map_id_spec, operator_square_apply, inner_add_left, inner_add_left,
        inner_scale_left, inner_scale_left]
    We have ⟪T (T v), v⟫ = ⟪T v, T v⟫ using 7.1
      := by rw [(adjoint_spec T).1 ‹IsFiniteDimensional V› (T v) v,
        ← ‹IsSelfAdjoint T›]
    We have re ⟪Q v, v⟫ = ‖T v‖ ^ 2 + b ⋅ re ⟪T v, v⟫ + c ⋅ ‖v‖ ^ 2
        using norm_square_inner
      := by rw [‹⟪Q v, v⟫ = ⟪T (T v), v⟫ + b ⋅ ⟪T v, v⟫ + c ⋅ ⟪v, v⟫›,
        this, real_part_add, real_part_add, real_part_real_mul, real_part_real_mul,
        ← norm_square_inner, ← norm_square_inner]
    We have ‖⟪T v, v⟫‖ ≤ ‖T v‖ ⋅ ‖v‖ using 6.14
      := (cauchy_schwarz (T v) v).1
    We have |b| ⋅ ‖⟪T v, v⟫‖ ≤ |b| ⋅ (‖T v‖ ⋅ ‖v‖)
        using Arta.Almanac.Reals.multiply_le_left
      := Arta.Almanac.Reals.multiply_le_left this (by positivity)
    We have -|b| ⋅ ‖⟪T v, v⟫‖ ≤ b ⋅ re ⟪T v, v⟫
        using real_part_product_lower_bound
      := real_part_product_lower_bound b ⟪T v, v⟫
    Hence re ⟪Q v, v⟫ ≥ ‖T v‖ ^ 2 - |b| ⋅ ‖T v‖ ⋅ ‖v‖ + c ⋅ ‖v‖ ^ 2
      := by nlinarith
    We have |b| ^ 2 = b ^ 2 using absolute_square
      := absolute_square b
    We have ‖T v‖ ^ 2 - |b| ⋅ ‖T v‖ ⋅ ‖v‖ + c ⋅ ‖v‖ ^ 2 =
        (‖T v‖ - |b| ⋅ ‖v‖ / 2) ^ 2 + (c - b ^ 2 / 4) ⋅ ‖v‖ ^ 2
      := by rw [← this]; ring
    We have 0 < ‖v‖ using norm_positive
      := norm_positive ‹v ≠ 0›
    We have 0 < c - b ^ 2 / 4
      := by linarith [‹b ^ 2 < 4 ⋅ c›]
    We have 0 < (c - b ^ 2 / 4) ⋅ ‖v‖ ^ 2
      := by positivity
    We have 0 ≤ (‖T v‖ - |b| ⋅ ‖v‖ / 2) ^ 2
      := by positivity
    Hence 0 < re ⟪Q v, v⟫
      := by
        linarith only [‹RCLike.re ⟪Q v, v⟫ ≥
          ‖T v‖ ^ 2 - |b| ⋅ ‖T v‖ ⋅ ‖v‖ + c ⋅ ‖v‖ ^ 2›,
          ‹‖T v‖ ^ 2 - |b| ⋅ ‖T v‖ ⋅ ‖v‖ + c ⋅ ‖v‖ ^ 2 =
            (‖T v‖ - |b| ⋅ ‖v‖ / 2) ^ 2 + (c - b ^ 2 / 4) ⋅ ‖v‖ ^ 2›,
          ‹0 < (c - b ^ 2 / 4) ⋅ ‖v‖ ^ 2›,
          ‹0 ≤ (‖T v‖ - |b| ⋅ ‖v‖ / 2) ^ 2›]
    Suppose for a contradiction that Q v = 0
    We have ⟪Q v, v⟫ = 0 using 6.6
      := by rw [this]; exact inner_basic.2.1 v
    We have re ⟪Q v, v⟫ = 0 using real_part_zero
      := by rw [this]; exact real_part_zero
    Because 0 < re ⟪Q v, v⟫, re ⟪Q v, v⟫ ≠ 0, a contradiction
      := Arta.Almanac.Reals.positive_nonzero ‹0 < re ⟪Q v, v⟫›
  By invertible_of_nonzero, Q is invertible, as desired
    := invertible_of_nonzero ‹IsFiniteDimensional V› this

Theorem selfAdjoint_minimal_has_no_quadratic_factor
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Let b, c ∈ ℝ and q : F → F.
  Suppose b ^ 2 < 4 ⋅ c.
  Suppose q is monic.
  Then ¬ (∀ z : F, minimalPolynomial T z = q z ⋅ (z ^ 2 + b ⋅ z + c)).
Proof
  Suppose ∀ z : F, minimalPolynomial T z = q z ⋅ (z ^ 2 + b ⋅ z + c)
  Define r = fun z : F ↦ z ^ 2 + b ⋅ z + c
  Define Q = T ^ 2 + (b : F) • T + (c : F) • I
  We have r is a polynomial ∧ r(T) = Q using polynomial_quadratic_operator
    := polynomial_quadratic_operator T b c
  We have q is a polynomial using monic_polynomial
    := monic_polynomial ‹monic q›
  We have minimalPolynomial T = q ⋅ r
    := funext ‹∀ z : F, minimalPolynomial T z = q z ⋅ (z ^ 2 + b ⋅ z + c)›
  By minimalPolynomial_polynomial, (minimalPolynomial T) is a polynomial
    := minimalPolynomial_polynomial ‹IsFiniteDimensional V› T
  By polynomial_product_polynomial, (q ⋅ r) is a polynomial
    := polynomial_product_polynomial ‹PolynomialFunction q›
      ‹PolynomialFunction r ∧ r(T) = Q›.1
  We have (minimalPolynomial T)(T) = (q ⋅ r)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction (minimalPolynomial T)› this
      ‹minimalPolynomial T = q ⋅ r›
  We have (minimalPolynomial T)(T) = (q(T)) ⋅ Q using 5.17
    := by rw [this, (polyApply_mul T ‹PolynomialFunction q›
      ‹PolynomialFunction r ∧ r(T) = Q›.1).1,
      ‹PolynomialFunction r ∧ r(T) = Q›.2]
  We have (minimalPolynomial T)(T) = 0 using 5.24
    := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).2.1
  We have (q(T)) ⋅ Q = 0
    := ‹(minimalPolynomial T)(T) = (q(T)) ⋅ Q›.symm.trans this
  We have Q is invertible using 7.26
    := quadratic_invertible ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsSelfAdjoint T› ‹b ^ 2 < 4 ⋅ c›
  We have Q ⋅ inverse Q = I using 3.61
    := ((inverse_spec Q).1 this).2
  We claim that ∀ v : V, q(T) v = 0
    Let v ∈ V
    We have Q (inverse Q v) = v using operator_composition_apply and map_id_spec
      := by rw [← operator_composition_apply, ‹Q ⋅ inverse Q = I›, map_id_spec]
    Then q(T) v = 0 using operator_composition_apply and map_zero_apply
      := by rw [← this, ← operator_composition_apply,
        ‹(q(T)) ⋅ Q = 0›, map_zero_apply]
  We claim that ∀ v : V, q(T) v = (0 : LinearMap V V) v
    Let v ∈ V
    Then q(T) v = (0 : LinearMap V V) v using map_zero_apply
      := by rw [‹∀ v : V, q(T) v = 0› v, map_zero_apply]
  We have q(T) = 0 using linear_map_ext
    := linear_map_ext this
  By 5.24, (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree (minimalPolynomial T) ≤ degree q
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  Then degree (minimalPolynomial T) ≤ degree q
    := this.2.2 q ⟨‹monic q›, ‹q(T) = 0›⟩
  Choose m ∈ ℕ such that q has degree m using monic_has_degree
    := monic_has_degree ‹monic q›
  We have r has degree 2 using quadratic_polynomial_degree
    := quadratic_polynomial_degree (F := F) b c
  Define a = (![ c, b, 1] : Fin 3 → F)
  We have r is monic using quadratic_polynomial_representation
    := ⟨2, a, rfl, quadratic_polynomial_representation (F := F) b c⟩
  We have degree (q ⋅ r) = degree q + degree r using monic_product
    := (monic_product ‹monic q› this).2
  By 2.11, r has degree 2 ↔ degree r = (2 : ℕ)
    := (degree_spec r).2.1 2
  Then degree r = 2
    := this.mp ‹HasDegree r 2›
  We have degree q = m using 2.11
    := by rw [← (degree_spec q).2.1 m]; exact ‹HasDegree q m›
  We have degree (minimalPolynomial T) = (m + 2 : ℕ)
    := by rw [‹minimalPolynomial T = q ⋅ r›,
      ‹degree (q ⋅ r) = degree q + degree r›, this,
      ‹degree r = 2›]; exact rfl
  We have ((m + 2 : ℕ) : ℕ ∪ {-∞}) ≤ (m : ℕ ∪ {-∞})
    := by
      rw [← this, ← ‹degree q = m›]
      exact ‹degree (minimalPolynomial T) ≤ degree q›
  We have m + 2 ≤ m using withBot_coe_le_iff
    := (withBot_coe_le_iff (m + 2) m).mp this
  But m + 2 ≰ m, a contradiction
    := by omega

Theorem 7.27 minimalPolynomial_selfAdjoint (minimal polynomial of self-adjoint operator)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then ∃ m : ℕ, ∃ a : Fin m → ℝ,
    ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k).
Proof
  We consider the cases F = ℝ and F = ℂ
    := RealOrComplex.eq_real_or_eq_complex F
  Case F = ℝ
    Substituting ℝ for F
      := ‹F = ℝ›
    Define p = minimalPolynomial T
    We have p is monic using 5.24
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).1
    We consider the cases of ∃ c : ℝ, ∀ x, p x = c
    Case ∃ c : ℝ, ∀ x, p x = c
      Choose c ∈ ℝ such that ∀ x, p x = c
        := this
      We have ∀ x, p x = 1 using monic_constant_one
        := monic_constant_one ‹monic p› this
      Define a = fun i : Fin 0 ↦ (Fin.elim0 i : ℝ)
      We claim that ∀ x, p x = ∏ k, (x - a k)
        Let x ∈ ℝ
        Then p x = ∏ k, (x - a k) using product_empty
          := by rw [‹∀ x, p x = 1› x, product_empty]
      Then ∃ m : ℕ, ∃ a : Fin m → ℝ,
          ∀ z : ℝ, minimalPolynomial T z = ∏ k, (z - a k), as desired
        := ⟨0, a, this⟩
    Case ¬ ∃ c : ℝ, ∀ x, p x = c
      We have p is a polynomial using monic_polynomial
        := monic_polynomial ‹monic p›
      Choose c ∈ ℝ such that ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          (∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) using 4.16
        := ⟨(real_factorization ‹PolynomialFunction p› ‹¬ ∃ c : ℝ, ∀ x, p x = c›).choose,
          (real_factorization ‹PolynomialFunction p› ‹¬ ∃ c : ℝ, ∀ x, p x = c›).choose_spec.choose,
          (real_factorization ‹PolynomialFunction p› ‹¬ ∃ c : ℝ, ∀ x, p x = c›).choose_spec.choose_spec.choose,
          (real_factorization ‹PolynomialFunction p› ‹¬ ∃ c : ℝ, ∀ x, p x = c›).choose_spec.choose_spec.choose_spec.1,
          (real_factorization ‹PolynomialFunction p› ‹¬ ∃ c : ℝ, ∀ x, p x = c›).choose_spec.choose_spec.choose_spec.2.1⟩
      Choose l ∈ List ℝ such that ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          (∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod)
        := this
      Choose Q ∈ List (ℝ × ℝ) such that
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          (∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod), and call this factorization
        := this
      Define L = fun x : ℝ ↦ (l.map (fun a ↦ x - a)).prod
      Define P = fun x : ℝ ↦ (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
      We have L is monic using linear_factors_monic
        := linear_factors_monic l
      We have P is monic using quadratic_factors_monic
        := quadratic_factors_monic Q
      We have (L ⋅ P) is monic using monic_product
        := (monic_product ‹monic L› this).1
      We claim that ∀ x, p x = c ⋅ (L ⋅ P) x
        Let x ∈ ℝ
        Then p x = c ⋅ L x ⋅ P x using factorization
                   := factorization.2 x
                 = c ⋅ (L x ⋅ P x), as desired
                   := by ring
      We have c = 1 using monic_scalar_factor
        := monic_scalar_factor ‹monic p› ‹monic (L ⋅ P)› this
      We claim that Q = []
        Suppose for a contradiction that Q ≠ []
        Choose bc ∈ ℝ × ℝ such that ∃ tail : List (ℝ × ℝ), Q = bc :: tail
          := List.exists_cons_of_ne_nil ‹Q ≠ []›
        Choose tail ∈ List (ℝ × ℝ) such that Q = bc :: tail
          := this
        We have bc.1 ^ 2 < 4 ⋅ bc.2 using factorization
          := factorization.1 bc (by rw [this]; exact List.mem_cons_self)
        Define P' = fun x : ℝ ↦ (tail.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        Define q = (L ⋅ P')
        We have P' is monic using quadratic_factors_monic
          := quadratic_factors_monic tail
        We have q is monic using monic_product
          := (monic_product ‹monic L› this).1
        We claim that ∀ x : ℝ, p x = q x ⋅ (x ^ 2 + bc.1 ⋅ x + bc.2)
          Let x ∈ ℝ
          We have p x = L x ⋅ ((x ^ 2 + bc.1 ⋅ x + bc.2) ⋅ P' x) using factorization
            := by rw [factorization.2 x, ‹c = 1›, ‹Q = bc :: tail›,
              List.map_cons, List.prod_cons]; ring
          Then p x = (L x ⋅ P' x) ⋅ (x ^ 2 + bc.1 ⋅ x + bc.2), as desired
            := by rw [this]; ring
        By selfAdjoint_minimal_has_no_quadratic_factor,
            ¬ (∀ x : ℝ, p x = q x ⋅ (x ^ 2 + bc.1 ⋅ x + bc.2)), a contradiction
          := (selfAdjoint_minimal_has_no_quadratic_factor
            ‹IsFiniteDimensional V› ‹V ≠ {0}›
            ‹IsSelfAdjoint T› ‹bc.1 ^ 2 < 4 ⋅ bc.2› ‹monic q›)
      Define a = l.get
      We claim that ∀ x : ℝ, p x = ∏ k, (x - a k)
        Let x ∈ ℝ
        We have p x = (l.map (fun a ↦ x - a)).prod using factorization
          := by rw [factorization.2 x, ‹c = 1›, ‹Q = []›, List.map_nil, List.prod_nil]; ring
        Then p x = ∏ k, (x - a k) using list_product_indexed
          := by rw [this]; exact list_product_indexed l (fun a ↦ x - a)
      Then ∃ m : ℕ, ∃ a : Fin m → ℝ,
          ∀ z : ℝ, minimalPolynomial T z = ∏ k, (z - a k), as desired
        := ⟨l.length, a, this⟩
  Case F = ℂ
    Substituting ℂ for F
      := ‹F = ℂ›
    We have (minimalPolynomial T) is monic using 5.24
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).1
    Choose m ∈ ℕ such that ∃ μ : Fin m → ℂ,
        ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k) using monic_complex_factors
      := monic_complex_factors this
    Choose μ ∈ Fin m → ℂ such that ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)
      := this
    Define a = fun k ↦ re (μ k)
    Define c = fun k ↦ (a k : ℂ)
    We claim that ∀ k, c k = μ k
      Let k ∈ Fin m
      We have μ k - μ k = 0
        := by ring
      We have (∏ j, (μ k - μ j)) = 0 using product_zero_iff
        := (product_zero_iff _).mpr ⟨k, this⟩
      We have minimalPolynomial T (μ k) = 0
        := by rw [‹∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)› (μ k)]; exact this
      We have (μ k) is an eigenvalue of T using 5.27
        := (zeros_minimalPolynomial ‹IsFiniteDimensional V› T (μ k)).mp this
      We have im (μ k) = 0 using 7.12
        := eigenvalue_real ‹IsFiniteDimensional V›
          ‹V ≠ {0}› ‹IsSelfAdjoint T› (μ k) this
      Then c k = μ k using cast_real_part
        := cast_real_part this
    We have c = μ
      := funext this
    We claim that ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - a k)
      Let z ∈ ℂ
      We have minimalPolynomial T z = ∏ k, (z - μ k)
        := ‹∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)› z
      Then minimalPolynomial T z = ∏ k, (z - a k)
        := by rw [← ‹c = μ›] at this; exact this
    Then ∃ m : ℕ, ∃ a : Fin m → ℝ,
        ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - a k), as desired
      := ⟨m, a, this⟩

Theorem scalar_combination_single
  Let n ∈ ℕ and e : Fin n → V and a ∈ F and k ∈ Fin n.
  Then (∑ j, (if j = k then a else 0) • e j) = a • e k.
Proof
  We claim that ∀ j : Fin n, (if j = k then a else 0) • e j = if j = k then a • e k else 0
    Let j ∈ Fin n
    We consider the cases of j = k
    Case j = k
      Then a • e j = a • e k
        := by rw [this]
    Case j ≠ k
      Then 0 • e j = 0 using 1.30
        := zero_smul (e j)
  By Arta.Almanac.FiniteSums.sum_equal,
      (∑ j, (if j = k then a else 0) • e j) = ∑ j : Fin n, (if j = k then a • e k else 0)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then (∑ j, (if j = k then a else 0) • e j) = a • e k using Arta.Almanac.FiniteSums.sum_single
    := by rw [this]; exact Arta.Almanac.FiniteSums.sum_single k (a • e k)

Theorem orthonormal_nonzero
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is orthonormal.
  Then ∀ k, e k ≠ 0.
Proof
  Let k ∈ Fin n
  We have ⟪e k, e k⟫ = 1
    := by rw [‹IsOrthonormal e› k k]; simp
  Suppose for a contradiction that e k = 0
  We have (0 : F) = 1 using 6.6
    := by rw [← ‹⟪e k, e k⟫ = 1›, this]; exact (inner_basic.2.1 0).symm
  But (0 : F) ≠ 1, a contradiction
    := by norm_num

Theorem orthonormal_matrix_diagonal
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis V e.
  Then ((ℳ(T, e)) is diagonal) ↔ ∀ k, (e k) is an eigenvector of T.
Proof
  First suppose (ℳ(T, e)) is diagonal
    Let k ∈ Fin n
    We claim that ∀ j, ℳ(T, e) j k = if j = k then ℳ(T, e) k k else 0, and call this diagonal_entries
      Let j ∈ Fin n
      We consider the cases of j = k
      Case j = k
        Then ℳ(T, e) j k = ℳ(T, e) k k
          := by rw [this]
      Case j ≠ k
        Then ℳ(T, e) j k = 0
          := ‹diagonal_matrix (ℳ(T, e))› j k this
    We claim that ∀ j, ℳ(T, e) j k • e j = (if j = k then ℳ(T, e) k k else 0) • e j
      Let j ∈ Fin n
      Then ℳ(T, e) j k • e j = (if j = k then ℳ(T, e) k k else 0) • e j using diagonal_entries
        := by rw [diagonal_entries j]
    We have T (e k) = ∑ j, ℳ(T, e) j k • e j using 3.31
                      := (matrixOf_spec T e e).1
                        ⟨‹IsOrthonormalBasis Set.univ e›.2,
                          ‹IsOrthonormalBasis Set.univ e›.2⟩ k
                    = ∑ j, (if j = k then ℳ(T, e) k k else 0) • e j
                      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We have T (e k) = ℳ(T, e) k k • e k using scalar_combination_single
      := by rw [this]; exact scalar_combination_single e (ℳ(T, e) k k) k
    We have e k ≠ 0 using orthonormal_nonzero
      := orthonormal_nonzero ‹IsOrthonormalBasis Set.univ e›.1 k
    Then (e k) is an eigenvector of T, as desired
      := ⟨ℳ(T, e) k k, this, ‹T (e k) = ℳ(T, e) k k • e k›⟩
  Conversely, suppose ∀ k, (e k) is an eigenvector of T
    Choose a ∈ Fin n → F such that ∀ k, (e k) is an eigenvector of T with eigenvalue (a k)
      := ⟨fun k ↦ (this k).choose, fun k ↦ (this k).choose_spec⟩
    Define A = fun j k : Fin n ↦ if j = k then a k else 0
    We claim that ∀ k, T (e k) = ∑ j, A j k • e j
      Let k ∈ Fin n
      Then T (e k) = ∑ j, A j k • e j using scalar_combination_single
        := by
          rw [(‹∀ k, eigenvector (e k) T (a k)› k).2]
          exact (scalar_combination_single e (a k) k).symm
    We have A = ℳ(T, e) using matrixOf_characterization
      := matrixOf_characterization ‹IsOrthonormalBasis Set.univ e›.2
        ‹IsOrthonormalBasis Set.univ e›.2 this
    Let j, k ∈ Fin n
    Suppose j ≠ k
    Then ℳ(T, e) j k = 0, as desired
      := by rw [← ‹A = ℳ(T, e)›]; exact ite_eq_right this

Theorem operators_equal_of_matrix
  Let S and T be linear maps from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Suppose ℳ(S, e) = ℳ(T, e).
  Then S = T.
Proof
  Define w = fun k ↦ T (e k)
  We claim that ∀ k, S (e k) = T (e k)
    Let k ∈ Fin n
    We claim that ∀ j, ℳ(S, e) j k • e j = ℳ(T, e) j k • e j
      Let j ∈ Fin n
      Then ℳ(S, e) j k • e j = ℳ(T, e) j k • e j
        := by rw [‹ℳ(S, e) = ℳ(T, e)›]
    We have (∑ j, ℳ(S, e) j k • e j) = ∑ j, ℳ(T, e) j k • e j using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We have S (e k) = ∑ j, ℳ(S, e) j k • e j using 3.31
      := (matrixOf_spec S e e).1 ⟨‹IsBasis e Set.univ›, ‹IsBasis e Set.univ›⟩ k
    Then S (e k) = T (e k) using 3.31
      := by
        rw [this, ‹(∑ j, ℳ(S, e) j k • e j) = ∑ j, ℳ(T, e) j k • e j›]
        exact ((matrixOf_spec T e e).1 ⟨‹IsBasis e Set.univ›, ‹IsBasis e Set.univ›⟩ k).symm
  By 3.4, ∃! R : LinearMap V V, ∀ k, R (e k) = w k
    := linear_map_lemma w ‹IsBasis e Set.univ›
  Then S = T using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this ‹∀ k, S (e k) = T (e k)› (fun _ ↦ rfl)

Theorem selfAdjoint_orthonormal_diagonal
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then ∃ n : ℕ, ∃ e : Fin n → V,
    IsOrthonormalBasis Set.univ e ∧ ℳ(T, e) is diagonal.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin m → ℝ,
      ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k) using 7.27
    := minimalPolynomial_selfAdjoint ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsSelfAdjoint T›
  Choose a ∈ Fin m → ℝ such that
      ∀ z : F, minimalPolynomial T z = ∏ k, (z - a k)
    := this
  Define d = fun k ↦ (a k : F)
  Choose n ∈ ℕ such that ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ ℳ(T, e) is upper triangular using 6.37
    := (orthonormal_upper_triangular_iff ‹IsFiniteDimensional V› T).mpr
      ⟨m, d, this⟩
  Choose e ∈ Fin n → V such that
      IsOrthonormalBasis Set.univ e ∧ ℳ(T, e) is upper triangular
    := this
  We have matrixOf (adjoint T) e e = conjTranspose (matrixOf T e e) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
      ‹IsOrthonormalBasis Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.1
      ‹IsOrthonormalBasis Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.1
  We have ℳ(T, e) = matrixOf (adjoint T) e e
                    := congrArg (fun S ↦ matrixOf S e e) ‹IsSelfAdjoint T›
                  = conjTranspose (ℳ(T, e))
                    := this
  We claim that ℳ(T, e) is diagonal
    Let j, k ∈ Fin n
    Suppose j ≠ k
    We consider the cases j < k and k < j
      := by omega
    Case j < k
      We have ℳ(T, e) k j = 0
        := ‹IsOrthonormalBasis Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.2 k j this
      We have ℳ(T, e) j = conjTranspose (ℳ(T, e)) j
        := congrFun ‹ℳ(T, e) = conjTranspose (ℳ(T, e))› j
      Then ℳ(T, e) j k = star (ℳ(T, e) k j)
        := congrFun this k
      Then ℳ(T, e) j k = 0 using conjugate_zero
        := by rw [this, ‹ℳ(T, e) k j = 0›, conjugate_zero]
    Case k < j
      Then ℳ(T, e) j k = 0
        := ‹IsOrthonormalBasis Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.2 j k this
  Then ∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ ℳ(T, e) is diagonal
    := ⟨n, e, ‹IsOrthonormalBasis Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.1, this⟩

Theorem 7.29 real_spectral (real spectral theorem)
  Let W be an inner product space over ℝ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Then the following are equivalent:
    (a) T is self-adjoint;
    (b) ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℝ) W e ∧ (ℳ(T, e)) is diagonal;
    (c) ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℝ) W e ∧ ∀ k, (e k) is an eigenvector of T.
Proof
  First suppose (a) holds
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal,
        proving that (a) implies (b) using selfAdjoint_orthonormal_diagonal
      := selfAdjoint_orthonormal_diagonal ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹IsSelfAdjoint T›
  Conversely, suppose (b) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    We claim that ∀ j k : Fin n, ℳ(T, e) j k = ℳ(T, e) k j
      Let j, k ∈ Fin n
      We consider the cases of j = k
      Case j = k
        Then ℳ(T, e) j k = ℳ(T, e) k j
          := by rw [this]
      Case j ≠ k
        We have k ≠ j
          := Ne.symm this
        Then ℳ(T, e) j k = ℳ(T, e) k j
          := by
            rw [‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.2 j k ‹j ≠ k›,
              ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.2 k j this]
    We have ℳ(T, e) = conjTranspose (ℳ(T, e)) using Arta.Almanac.Functions.equal_two_variables
      := Arta.Almanac.Functions.equal_two_variables this
    We have matrixOf (adjoint T) e e = conjTranspose (matrixOf T e e) using 7.9
      := matrix_adjoint ‹IsFiniteDimensional W› ‹W ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T
        ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1
        ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1
    We have ℳ(T, e) = ℳ(adjoint T, e)
      := ‹ℳ(T, e) = conjTranspose (ℳ(T, e))›.trans this.symm
    Then T is self-adjoint, proving that (b) implies (a) using operators_equal_of_matrix
      := operators_equal_of_matrix
        ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2 this
  Now suppose (b) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    We have ∀ k, (e k) is an eigenvector of T using orthonormal_matrix_diagonal
      := (orthonormal_matrix_diagonal T this.1).mp this.2
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T,
        proving that (b) implies (c)
      := ⟨n, e, ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1, this⟩
  Now suppose (c) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T
      := this
    We have (ℳ(T, e)) is diagonal using orthonormal_matrix_diagonal
      := (orthonormal_matrix_diagonal T this.1).mpr this.2
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℝ) Set.univ e ∧ (ℳ(T, e)) is diagonal,
        proving that (c) implies (b)
      := ⟨n, e, ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ ∀ k, Eigenvector (e k) T›.1, this⟩

Theorem matrix_column_norm_square
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Let k ∈ Fin n.
  Then ‖T (e k)‖ ^ 2 = ∑ j, ‖ℳ(T, e) j k‖ ^ 2.
Proof
  We have T (e k) = ∑ j, ℳ(T, e) j k • e j using 3.31
    := (matrixOf_spec T e e).1
      ⟨‹IsOrthonormalBasis Set.univ e›.2, ‹IsOrthonormalBasis Set.univ e›.2⟩ k
  Then ‖T (e k)‖ ^ 2 = ∑ j, ‖ℳ(T, e) j k‖ ^ 2 using 6.24
    := by
      rw [this]
      exact norm_sq_orthonormal_combination ‹IsOrthonormalBasis Set.univ e›.1
        (fun j ↦ ℳ(T, e) j k)

Theorem normal_upper_triangular_diagonal
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is normal.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Suppose (ℳ(T, e)) is upper triangular.
  Then (ℳ(T, e)) is diagonal.
Proof
  We have ℳ(adjoint T, e) = conjTranspose (ℳ(T, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We claim that ∀ t : ℕ, ∀ j : Fin n, j.val = t → ∀ k, k ≠ j → ℳ(T, e) j k = 0
    Let t ∈ ℕ
    We use strong induction on t
    Let j ∈ Fin n
    Suppose j.val = t
    We claim that ∀ k : Fin n, k ≠ j → ℳ(T, e) k j = 0
      Let k ∈ Fin n
      Suppose k ≠ j
      We consider the cases k < j and j < k
        := by omega
      Case k < j
        We have j ≠ k
          := ‹k ≠ j›.symm
        By the induction hypothesis, ℳ(T, e) k j = 0
          := ih k.val (by omega) k rfl j this
      Case j < k
        Then ℳ(T, e) k j = 0
          := ‹upper_triangular_matrix (ℳ(T, e))› k j this
    We claim that ∀ k : Fin n, ‖ℳ(T, e) k j‖ ^ 2 =
        if k = j then ‖ℳ(T, e) j j‖ ^ 2 else 0
      Let k ∈ Fin n
      We consider the cases of k = j
      Case k = j
        Then ‖ℳ(T, e) k j‖ ^ 2 = ‖ℳ(T, e) j j‖ ^ 2
          := by rw [this]
      Case k ≠ j
        Then ‖ℳ(T, e) k j‖ ^ 2 = 0 using Arta.Almanac.RealOrComplex.norm_zero
          := by rw [‹∀ k : Fin n, k ≠ j → ℳ(T, e) k j = 0› k this,
            Arta.Almanac.RealOrComplex.norm_zero]; norm_num
    We have ‖T (e j)‖ ^ 2 = ∑ k, ‖ℳ(T, e) k j‖ ^ 2 using matrix_column_norm_square
                            := matrix_column_norm_square T ‹IsOrthonormalBasis Set.univ e› j
                          = ∑ k : Fin n, (if k = j then ‖ℳ(T, e) j j‖ ^ 2 else 0)
                              using Arta.Almanac.FiniteSums.sum_equal
                            := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
                          = ‖ℳ(T, e) j j‖ ^ 2 using Arta.Almanac.FiniteSums.sum_single
                            := Arta.Almanac.FiniteSums.sum_single j (‖ℳ(T, e) j j‖ ^ 2)
    We claim that ∀ k : Fin n, ‖ℳ(adjoint T, e) k j‖ ^ 2 = ‖ℳ(T, e) j k‖ ^ 2
      Let k ∈ Fin n
      We have ‖star (ℳ(T, e) j k)‖ = ‖ℳ(T, e) j k‖ using scalar_norm_conjugate
        := scalar_norm_conjugate (ℳ(T, e) j k)
      Then ‖ℳ(adjoint T, e) k j‖ ^ 2 = ‖ℳ(T, e) j k‖ ^ 2
        := by
          rw [‹ℳ(adjoint T, e) = conjTranspose (ℳ(T, e))›]
          exact congrArg (fun r : ℝ ↦ r ^ 2) this
    We have ‖adjoint T (e j)‖ ^ 2 = ∑ k, ‖ℳ(T, e) j k‖ ^ 2
        using matrix_column_norm_square and Arta.Almanac.FiniteSums.sum_equal
      := by
        rw [matrix_column_norm_square (adjoint T) ‹IsOrthonormalBasis Set.univ e› j]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We have ‖T (e j)‖ = ‖adjoint T (e j)‖ using 7.20
      := (normal_iff_norm_eq ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).mp ‹IsNormal T› (e j)
    Hence (∑ k, ‖ℳ(T, e) j k‖ ^ 2) = ‖ℳ(T, e) j j‖ ^ 2
      := by rw [← ‹‖adjoint T (e j)‖ ^ 2 = ∑ k, ‖ℳ(T, e) j k‖ ^ 2›,
        ← this, ‹‖T (e j)‖ ^ 2 = ‖ℳ(T, e) j j‖ ^ 2›]
    Let k ∈ Fin n
    Suppose k ≠ j
    We have ‖ℳ(T, e) j k‖ = 0 using Arta.Almanac.FiniteSums.zero_away_from_full_square
      := Arta.Almanac.FiniteSums.zero_away_from_full_square
        ‹(∑ k, ‖ℳ(T, e) j k‖ ^ 2) = ‖ℳ(T, e) j j‖ ^ 2› k this
    Then ℳ(T, e) j k = 0 using Arta.Almanac.RealOrComplex.scalar_norm_zero
      := (Arta.Almanac.RealOrComplex.scalar_norm_zero (ℳ(T, e) j k)).mp this
  Let j, k ∈ Fin n
  Suppose j ≠ k
  We have k ≠ j
    := this.symm
  Then ℳ(T, e) j k = 0
    := ‹∀ t : ℕ, ∀ j : Fin n, j.val = t → ∀ k, k ≠ j → ℳ(T, e) j k = 0›
      j.val j rfl k this

Theorem diagonal_product_entry
  Let n ∈ ℕ and A, B : Fin n → Fin n → F.
  Suppose A is diagonal.
  Let j, k ∈ Fin n.
  Then matrix_product A B j k = A j j ⋅ B j k.
Proof
  We claim that ∀ r : Fin n, A j r ⋅ B r k = if r = j then A j j ⋅ B j k else 0
    Let r ∈ Fin n
    We consider the cases of r = j
    Case r = j
      Then A j r ⋅ B r k = A j j ⋅ B j k
        := by rw [this]
    Case r ≠ j
      We have j ≠ r
        := Ne.symm this
      Then A j r ⋅ B r k = 0 using Arta.Almanac.RealOrComplex.zero_mul
        := by rw [‹diagonal_matrix A› j r this, Arta.Almanac.RealOrComplex.zero_mul]
  By Arta.Almanac.FiniteSums.sum_equal,
      matrix_product A B j k = ∑ r : Fin n, (if r = j then A j j ⋅ B j k else 0)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ this r)
  Then matrix_product A B j k = A j j ⋅ B j k using Arta.Almanac.FiniteSums.sum_single
    := by rw [this]; exact Arta.Almanac.FiniteSums.sum_single j (A j j ⋅ B j k)

Theorem diagonal_matrices_commute
  Let n ∈ ℕ and A, B : Fin n → Fin n → F.
  Suppose A is diagonal and B is diagonal.
  Then matrix_product A B = matrix_product B A.
Proof
  It suffices to show that ∀ j k : Fin n, matrix_product A B j k = matrix_product B A j k
      using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables
  Let j, k ∈ Fin n
  We have matrix_product A B j k = A j j ⋅ B j k using diagonal_product_entry
    := diagonal_product_entry B ‹diagonal_matrix A› j k
  We have matrix_product B A j k = B j j ⋅ A j k using diagonal_product_entry
    := diagonal_product_entry A ‹diagonal_matrix B› j k
  We consider the cases of j = k
  Case j = k
    Then matrix_product A B j k = matrix_product B A j k
      := by rw [‹matrix_product A B j k = A j j ⋅ B j k›,
        ‹matrix_product B A j k = B j j ⋅ A j k›, this]; ring
  Case j ≠ k
    Then matrix_product A B j k = matrix_product B A j k
      := by rw [‹matrix_product A B j k = A j j ⋅ B j k›,
        ‹matrix_product B A j k = B j j ⋅ A j k›,
        ‹diagonal_matrix B› j k this, ‹diagonal_matrix A› j k this]; ring

Theorem diagonal_operator_normal
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis Set.univ e.
  Suppose (ℳ(T, e)) is diagonal.
  Then T is normal.
Proof
  We have ℳ(adjoint T, e) = conjTranspose (ℳ(T, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We claim that ℳ(adjoint T, e) is diagonal
    Let j, k ∈ Fin n
    Suppose j ≠ k
    We have k ≠ j
      := this.symm
    We have ℳ(T, e) k j = 0
      := ‹diagonal_matrix (ℳ(T, e))› k j this
    We have ℳ(adjoint T, e) j = conjTranspose (ℳ(T, e)) j
      := congrFun ‹ℳ(adjoint T, e) = conjTranspose (ℳ(T, e))› j
    Then ℳ(adjoint T, e) j k = star (ℳ(T, e) k j)
      := congrFun this k
    Then ℳ(adjoint T, e) j k = 0 using conjugate_zero
      := by rw [this, ‹ℳ(T, e) k j = 0›, conjugate_zero]
  We have matrix_product (ℳ(T, e)) (ℳ(adjoint T, e)) =
      matrix_product (ℳ(adjoint T, e)) (ℳ(T, e)) using diagonal_matrices_commute
    := diagonal_matrices_commute ‹diagonal_matrix (ℳ(T, e))› this
  We have ℳ(T ⋅ adjoint T, e) = matrix_product (ℳ(T, e)) (ℳ(adjoint T, e)) using 3.43
                                := matrixOf_comp (adjoint T) T
                                         ‹IsOrthonormalBasis Set.univ e›.2
                                         ‹IsOrthonormalBasis Set.univ e›.2
                                         ‹IsOrthonormalBasis Set.univ e›.2
                              = matrix_product (ℳ(adjoint T, e)) (ℳ(T, e))
                                := this
                              = ℳ(adjoint T ⋅ T, e) using 3.43
                                := (matrixOf_comp T (adjoint T)
                                         ‹IsOrthonormalBasis Set.univ e›.2
                                         ‹IsOrthonormalBasis Set.univ e›.2
                                         ‹IsOrthonormalBasis Set.univ e›.2).symm
  Then T is normal using operators_equal_of_matrix
    := operators_equal_of_matrix ‹IsOrthonormalBasis Set.univ e›.2 this

Theorem 7.31 complex_spectral (complex spectral theorem)
  Let W be an inner product space over ℂ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Then the following are equivalent:
    (a) T is normal;
    (b) ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℂ) W e ∧ (ℳ(T, e)) is diagonal;
    (c) ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℂ) W e ∧ ∀ k, (e k) is an eigenvector of T.
Proof
  First suppose (a) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is upper triangular using 6.38
      := schur ‹IsFiniteDimensional W› T
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is upper triangular
      := this
    We have (ℳ(T, e)) is diagonal using normal_upper_triangular_diagonal
      := normal_upper_triangular_diagonal ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹IsNormal T› this.1 this.2
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal,
        proving that (a) implies (b)
      := ⟨n, e, ‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧ upper_triangular_matrix (ℳ(T, e))›.1, this⟩
  Conversely, suppose (b) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    Then T is normal, proving that (b) implies (a) using diagonal_operator_normal
      := diagonal_operator_normal ‹IsFiniteDimensional W›
        ‹W ≠ {0}› this.1 this.2
  Now suppose (b) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    We have ∀ k, (e k) is an eigenvector of T using orthonormal_matrix_diagonal
      := (orthonormal_matrix_diagonal T this.1).mp this.2
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T,
        proving that (b) implies (c)
      := ⟨n, e, ‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1, this⟩
  Now suppose (c) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T
      := this
    Choose e ∈ Fin n → W such that
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, (e k) is an eigenvector of T
      := this
    We have (ℳ(T, e)) is diagonal using orthonormal_matrix_diagonal
      := (orthonormal_matrix_diagonal T this.1).mpr this.2
    Then ∃ n : ℕ, ∃ e : Fin n → W,
        IsOrthonormalBasis (F := ℂ) Set.univ e ∧ (ℳ(T, e)) is diagonal,
        proving that (c) implies (b)
      := ⟨n, e, ‹IsOrthonormalBasis (F := ℂ) Set.univ e ∧ ∀ k, Eigenvector (e k) T›.1, this⟩

end Corpus.Axler
