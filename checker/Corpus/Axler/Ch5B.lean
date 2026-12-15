import Corpus.Axler.Ch5A
import Corpus.Axler.Ch3E
import Corpus.Axler.Ch3F
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.PolynomialFunctions.ConditionalFactorization

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open scoped Arta.Almanac.Degrees

open Arta.Almanac.Identifications

open Arta.Almanac.PolynomialFunctions (coefficientRepresentation coefficientRepresentation_spec
  degree_le_polynomial_representation monic_complex_factors_of_factorization
  monic_difference_degree monic_has_degree monic_ne_zero monic_one monic_product
  monic_scale_of_hasDegree polynomial_add polynomial_added_representation
  polynomial_at_zero polynomial_common_representation polynomial_normalize
  polynomial_representation_has_degree polynomial_scaled_representation polynomialCoefficient
  quadratic_polynomial_representation represented_polynomial_coefficient
  real_polynomial_root_or_quadratic_of_factorization)
open Arta.Almanac.PolynomialFunctions renaming polynomial_coefficients_unique → polynomial_coefficients_determined

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

-- LADR 2.11, lines 1952 and 1955: "degree −∞" and "−∞ < 𝑚".
Throughout, we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}.

Throughout, let F be ℝ or ℂ.

@[junk_condition]
Theorem constant_polynomial (constant functions are polynomials)
  Let a ∈ F.
  Then (fun _ : F ↦ a) is a polynomial.
Proof
  Then (fun _ : F ↦ a) is a polynomial
    := Arta.Almanac.PolynomialFunctions.constant_polynomial a


@[junk_condition]
Theorem linear_factor_polynomial (a linear factor is a polynomial)
  Let a ∈ F.
  Then (fun z : F ↦ z - a) is a polynomial.
Proof
  Then (fun z : F ↦ z - a) is a polynomial
    := Arta.Almanac.PolynomialFunctions.linear_factor_polynomial a


@[junk_condition]
Theorem hasDegree_polynomial
  Let p : F → F and m ∈ ℕ.
  Suppose p has degree m.
  Then p is a polynomial.
Proof
  Choose a : Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹HasDegree p m›
  Then p is a polynomial, as desired
    := ⟨m, a, this.2⟩

@[junk_condition]
Theorem polynomial_function_add
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (fun z : F ↦ p z + q z) is a polynomial.
Proof
  Then (fun z : F ↦ p z + q z) is a polynomial, as desired using polynomial_add
    := polynomial_add ‹PolynomialFunction p› ‹PolynomialFunction q›

Theorem polyApply_constant
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let c ∈ F.
  Then (fun _ : F ↦ c)(T) = c • I.
Proof
  Define a = fun _ : Fin 1 ↦ c
  We claim that ∀ z : F, c = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    We have (∑ i, a i ⋅ z ^ i.val) = c ⋅ z ^ 0 using sum_one
      := sum_one _
    Thus c = ∑ i, a i ⋅ z ^ i.val using scalar_power_zero
      := by rw [this, scalar_power_zero]; ring
  We have (fun _ : F ↦ c) is a polynomial
    := ⟨0, a, this⟩
  By polynomialEvaluation_spec, (fun _ : F ↦ c)(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec (fun _ : F ↦ c) T) this 0 a
      ‹∀ z : F, c = ∑ i, a i ⋅ z ^ i.val›
  Then (fun _ : F ↦ c)(T) = c • I, as desired using sum_one
    := by rw [this, sum_one]; exact rfl

Theorem polyApply_linear_factor
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then (fun z : F ↦ z - μ)(T) = T - μ • I.
Proof
  Define a = ![-μ, 1]
  We have a 0 = -μ
    := rfl
  We have a 1 = 1
    := rfl
  We claim that ∀ z : F, z - μ = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    We have (∑ i, a i ⋅ z ^ i.val) = a 0 ⋅ z ^ 0 + a 1 ⋅ z ^ 1 using sum_two
      := sum_two _
    Then z - μ = ∑ i, a i ⋅ z ^ i.val using scalar_power_zero and scalar_power_successor
      := by rw [this, ‹a 0 = -μ›, ‹a 1 = 1›, scalar_power_successor z 0, scalar_power_zero]; ring
  We have (fun z : F ↦ z - μ) is a polynomial
    := ⟨1, a, this⟩
  By polynomialEvaluation_spec, (fun z : F ↦ z - μ)(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec (fun z : F ↦ z - μ) T) this 1 a
      ‹∀ z : F, z - μ = ∑ i, a i ⋅ z ^ i.val›
  We have (∑ i, a i • T ^ i.val) = a 0 • T ^ 0 + a 1 • T ^ 1 using sum_two
    := sum_two _
  Hence (fun z : F ↦ z - μ)(T) = (-μ) • I + T using opPower_zero and opPower_one
    := by
      rw [‹(fun z : F ↦ z - μ)(T) = ∑ i, a i • T ^ i.val›, this,
        ‹a 0 = -μ›, ‹a 1 = 1›, opPower_zero, opPower_one, VectorSpace.multiplicative_identity]
  By scalar_neg_smul, (fun z : F ↦ z - μ)(T) = T - μ • I, as desired
    := by
      rw [this, scalar_neg_smul]
      exact VectorSpace.commutativity (F := F) (-(μ • I)) T

Theorem polynomial_eigenvector
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let v ∈ V and μ ∈ F.
  Suppose T v = μ • v.
  Let p ∈ F → F.
  Suppose p is a polynomial.
  Then p(T) v = p μ • v.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  By polyApply_apply, p(T) v = ∑ i, a i • (T ^ i.val) v
    := polyApply_apply (p := p) T (a := a) this v
  We claim that ∀ i : Fin (m + 1), a i • (T ^ i.val) v = (a i ⋅ μ ^ i.val) • v
    Let i ∈ Fin (m + 1)
    By opPower_eigenvector, (T ^ i.val) v = μ ^ i.val • v
      := opPower_eigenvector (T := T) (v := v) (μ := μ) ‹T v = μ • v› (n := i.val)
    Thus a i • (T ^ i.val) v = (a i ⋅ μ ^ i.val) • v
      := by rw [this, VectorSpace.scalar_associativity]
  Hence p(T) v = ∑ i, (a i ⋅ μ ^ i.val) • v using sum_equal
    := by rw [‹p(T) v = ∑ i, a i • (T ^ i.val) v›,
      sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
  By 1.30, 0 • v = 0
    := zero_smul v
  We have (∑ i, (a i ⋅ μ ^ i.val) • v) = (∑ i, a i ⋅ μ ^ i.val) • v using sum_map
    := (sum_map Finset.univ (f := fun c : F ↦ c • v) _ this
      (fun c d ↦ VectorSpace.distributivity_over_scalars c d v)).symm
  Then p(T) v = p μ • v, as desired
    := by rw [‹p(T) v = ∑ i, (a i ⋅ μ ^ i.val) • v›, this,
      ← ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› μ]

Theorem cyclic_list_dependent
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V and n ∈ ℕ.
  Suppose n = dim V.
  Then ¬ ((the list v, T v, …, (T ^ n) v) is linearly independent).
Proof
  Suppose (the list v, T v, …, (T ^ n) v) is linearly independent
  Choose m ∈ ℕ such that ∃ w : Fin m → V, w is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose w ∈ Fin m → V such that w is a basis of V
    := this
  By 2.22, n + 1 ≤ m
    := length_le_length ‹IsFiniteDimensional V›
      (u := fun i : Fin (n + 1) ↦ (T ^ i.val) v)
      ‹LinIndep (the list v, T v, …, (T ^ n) v)› ‹IsBasis w V›.2
  By dim_eq_length, dim V = m
    := dim_eq_length (U := V) (v := w) ‹IsBasis w V›
  This is a contradiction

Theorem cyclic_annihilator_coefficients
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V and n ∈ ℕ.
  Suppose n = dim V.
  Then ∃ a : Fin (n + 1) → F, (∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0.
Proof
  By cyclic_list_dependent, ¬ ((the list v, T v, …, (T ^ n) v) is linearly independent)
    := cyclic_list_dependent ‹IsFiniteDimensional V› T v (n := n)
      ‹n = dim V›
  Choose a ∈ Fin (n + 1) → F such that
      ¬ ((∑ i, a i • (T ^ i.val) v) = 0 → ∀ i, a i = 0)
    := Classical.not_forall.mp this
  Then (∑ i, a i • (T ^ i.val) v) = 0 ∧ ¬ ∀ i, a i = 0
    := Classical.not_imp.mp this
  Choose i ∈ Fin (n + 1) such that a i ≠ 0
    := Classical.not_forall.mp this.2
  Take a
  Then (∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0, as desired
    := ⟨‹(∑ i, a i • (T ^ i.val) v) = 0 ∧ ¬ ∀ i, a i = 0›.1, i, this⟩

Theorem cyclic_polynomial_exists
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then ∃ m : ℕ, ∃ p : F → F, p has degree m ∧ p(T) v = 0.
Proof
  Choose a ∈ Fin (dim V + 1) → F such that
      (∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0 using cyclic_annihilator_coefficients
    := cyclic_annihilator_coefficients ‹IsFiniteDimensional V› T v rfl
  Define p = fun z : F ↦ ∑ i, a i ⋅ z ^ i.val
  We have ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := fun _ ↦ rfl
  Choose m ∈ ℕ such that p has degree m using polynomial_representation_has_degree
    := polynomial_representation_has_degree this
      ‹(∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0›.2
  By polyApply_apply, p(T) v = ∑ i, a i • (T ^ i.val) v
    := polyApply_apply T ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› v
  Hence p(T) v = 0
    := this.trans ‹(∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0›.1
  Take m, p
  Then p has degree m ∧ p(T) v = 0, as desired
    := ⟨‹HasDegree p m›, this⟩

Theorem eigenvalue_from_polynomial_roots
  Suppose ∀ p : F → F, p is a polynomial →
    ¬ (∃ c : F, ∀ z : F, p z = c) → ∃ z : F, p z = 0.
  Let W be a vector space over F.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Then ∃ μ : F, μ is an eigenvalue of T.
Proof
  We claim that ∃ v : W, v ≠ 0
    Suppose not
    We have ∀ v : W, v = 0
      := by inspection
    We have W = {0} using Arta.Almanac.Sets.equal_singleton
      := (Arta.Almanac.Sets.equal_singleton W 0).mpr
        ⟨True.intro, fun v _ ↦ this v⟩
    This is a contradiction
  Choose v ∈ W such that v ≠ 0
    := this
  Define kills = fun m : ℕ ↦ ∃ p : F → F, p has degree m ∧ p(T) v = 0
  By cyclic_polynomial_exists, ∃ m : ℕ, kills m
    := cyclic_polynomial_exists ‹IsFiniteDimensional W› T v
  Choose m ∈ ℕ such that kills m ∧ ∀ k < m, ¬ kills k using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness (P := kills) this
  Choose p ∈ F → F such that p has degree m ∧ p(T) v = 0
    := ‹kills m ∧ ∀ k < m, ¬ kills k›.1
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this.1
  We have p is a polynomial
    := ⟨m, a, this.2⟩
  By hasDegree_ne_zero, p ≠ 0
    := hasDegree_ne_zero (p := p) (m := m) ‹HasDegree p m ∧ p(T) v = 0›.1
  We claim that ¬ (∃ c : F, ∀ z : F, p z = c)
    Suppose ∃ c : F, ∀ z : F, p z = c
    Choose c ∈ F such that ∀ z : F, p z = c
      := this
    We have p = fun _ : F ↦ c
      := funext this
    We have (fun _ : F ↦ c) is a polynomial using constant_polynomial
      := constant_polynomial c
    We have p(T) = (fun _ : F ↦ c)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction p› this ‹p = fun _ : F ↦ c›
    By polyApply_constant, p(T) = c • I
      := by rw [this]; exact polyApply_constant T c
    We have (c • I (V := W)) v = c • I v using map_smul
      := map_smul_spec c (I (F := F) (V := W)) v
    We have p(T) v = c • v using I
      := by rw [‹p(T) = c • I›, this, map_id_spec]
    Hence c • v = 0
      := this.symm.trans ‹HasDegree p m ∧ p(T) v = 0›.2
    By scalar_times_nonzero, c = 0
      := scalar_times_nonzero (a := c) (v := v) ‹v ≠ 0› this
    Hence p = 0, a contradiction
      := by rw [‹p = fun _ : F ↦ c›, this]; exact rfl
  We claim that 0 < m
    Suppose not
    We have m = 0
      := by omega
    Substituting 0 for m
    We claim that ∀ z : F, p z = a 0
      Let z ∈ F
      We have p z = ∑ i, a i ⋅ z ^ i.val
        := ‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z
      We have (∑ i, a i ⋅ z ^ i.val) = a 0 ⋅ z ^ 0 using sum_one
        := sum_one _
      Thus p z = a 0 using scalar_power_zero
        := by rw [‹p z = ∑ i, a i ⋅ z ^ i.val›, this, scalar_power_zero]; ring
    Then ∃ c : F, ∀ z : F, p z = c, a contradiction
      := ⟨a 0, this⟩
  Choose μ ∈ F such that p μ = 0
    := ‹∀ p : F → F, PolynomialFunction p →
      ¬ (∃ c : F, ∀ z : F, p z = c) → ∃ z : F, p z = 0› p
        ‹PolynomialFunction p› ‹¬ (∃ c : F, ∀ z : F, p z = c)›
  By 4.6, ∃ q ∈ polynomials,
      q has degree (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z
    := (zero_iff_factor ‹0 < m› ‹PolynomialFunction p› μ
      ‹HasDegree p m ∧ p(T) v = 0›.1).mp ‹p μ = 0›
  Choose q ∈ polynomials (F := F) such that
      q has degree (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z
    := this
  We have q is a polynomial
    := ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.1
  We have q has degree (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z
    := ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.2
  Define r = fun z : F ↦ z - μ
  Define b = ![-μ, 1]
  We claim that ∀ z : F, r z = ∑ i, b i ⋅ z ^ i.val
    Let z ∈ F
    We have (∑ i, b i ⋅ z ^ i.val) = (-μ) ⋅ z ^ 0 + 1 ⋅ z ^ 1 using sum_two
      := sum_two _
    Then r z = ∑ i, b i ⋅ z ^ i.val using scalar_power_zero and scalar_power_successor
      := by rw [this, scalar_power_successor z 0, scalar_power_zero]; simp only [r]; ring
  We have r is a polynomial
    := ⟨1, b, this⟩
  We have p = r ⋅ q
    := funext ‹HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.2
  We have (r ⋅ q) is a polynomial using polynomial_product_polynomial
    := polynomial_product_polynomial ‹PolynomialFunction r› ‹PolynomialFunction q›
  We have p(T) = (r ⋅ q)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction p› this ‹p = r ⋅ q›
  By 5.17, p(T) = (r(T)) ⋅ (q(T))
    := by rw [this]; exact (polyApply_mul (p := r) (q := q) (T := T) ‹PolynomialFunction r› ‹PolynomialFunction q›).1
  We have r(T) = T - μ • I (V := W) using polyApply_linear_factor
    := polyApply_linear_factor T μ
  We have (T - μ • I (V := W)) (q(T) v) = 0 using operator_composition_apply
    := by
      rw [← this, ← operator_composition_apply, ← ‹p(T) = (r(T)) ⋅ (q(T))›]
      exact ‹HasDegree p m ∧ p(T) v = 0›.2
  We claim that q(T) v ≠ 0
    Suppose q(T) v = 0
    We have kills (m - 1)
      := ⟨q, ‹HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.1, this⟩
    We have m - 1 < m
      := by omega
    Because m - 1 < m, ¬ kills (m - 1), a contradiction
      := ‹kills m ∧ ∀ k < m, ¬ kills k›.2 (m - 1) ‹m - 1 < m›
  By shifted_operator_zero, T (q(T) v) = μ • q(T) v
    := (shifted_operator_zero T μ (q(T) v)).mp
      ‹(T - μ • I (F := F) (V := W)) (q(T) v) = 0›
  Take μ
  Then μ is an eigenvalue of T, as desired
    := ⟨q(T) v, ‹q(T) v ≠ 0›, this⟩

Theorem 5.19 exists_eigenvalue (existence of eigenvalues)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Then ∃ μ : ℂ, μ is an eigenvalue of T.
Proof
  We claim that ∀ p : ℂ → ℂ, p is a polynomial →
      ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c) → ∃ z : ℂ, p z = 0
    Let p ∈ ℂ → ℂ
    Suppose p is a polynomial
    Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)
    By 4.12, ∃ z : ℂ, p z = 0
      := fta ‹PolynomialFunction p› this
  By eigenvalue_from_polynomial_roots, ∃ μ : ℂ, μ is an eigenvalue of T, as desired
    := eigenvalue_from_polynomial_roots this ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T

Definition 5.21 monic (monic polynomial)
  Let p : F → F.
  p is monic iff ∃ m : ℕ, ∃ a : Fin (m + 1) → F,
    a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.

@[junk_condition]
Theorem monic_polynomial
  Let p ∈ F → F.
  Suppose p is monic.
  Then p is a polynomial.
Proof
  Then p is a polynomial
    := Arta.Almanac.PolynomialFunctions.monic_polynomial ‹monic p›

@[junk_condition]
Theorem polynomial_smul
  Let p : F → F and c ∈ F.
  Suppose p is a polynomial.
  Then (fun z : F ↦ c ⋅ p z) is a polynomial.
Proof
  Then (fun z : F ↦ c ⋅ p z) is a polynomial
    := Arta.Almanac.PolynomialFunctions.polynomial_smul (c := c) ‹PolynomialFunction p›

Theorem polyApply_smul
  Let V be a vector space over F.
  Let p : F → F and c ∈ F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Then (fun z : F ↦ c ⋅ p z)(T) = c • p(T).
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  By polynomial_scaled_representation, ∀ z : F, c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val
    := polynomial_scaled_representation this (c := c)
  Define b = fun i : Fin (m + 1) ↦ c ⋅ a i
  We have (fun z : F ↦ c ⋅ p z) is a polynomial using polynomial_smul
    := polynomial_smul (c := c) ‹PolynomialFunction p›
  By polynomialEvaluation_spec, (fun z : F ↦ c ⋅ p z)(T) = ∑ i, b i • T ^ i.val,
      and call this hscaled
    := (polynomialEvaluation_spec (fun z : F ↦ c ⋅ p z) T) this m b
      ‹∀ z : F, c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val›
  By polynomialEvaluation_spec, p(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec p T) ‹PolynomialFunction p› m a
      ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  Define scaling = fun S : LinearMap V V ↦ c • S
  By 1.31, c • (0 : LinearMap V V) = 0
    := smul_zero c
  We have c • p(T) = ∑ i, c • (a i • T ^ i.val) using sum_map
    := by
      rw [‹p(T) = ∑ i, a i • T ^ i.val›]
      exact sum_map Finset.univ (f := scaling) _ this
        (fun S R ↦ VectorSpace.distributivity_over_vectors c S R)
  We claim that ∀ i : Fin (m + 1), c • (a i • T ^ i.val) = b i • T ^ i.val
    Let i ∈ Fin (m + 1)
    Then c • (a i • T ^ i.val) = b i • T ^ i.val
      := (VectorSpace.scalar_associativity c (a i) (T ^ i.val)).symm
  By sum_equal, c • p(T) = ∑ i, b i • T ^ i.val
    := by rw [‹c • p(T) = ∑ i, c • (a i • T ^ i.val)›,
      sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
  Then (fun z : F ↦ c ⋅ p z)(T) = c • p(T), as desired using hscaled
    := hscaled.trans this.symm

Theorem polyApply_add
  Let V be a vector space over F.
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (fun z : F ↦ p z + q z)(T) = p(T) + q(T).
Proof
  Choose n ∈ ℕ such that ∃ a b : Fin (n + 1) → F,
      (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧
      (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val) using polynomial_common_representation
    := polynomial_common_representation ‹PolynomialFunction p› ‹PolynomialFunction q›
  Choose a ∈ Fin (n + 1) → F such that ∃ b : Fin (n + 1) → F,
      (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧
      (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val)
    := this
  Choose b ∈ Fin (n + 1) → F such that
      (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧
      (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val)
    := this
  We have ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this.1
  We have ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := ‹(∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧ (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val)›.2
  By polynomial_added_representation, ∀ z : F, p z + q z = ∑ i, (a i + b i) ⋅ z ^ i.val
    := polynomial_added_representation
      ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› this
  Define c = fun i : Fin (n + 1) ↦ a i + b i
  We have (fun z : F ↦ p z + q z) is a polynomial using polynomial_add
    := polynomial_add ‹PolynomialFunction p› ‹PolynomialFunction q›
  By polynomialEvaluation_spec, (fun z : F ↦ p z + q z)(T) = ∑ i, c i • T ^ i.val,
      and call this hsum
    := (polynomialEvaluation_spec (fun z : F ↦ p z + q z) T) this n c
      ‹∀ z : F, p z + q z = ∑ i, (a i + b i) ⋅ z ^ i.val›
  We claim that ∀ i : Fin (n + 1), c i • T ^ i.val =
      a i • T ^ i.val + b i • T ^ i.val
    Let i ∈ Fin (n + 1)
    Then c i • T ^ i.val = a i • T ^ i.val + b i • T ^ i.val
      := VectorSpace.distributivity_over_scalars (a i) (b i) (T ^ i.val)
  By sum_equal, (∑ i, c i • T ^ i.val) =
      ∑ i, (a i • T ^ i.val + b i • T ^ i.val)
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Hence (fun z : F ↦ p z + q z)(T) =
      (∑ i, a i • T ^ i.val) + ∑ i, b i • T ^ i.val,
      and call this hexpanded using hsum and sum_add_distrib
    := by rw [hsum, this]; exact sum_add_distrib _ _ _
  By polynomialEvaluation_spec, p(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec p T) ‹PolynomialFunction p› n a ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  By polynomialEvaluation_spec, q(T) = ∑ i, b i • T ^ i.val
    := (polynomialEvaluation_spec q T) ‹PolynomialFunction q› n b ‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val›
  Then (fun z : F ↦ p z + q z)(T) = p(T) + q(T), as desired using hexpanded
    := by
      rw [hexpanded,
        ← ‹p(T) = ∑ i, a i • T ^ i.val›, ← this]

@[junk_condition]
Theorem polynomial_sub
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (fun z : F ↦ p z - q z) is a polynomial.
Proof
  Then (fun z : F ↦ p z - q z) is a polynomial
    := Arta.Almanac.PolynomialFunctions.polynomial_sub ‹PolynomialFunction p› ‹PolynomialFunction q›

Theorem polyApply_sub
  Let V be a vector space over F.
  Let p, q : F → F.
  Let T be a linear map from V to V.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (fun z : F ↦ p z - q z)(T) = p(T) - q(T).
Proof
  Define negative = fun z : F ↦ (-1) ⋅ q z
  We have negative is a polynomial using polynomial_smul
    := polynomial_smul (p := q) (c := -1) ‹PolynomialFunction q›
  We claim that ∀ z : F, p z - q z = p z + negative z
    Let z ∈ F
    Then p z - q z = p z + negative z
      := by simp only [negative]; ring
  We have (fun z : F ↦ p z - q z) = (fun z : F ↦ p z + negative z), and call this hdifference
    := funext this
  By polyApply_add, (fun z : F ↦ p z + negative z)(T) = p(T) + negative(T),
      and call this hadd
    := polyApply_add (p := p) (q := negative) (T := T) ‹PolynomialFunction p› ‹PolynomialFunction negative›
  By polyApply_smul, negative(T) = (-1 : F) • q(T)
    := polyApply_smul (p := q) (c := -1) (T := T) ‹PolynomialFunction q›
  We have (fun z : F ↦ p z - q z) is a polynomial using polynomial_sub
    := polynomial_sub ‹PolynomialFunction p› ‹PolynomialFunction q›
  We have (fun z : F ↦ p z + negative z) is a polynomial using polynomial_function_add
    := polynomial_function_add ‹PolynomialFunction p› ‹PolynomialFunction negative›
  We have (fun z : F ↦ p z - q z)(T) = (fun z : F ↦ p z + negative z)(T),
      and call this hevaluation using polynomialEvaluation_congr and hdifference
    := polynomialEvaluation_congr T ‹PolynomialFunction (fun z : F ↦ p z - q z)› this hdifference
  Thus (fun z : F ↦ p z - q z)(T) = p(T) - q(T), as desired
      using hevaluation, hadd and neg_one_smul
    := by
      rw [hevaluation, hadd, ‹negative(T) = (-1 : F) • q(T)›, neg_one_smul]
      exact rfl

Theorem annihilating_combination
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let v ∈ V and n ∈ ℕ and a ∈ Fin (n + 1) → F.
  Suppose (∑ i, a i • (T ^ i.val) v) = 0.
  Suppose ∃ i, a i ≠ 0.
  Then ∃ k : ℕ, ∃ p : F → F, k ≤ n ∧ p has degree k ∧ p(T) v = 0.
Proof
  Define p = fun z : F ↦ ∑ i, a i ⋅ z ^ i.val
  We have ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := fun _ ↦ rfl
  Choose k ∈ ℕ such that p has degree k using polynomial_representation_has_degree
    := polynomial_representation_has_degree this ‹∃ i, a i ≠ 0›
  By degree_le_polynomial_representation, k ≤ n
    := degree_le_polynomial_representation ‹HasDegree p k›
      ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  By polyApply_apply, p(T) v = ∑ i, a i • (T ^ i.val) v
    := polyApply_apply (p := p) T (a := a) ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› v
  Hence p(T) v = 0
    := this.trans ‹(∑ i, a i • (T ^ i.val) v) = 0›
  Take k, p
  Then k ≤ n ∧ p has degree k ∧ p(T) v = 0, as desired
    := ⟨‹k ≤ n›, ‹HasDegree p k›, this⟩

Theorem bounded_cyclic_polynomial
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then ∃ m : ℕ, ∃ p : F → F, m ≤ dim V ∧
    p has degree m ∧ p(T) v = 0.
Proof
  Choose a ∈ Fin (dim V + 1) → F such that
      (∑ i, a i • (T ^ i.val) v) = 0 ∧ ∃ i, a i ≠ 0 using cyclic_annihilator_coefficients
    := cyclic_annihilator_coefficients ‹IsFiniteDimensional V› T v rfl
  By annihilating_combination, ∃ m : ℕ, ∃ p : F → F, m ≤ dim V ∧
      p has degree m ∧ p(T) v = 0, as desired
    := annihilating_combination this.1 this.2

Theorem least_cyclic_polynomial
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Suppose v ≠ 0.
  Then ∃ m : ℕ, ∃ p : F → F, 0 < m ∧ m ≤ dim V ∧
    p has degree m ∧ p(T) v = 0 ∧
    (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent.
Proof
  Define kills = fun m : ℕ ↦ ∃ p : F → F, p has degree m ∧ p(T) v = 0
  By cyclic_polynomial_exists, ∃ m : ℕ, kills m
    := cyclic_polynomial_exists ‹IsFiniteDimensional V› T v
  Choose m ∈ ℕ such that kills m ∧ ∀ k < m, ¬ kills k using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness (P := kills) this
  Choose p ∈ F → F such that p has degree m ∧ p(T) v = 0
    := ‹kills m ∧ ∀ k < m, ¬ kills k›.1
  Choose k ∈ ℕ such that ∃ q : F → F, k ≤ dim V ∧
      q has degree k ∧ q(T) v = 0 using bounded_cyclic_polynomial
    := bounded_cyclic_polynomial ‹IsFiniteDimensional V› T v
  Choose q ∈ F → F such that k ≤ dim V ∧ q has degree k ∧ q(T) v = 0
    := this
  We have kills k
    := ⟨q, this.2⟩
  We claim that m ≤ k
    Suppose not
    We have k < m
      := by omega
    Because k < m, ¬ kills k, a contradiction
      := ‹kills m ∧ ∀ k < m, ¬ kills k›.2 k ‹k < m›
  We have m ≤ dim V
    := by omega
  We claim that 0 < m
    Suppose not
    We have m = 0
      := by omega
    Substituting 0 for m
    Choose a ∈ Fin 1 → F such that a 0 ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := ‹HasDegree p 0 ∧ p(T) v = 0›.1
    By polyApply_apply, p(T) v = ∑ i, a i • (T ^ i.val) v
      := polyApply_apply (p := p) T (a := a) this.2 v
    We have (∑ i, a i • (T ^ i.val) v) = a 0 • (T ^ 0) v using sum_one
      := sum_one _
    By opPower_zero and I, a 0 • v = 0
      := by
        rw [← map_id_spec v, ← opPower_zero T, ← this,
          ← ‹p(T) v = ∑ i, a i • (T ^ i.val) v›]
        exact ‹HasDegree p 0 ∧ p(T) v = 0›.2
    By scalar_times_nonzero, a 0 = 0, a contradiction
      := scalar_times_nonzero ‹v ≠ 0› this
  We claim that (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent
    We have m = (m - 1) + 1
      := by omega
    Choose n ∈ ℕ such that m = n + 1
      := ⟨m - 1, this⟩
    Substituting n + 1 for m
    Suppose not
    Choose a ∈ Fin (n + 1) → F such that
        ¬ ((∑ i, a i • (T ^ i.val) v) = 0 → ∀ i, a i = 0)
      := Classical.not_forall.mp ‹¬ LinIndep (the list v, T v, …, (T ^ n) v)›
    We have (∑ i, a i • (T ^ i.val) v) = 0 ∧ ¬ ∀ i, a i = 0
      := Classical.not_imp.mp this
    We have ∃ i, a i ≠ 0
      := Classical.not_forall.mp this.2
    Choose j ∈ ℕ such that ∃ r : F → F, j ≤ n ∧ r has degree j ∧ r(T) v = 0 using annihilating_combination
      := annihilating_combination (T := T) (v := v) (a := a)
        ‹(∑ i, a i • (T ^ i.val) v) = 0 ∧ ¬ ∀ i, a i = 0›.1 this
    Choose r ∈ F → F such that j ≤ n ∧ r has degree j ∧ r(T) v = 0
      := this
    We have kills j
      := ⟨r, this.2⟩
    We have j < n + 1
      := by omega
    Because j < n + 1, ¬ kills j, a contradiction
      := ‹kills (n + 1) ∧ ∀ k < n + 1, ¬ kills k›.2 j ‹j < n + 1›
  Take m, p
  Then 0 < m ∧ m ≤ dim V ∧ p has degree m ∧ p(T) v = 0 ∧
      (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent, as desired
    := ⟨‹0 < m›, ‹m ≤ dim V›,
      ‹HasDegree p m ∧ p(T) v = 0›.1, ‹HasDegree p m ∧ p(T) v = 0›.2, this⟩

Theorem polynomial_commutes_power_apply
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let p ∈ F → F.
  Suppose p is a polynomial.
  Let n ∈ ℕ and v ∈ V.
  Then p(T) ((T ^ n) v) = (T ^ n) (p(T) v).
Proof
  We use induction on n
  Case 0
    Then p(T) ((T ^ 0) v) = (T ^ 0) (p(T) v), as desired using opPower_zero and I
      := by rw [opPower_zero, map_id_spec, map_id_spec]
  Case n + 1
    We have (T ^ (n + 1)) v = T ((T ^ n) v) using opPower_successor and operator_composition_apply
      := by rw [opPower_successor, operator_composition_apply]
    By polyApply_commutes_apply, p(T) (T ((T ^ n) v)) = T (p(T) ((T ^ n) v))
      := (polyApply_commutes_apply T ‹PolynomialFunction p› ((T ^ n) v)).symm
    By the induction hypothesis, T (p(T) ((T ^ n) v)) = T ((T ^ n) (p(T) v))
      := congrArg T ‹p(T) ((T ^ n) v) = (T ^ n) (p(T) v)›
    We have (T ^ (n + 1)) (p(T) v) = T ((T ^ n) (p(T) v)) using opPower_successor and operator_composition_apply
      := by rw [opPower_successor, operator_composition_apply]
    Thus p(T) ((T ^ (n + 1)) v) = (T ^ (n + 1)) (p(T) v), as desired
      := by rw [‹(T ^ (n + 1)) v = T ((T ^ n) v)›,
        ‹p(T) (T ((T ^ n) v)) = T (p(T) ((T ^ n) v))›,
        ‹T (p(T) ((T ^ n) v)) = T ((T ^ n) (p(T) v))›, this]

Theorem independent_null_length
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let m ∈ ℕ and v ∈ Fin m → V.
  Suppose v is linearly independent.
  Suppose ∀ i, T (v i) = 0.
  Then m ≤ dim (null T).
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› this
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w is a basis of (null T) using finite_basis
    := finite_basis (U := null T) this
  Choose w ∈ Fin n → V such that w is a basis of (null T)
    := this
  We claim that ∀ i, v i ∈ span w
    Let i ∈ Fin m
    Then v i ∈ span w
      := by rw [‹IsBasis w (null T)›.2]; exact ‹∀ i, T (v i) = 0› i
  By independent_length_le_span, m ≤ n
    := independent_length_le_span (u := v) (w := w) ‹LinIndep v› this
  By dim_eq_length, dim (null T) = n
    := dim_eq_length (U := null T) (v := w) ‹IsBasis w (null T)›
  Thus m ≤ dim (null T), as desired
    := by rw [this]; exact ‹m ≤ n›

Theorem zero_dimensional_vectors
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Suppose dim V = 0.
  Then ∀ v : V, v = 0.
Proof
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose w ∈ Fin n → V such that w is a basis of V
    := this
  By dim_eq_length, dim V = n
    := dim_eq_length (U := Set.univ) (v := w) ‹IsBasis w V›
  We have n = 0
    := by omega
  Substituting 0 for n
  Let v ∈ V
  We have v ∈ span w
    := by rw [‹IsBasis w V›.2]; exact True.intro
  Choose a ∈ Fin 0 → F such that v = ∑ i, a i • w i
    := this
  Then v = 0, as desired using sum_fin_zero
    := by rw [this]; exact sum_fin_zero _

Theorem cyclic_monic_polynomial
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Suppose v ≠ 0.
  Then ∃ m : ℕ, ∃ q : F → F, 0 < m ∧ m ≤ dim V ∧
    q is monic ∧ q has degree m ∧ q(T) v = 0 ∧
    (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent.
Proof
  Choose m ∈ ℕ such that ∃ p : F → F, 0 < m ∧ m ≤ dim V ∧
      p has degree m ∧ p(T) v = 0 ∧
      (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent using least_cyclic_polynomial
    := least_cyclic_polynomial ‹IsFiniteDimensional V› T ‹v ≠ 0›
  Choose p ∈ F → F such that 0 < m ∧ m ≤ dim V ∧
      p has degree m ∧ p(T) v = 0 ∧
      (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent
    := this
  We have 0 < m ∧ m ≤ dim V ∧
      p has degree m ∧ p(T) v = 0 ∧
      (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent, and call this cyclic
    := this
  Choose c ∈ F such that c ≠ 0 ∧ ∃ q : F → F,
      q is monic ∧ q has degree m ∧ ∀ z : F, q z = c ⋅ p z using monic_scale_of_hasDegree and cyclic
    := monic_scale_of_hasDegree cyclic.2.2.1
  Choose q ∈ F → F such that q is monic ∧ q has degree m ∧ ∀ z : F, q z = c ⋅ p z
    := ‹c ≠ 0 ∧ ∃ q : F → F, monic q ∧ HasDegree q m ∧ ∀ z : F, q z = c ⋅ p z›.2
  Choose a ∈ Fin (m + 1) → F such that a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val using cyclic
    := cyclic.2.2.1
  We have p is a polynomial
    := ⟨m, a, this.2⟩
  We have q = fun z : F ↦ c ⋅ p z
    := funext ‹monic q ∧ HasDegree q m ∧ ∀ z : F, q z = c ⋅ p z›.2.2
  We have q is a polynomial using monic_polynomial
    := monic_polynomial ‹monic q ∧ HasDegree q m ∧ ∀ z : F, q z = c ⋅ p z›.1
  We have (fun z : F ↦ c ⋅ p z) is a polynomial using polynomial_smul
    := polynomial_smul (c := c) ‹PolynomialFunction p›
  We have q(T) = (fun z : F ↦ c ⋅ p z)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction q› this
      ‹q = fun z : F ↦ c ⋅ p z›
  By polyApply_smul, q(T) = c • p(T)
    := by rw [this]; exact polyApply_smul (T := T) (c := c) ‹PolynomialFunction p›
  We have (c • p(T)) v = c • p(T) v using map_smul
    := map_smul_spec c (p(T)) v
  Hence q(T) v = 0 using cyclic and 1.31
    := by rw [‹q(T) = c • p(T)›, this, cyclic.2.2.2.1, smul_zero]
  Take m, q
  Then 0 < m ∧ m ≤ dim V ∧ q is monic ∧ q has degree m ∧
      q(T) v = 0 ∧ (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent, as desired using cyclic
    := ⟨cyclic.1, cyclic.2.1, ‹monic q ∧ HasDegree q m ∧ ∀ z : F, q z = c ⋅ p z›.1,
      ‹monic q ∧ HasDegree q m ∧ ∀ z : F, q z = c ⋅ p z›.2.1, this, cyclic.2.2.2.2⟩

Theorem bounded_monic_annihilator
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then ∃ p : F → F, p is monic ∧ p(T) = 0 ∧
    degree p ≤ dim V.
Proof
  We use strong induction on d = dim V
  We consider the cases of dim V = 0
  Case dim V = 0
    Define p = fun _ : F ↦ (1 : F)
    By monic_one, p is monic ∧ p has degree 0
      := monic_one
    By 2.11, degree p = 0
      := by rw [(degree_spec p).2.1 0] at this; exact this.2
    By zero_dimensional_vectors, ∀ v : V, v = 0
      := zero_dimensional_vectors ‹IsFiniteDimensional V›
        ‹dim V = 0›
    We claim that ∀ v : V, I v = (0 : LinearMap V V) v
      Let v ∈ V
      We have I v = v using I
        := map_id_spec v
      We have (0 : LinearMap V V) v = 0 using map_zero
        := map_zero_spec v
      Thus I v = (0 : LinearMap V V) v
        := by rw [‹I (F := F) v = v›, this]; exact ‹∀ v : V, v = 0› v
    We have I (V := V) = 0
      := linear_map_ext this
    By polyApply_constant, p(T) = 1 • I
      := polyApply_constant T 1
    Hence p(T) = 0
      := by rw [this, VectorSpace.multiplicative_identity, ‹I (F := F) (V := V) = 0›]
    We have degree p ≤ dim V using withBot_coe_le_iff
      := by rw [‹degree p = 0›, ‹dim V = 0›]; exact (withBot_coe_le_iff 0 0).mpr (by omega)
    Take p
    Then p is monic ∧ p(T) = 0 ∧ degree p ≤ dim V, as desired
      := ⟨‹monic p ∧ HasDegree p 0›.1, ‹p(T) = 0›, this⟩
  Case dim V ≠ 0
    We claim that ∃ v : V, v ≠ 0
      Suppose not
      We have ∀ v : V, v = 0
        := by inspection
      Define w = fun _ : Fin 0 ↦ (0 : V)
      We claim that w is linearly independent
        Let a ∈ Fin 0 → F
        Suppose (∑ i, a i • w i) = 0
        Let i ∈ Fin 0
        Then a i = 0
          := Fin.elim0 i
      We claim that ∀ v : V, v ∈ span w
        Let v ∈ V
        Define a = fun _ : Fin 0 ↦ (0 : F)
        We have (∑ i, a i • w i) = 0 using sum_fin_zero
          := sum_fin_zero _
        We have v = ∑ i, a i • w i
          := by rw [this]; exact ‹∀ v : V, v = 0› v
        Then v ∈ span w
          := ⟨a, this⟩
      By Arta.Almanac.Sets.eq_univ_of_forall, span w = V
        := Arta.Almanac.Sets.eq_univ_of_forall this
      We have w is a basis of V
        := ⟨‹LinIndep w›, this⟩
      By dim_eq_length, dim V = 0, a contradiction
        := dim_eq_length (U := Set.univ) (v := w) this
    Choose v ∈ V such that v ≠ 0
      := this
    Choose m ∈ ℕ such that ∃ q : F → F, 0 < m ∧ m ≤ dim V ∧
        q is monic ∧ q has degree m ∧ q(T) v = 0 ∧
        (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent using cyclic_monic_polynomial
      := cyclic_monic_polynomial ‹IsFiniteDimensional V› T ‹v ≠ 0›
    Choose q ∈ F → F such that 0 < m ∧ m ≤ dim V ∧
        q is monic ∧ q has degree m ∧ q(T) v = 0 ∧
        (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent
      := this
    We have 0 < m ∧ m ≤ dim V ∧
        q is monic ∧ q has degree m ∧ q(T) v = 0 ∧
        (the list v, T v, …, (T ^ (m - 1)) v) is linearly independent, and call this cyclic
      := this
    Define U = range (q(T))
    By monic_polynomial and cyclic, q is a polynomial
      := monic_polynomial cyclic.2.2.1
    We claim that ∀ i : Fin m, q(T) ((T ^ i.val) v) = 0
      Let i ∈ Fin m
      By polynomial_commutes_power_apply, q(T) ((T ^ i.val) v) = (T ^ i.val) (q(T) v)
        := polynomial_commutes_power_apply T ‹PolynomialFunction q› i.val v
      By 3.10 and cyclic, q(T) ((T ^ i.val) v) = 0
        := by rw [this, cyclic.2.2.2.2.1]; exact linear_map_zero (T ^ i.val)
    By independent_null_length and cyclic, m ≤ dim (null (q(T)))
      := independent_null_length ‹IsFiniteDimensional V› cyclic.2.2.2.2.2 this
    By 3.21, U is finite-dimensional ∧
        dim V = dim (null (q(T))) + dim U
      := fundamental_theorem ‹IsFiniteDimensional V› (q(T))
    We have dim U + m ≤ dim V
      := by omega
    We have dim U < dim V
      := by omega
    By 5.18, U is invariant under T
      := (null_range_invariant T ‹PolynomialFunction q›).2
    By 3.18, U is a subspace of V
      := range_subspace (q(T))
    By restricted_space_finite_dimension,
        (Set.univ : Set U) is finite-dimensional ∧
        dim (Set.univ : Set U) = dim U, and call this carrier_dimension
      := restricted_space_finite_dimension (U := U) this
        ‹IsFiniteDimensional U ∧
          dim V = dim (null (q(T))) + dim U›.1
    We have dim U < d
      := by rw [← ‹dim V = d›]; exact ‹dim U < dim V›
    By the induction hypothesis, ∃ s : F → F, s is monic ∧
        (s)(T|_U) = 0 ∧ degree s ≤ dim U using carrier_dimension
      := by
        rw [← carrier_dimension.2]
        exact ‹∀ k < d, ∀ {W} [VectorSpace W F],
          IsFiniteDimensional W → ∀ S : LinearMap W W,
          dim W = k →
          ∃ p : F → F, monic p ∧ p(S) = 0 ∧ degree p ≤ dim W›
          (dim U) ‹dim U < d› carrier_dimension.1 (T|_U) carrier_dimension.2
    Choose s ∈ F → F such that s is monic ∧
        (s)(T|_U) = 0 ∧ degree s ≤ dim U
      := this
    We have s is monic ∧ (s)(T|_U) = 0 ∧
        degree s ≤ dim U, and call this restriction
      := this
    By monic_polynomial and restriction, s is a polynomial
      := monic_polynomial restriction.1
    Choose k ∈ ℕ such that s has degree k using monic_has_degree and restriction
      := monic_has_degree restriction.1
    By 2.11, degree s = k
      := by rw [← (degree_spec s).2.1 k]; exact ‹HasDegree s k›
    We have (k : ℕ ∪ {-∞}) ≤ (dim U : ℕ ∪ {-∞}) using restriction
      := by
        rw [← this]
        exact restriction.2.2
    By withBot_coe_le_iff, k ≤ dim U
      := (withBot_coe_le_iff k (dim U)).mp this
    We claim that ∀ w : V, (s ⋅ q)(T) w = 0
      Let w ∈ V
      We have q(T) w ∈ U
        := ⟨w, rfl⟩
      Choose u : U such that u = q(T) w
        := ⟨⟨q(T) w, this⟩, rfl⟩
      By polyApply_restrict_apply,
          (s)(T|_U) u = (s)(T) u
        := polyApply_restrict_apply (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T›
          ‹PolynomialFunction s› u
      By restriction, (s)(T|_U) u = 0
        := by rw [restriction.2.1]; exact map_zero_spec u
      We have ((s)(T|_U) u : V) = 0
        := congrArg (fun x : U ↦ (x : V)) this
      We have (s)(T) (q(T) w) = 0
        := by rw [← ‹(u : V) = q(T) w›,
          ← ‹(s)(T|_U) u = (s)(T) u›]; exact this
      By 5.17, (s ⋅ q)(T) = ((s)(T)) ⋅ (q(T))
        := (polyApply_mul T ‹PolynomialFunction s› ‹PolynomialFunction q›).1
      Thus (s ⋅ q)(T) w = 0 using operator_composition_apply
        := by rw [this, operator_composition_apply]; exact ‹(s)(T) (q(T) w) = 0›
    We claim that ∀ w : V, (s ⋅ q)(T) w = (0 : LinearMap V V) w
      Let w ∈ V
      Then (s ⋅ q)(T) w = (0 : LinearMap V V) w using map_zero
        := by
          rw [‹∀ w : V, (s ⋅ q)(T) w = 0› w]
          exact (map_zero_spec w).symm
    We have (s ⋅ q)(T) = 0
      := linear_map_ext this
    By monic_product, restriction and cyclic,
        (s ⋅ q) is monic ∧ degree (s ⋅ q) = degree s + degree q
      := monic_product restriction.1 cyclic.2.2.1
    By 2.11 and cyclic, degree q = m
      := by rw [← (degree_spec q).2.1 m]; exact cyclic.2.2.2.1
    We have degree (s ⋅ q) = (k + m : ℕ) using withBot_coe_add
      := by rw [‹monic (s ⋅ q) ∧ degree (s ⋅ q) = degree s + degree q›.2,
        ‹degree s = k›, this, withBot_coe_add]
    We have k + m ≤ dim V
      := by omega
    By withBot_coe_le_iff, degree (s ⋅ q) ≤ dim V
      := by rw [‹degree (s ⋅ q) = k + m›]
            exact (withBot_coe_le_iff (k + m) (dim V)).mpr this
    Take (s ⋅ q)
    Then (s ⋅ q) is monic ∧ (s ⋅ q)(T) = 0 ∧
        degree (s ⋅ q) ≤ dim V, as desired
      := ⟨‹monic (s ⋅ q) ∧ degree (s ⋅ q) = degree s + degree q›.1,
        ‹(s ⋅ q)(T) = 0›, this⟩

Theorem monic_annihilator_minimum
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then ∃ p : F → F, p is monic ∧ p(T) = 0 ∧
    ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q.
Proof
  Choose b ∈ F → F such that b is monic ∧ b(T) = 0 ∧
      degree b ≤ dim V using bounded_monic_annihilator
    := bounded_monic_annihilator ‹IsFiniteDimensional V› T
  Choose j ∈ ℕ such that b has degree j using monic_has_degree
    := monic_has_degree ‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.1
  Define annihilator_degree = fun n : ℕ ↦ ∃ p : F → F, p is monic ∧ p(T) = 0 ∧ p has degree n
  We have ∃ n : ℕ, annihilator_degree n
    := ⟨j, b, ‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.1,
      ‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.2.1, this⟩
  Choose n ∈ ℕ such that annihilator_degree n ∧ ∀ k < n, ¬ annihilator_degree k using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness (P := annihilator_degree) this
  Choose p ∈ F → F such that p is monic ∧ p(T) = 0 ∧ p has degree n
    := ‹annihilator_degree n ∧ ∀ k < n, ¬ annihilator_degree k›.1
  By 2.11, degree p = n
    := by rw [← (degree_spec p).2.1 n]; exact this.2.2
  We claim that ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q
    Let q ∈ F → F
    Suppose q is monic ∧ q(T) = 0
    Choose k ∈ ℕ such that q has degree k using monic_has_degree
      := monic_has_degree this.1
    We have annihilator_degree k
      := ⟨q, ‹monic q ∧ q(T) = 0›.1, ‹monic q ∧ q(T) = 0›.2, this⟩
    We claim that n ≤ k
      Suppose not
      We have k < n
        := by omega
      Because k < n, ¬ annihilator_degree k, a contradiction
        := ‹annihilator_degree n ∧ ∀ k < n, ¬ annihilator_degree k›.2 k ‹k < n›
    By 2.11, degree q = k
      := by rw [← (degree_spec q).2.1 k]; exact ‹HasDegree q k›
    By withBot_coe_le_iff, degree p ≤ degree q
      := by rw [‹degree p = n›, this]; exact (withBot_coe_le_iff n k).mpr ‹n ≤ k›
  Take p
  Then p is monic ∧ p(T) = 0 ∧
      (∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q), as desired
    := ⟨‹monic p ∧ p(T) = 0 ∧ HasDegree p n›.1,
      ‹monic p ∧ p(T) = 0 ∧ HasDegree p n›.2.1, this⟩

Theorem monic_annihilator_unique_of_minimal
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let p, r ∈ F → F.
  Suppose p is monic ∧ p(T) = 0 ∧
    ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q.
  Suppose r is monic ∧ r(T) = 0 ∧
    ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q.
  Then r = p.
Proof
  Because r is monic ∧ r(T) = 0, degree p ≤ degree r
    := ‹p is monic ∧ p(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q›.2.2 r
      ‹r is monic ∧ r(T) = 0›
  Because p is monic ∧ p(T) = 0, degree r ≤ degree p
    := ‹r is monic ∧ r(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q›.2.2 p
      ‹p is monic ∧ p(T) = 0›
  By withBot_le_antisymm, degree r = degree p
    := withBot_le_antisymm this ‹degree p ≤ degree r›
  Suppose not
  Define d = fun z : F ↦ r z - p z
  We claim that d ≠ 0
    Suppose d = 0
    We claim that ∀ z : F, r z = p z
      Let z ∈ F
      Suppose not
      By scalar_difference_nonzero, r z - p z ≠ 0
        := scalar_difference_nonzero ‹r z ≠ p z›
      We have d z = 0
        := congrFun ‹d = 0› z
      This is a contradiction
    Then r = p, a contradiction
      := funext this
  By monic_polynomial, p is a polynomial
    := monic_polynomial ‹p is monic ∧ p(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q›.1
  By monic_polynomial, r is a polynomial
    := monic_polynomial ‹r is monic ∧ r(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q›.1
  By polynomial_sub, d is a polynomial
    := polynomial_sub ‹PolynomialFunction r› ‹PolynomialFunction p›
  By polyApply_sub, d(T) = r(T) - p(T)
    := polyApply_sub T ‹PolynomialFunction r› ‹PolynomialFunction p›
  Because r(T) = 0 ∧ p(T) = 0, r(T) - p(T) = 0
    := by rw [sub_eq_zero (r(T)) (p(T)), ‹r(T) = 0 ∧ p(T) = 0›.1, ‹r(T) = 0 ∧ p(T) = 0›.2]
  Hence d(T) = 0
    := ‹d(T) = r(T) - p(T)›.trans this
  By monic_difference_degree, degree d < degree r
    := monic_difference_degree ‹r is monic ∧ r(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q›.1 ‹p is monic ∧ p(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q›.1 ‹degree r = degree p›
  Choose c ∈ F such that c ≠ 0 ∧ ∃ q : F → F,
      q is monic ∧ (∀ z : F, q z = c ⋅ d z) ∧ degree q = degree d using polynomial_normalize
    := polynomial_normalize ‹PolynomialFunction d› ‹d ≠ 0›
  Choose q ∈ F → F such that q is monic ∧ (∀ z : F, q z = c ⋅ d z) ∧ degree q = degree d
    := ‹c ≠ 0 ∧ ∃ q : F → F, monic q ∧ (∀ z : F, q z = c ⋅ d z) ∧ degree q = degree d›.2
  We have q = fun z : F ↦ c ⋅ d z
    := funext this.2.1
  We have q is a polynomial using monic_polynomial
    := monic_polynomial ‹monic q ∧ (∀ z : F, q z = c ⋅ d z) ∧ degree q = degree d›.1
  We have (fun z : F ↦ c ⋅ d z) is a polynomial using polynomial_smul
    := polynomial_smul (c := c) ‹PolynomialFunction d›
  We have q(T) = (fun z : F ↦ c ⋅ d z)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction q› this
      ‹q = fun z : F ↦ c ⋅ d z›
  By polyApply_smul, q(T) = c • d(T)
    := by rw [this]; exact polyApply_smul (T := T) (c := c) ‹PolynomialFunction d›
  By 1.31, q(T) = 0
    := by rw [this, ‹d(T) = 0›]; exact smul_zero c
  Because q is monic ∧ q(T) = 0, degree r ≤ degree q
    := ‹r is monic ∧ r(T) = 0 ∧ ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q›.2.2 q
      ‹q is monic ∧ q(T) = 0›
  Hence degree r ≤ degree d
    := by rw [← ‹monic q ∧ (∀ z : F, q z = c ⋅ d z) ∧ degree q = degree d›.2.2]; exact this
  By withBot_le_not_gt, ¬ degree d < degree r
    := withBot_le_not_gt this
  This is a contradiction

section MinimalPolynomials

Throughout, let V be a vector space over F.

Theorem 5.22 minimal_polynomial_exists (existence, uniqueness, and degree of minimal polynomial)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (∃! p : F → F, p is monic ∧ (p(T)) = 0 ∧
    ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) ∧
    ∀ p : F → F, (p is monic ∧ (p(T)) = 0 ∧
      ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) →
      degree p ≤ dim V.
Proof
  Choose p ∈ F → F such that p is monic ∧ p(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q using monic_annihilator_minimum
    := monic_annihilator_minimum ‹IsFiniteDimensional V› T
  We claim that ∀ r : F → F, (r is monic ∧ r(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q) → r = p
    Let r ∈ F → F
    Suppose r is monic ∧ r(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q
    By monic_annihilator_unique_of_minimal, r = p
      := monic_annihilator_unique_of_minimal
        ‹monic p ∧ p(T) = 0 ∧ ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q› this
  We have ∃! p : F → F, p is monic ∧ p(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q
    := ⟨p, ‹monic p ∧ p(T) = 0 ∧ ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q›, this⟩
  It suffices to show ∀ r : F → F, (r is monic ∧ r(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q) →
      degree r ≤ dim V
    := fun h ↦ ⟨‹∃! p : F → F, monic p ∧ p(T) = 0 ∧
      ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q›, h⟩
  Let r ∈ F → F
  Suppose r is monic ∧ r(T) = 0 ∧
    ∀ q : F → F, q is monic ∧ q(T) = 0 → degree r ≤ degree q
  Choose b ∈ F → F such that b is monic ∧ b(T) = 0 ∧
      degree b ≤ dim V using bounded_monic_annihilator
    := bounded_monic_annihilator ‹IsFiniteDimensional V› T
  We have degree r ≤ degree b
    := ‹monic r ∧ r(T) = 0 ∧ ∀ q : F → F, monic q ∧ q(T) = 0 → degree r ≤ degree q›.2.2 b
      ⟨‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.1,
        ‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.2.1⟩
  By withBot_le_transitive, degree r ≤ dim V, as desired
    := withBot_le_transitive this
      ‹monic b ∧ b(T) = 0 ∧ degree b ≤ dim V›.2.2

Definition 5.24 minimalPolynomial (minimal polynomial)
  Let T be a linear map from V to V.
  Define minimalPolynomial T to be the unique p : F → F such that
    ((V is finite-dimensional) → p is monic ∧ (p(T)) = 0 ∧
      ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) ∧
    (¬ (V is finite-dimensional) → p = fun _ ↦ 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    By 5.22, ∃! p : F → F, p is monic ∧ (p(T)) = 0 ∧
        ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q
      := (minimal_polynomial_exists ‹IsFiniteDimensional V› T).1
    Choose p ∈ F → F such that
        (p is monic ∧ (p(T)) = 0 ∧
          ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) ∧
        ∀ r : F → F, (r is monic ∧ (r(T)) = 0 ∧
          ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree r ≤ degree q) → r = p
      := this
    Take p
    Then ((V is finite-dimensional) → p is monic ∧ (p(T)) = 0 ∧
        ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) ∧
        (¬ (V is finite-dimensional) → p = fun _ ↦ 0), as desired
      := ⟨fun _ ↦ this.1, fun h ↦ (h ‹IsFiniteDimensional V›).elim⟩
    Let r ∈ F → F
      Suppose ((V is finite-dimensional) → r is monic ∧ (r(T)) = 0 ∧
          ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree r ≤ degree q) ∧
          (¬ (V is finite-dimensional) → r = fun _ ↦ 0)
      Then r is monic ∧ (r(T)) = 0 ∧
          ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree r ≤ degree q
        := this.1 ‹IsFiniteDimensional V›
      Then r = p, as desired
        := ‹_ ∧ ∀ r : F → F, (monic r ∧ r(T) = 0 ∧
          ∀ q : F → F, monic q ∧ q(T) = 0 → degree r ≤ degree q) → r = p›.2 r this
  Case ¬ (V is finite-dimensional)
    Define p = fun _ : F ↦ (0 : F)
    Take p
    Then ((V is finite-dimensional) → p is monic ∧ (p(T)) = 0 ∧
        ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree p ≤ degree q) ∧
        (¬ (V is finite-dimensional) → p = fun _ ↦ 0), as desired
      := by inspection
    Let r ∈ F → F
      Suppose ((V is finite-dimensional) → r is monic ∧ (r(T)) = 0 ∧
          ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree r ≤ degree q) ∧
          (¬ (V is finite-dimensional) → r = fun _ ↦ 0)
      Then r = p, as desired
        := this.2 ‹¬ IsFiniteDimensional V›

@[junk_condition]
Theorem minimalPolynomial_polynomial
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (minimalPolynomial T) is a polynomial.
Proof
  By 5.24, (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By monic_polynomial, (minimalPolynomial T) is a polynomial, as desired
    := monic_polynomial this.1

Theorem eigenvalue_zero_minimalPolynomial
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Suppose μ is an eigenvalue of T.
  Then minimalPolynomial T μ = 0.
Proof
  Choose v ∈ V such that v ≠ 0 ∧ T v = μ • v
    := ‹eigenvalue μ T›
  By 5.24, (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ (q(T)) = 0 → degree (minimalPolynomial T) ≤ degree q
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By monic_polynomial, (minimalPolynomial T) is a polynomial
    := monic_polynomial (p := minimalPolynomial T) this.1
  By polynomial_eigenvector, (minimalPolynomial T)(T) v = minimalPolynomial T μ • v
    := polynomial_eigenvector (T := T) ‹v ≠ 0 ∧ T v = μ • v›.2 this
  We have (minimalPolynomial T)(T) v = 0 using map_zero
    := by
      rw [‹monic (minimalPolynomial T) ∧ (minimalPolynomial T)(T) = 0 ∧
        ∀ q : F → F, monic q ∧ (q(T)) = 0 → degree (minimalPolynomial T) ≤ degree q›.2.1]
      exact map_zero_spec v
  Hence minimalPolynomial T μ • v = 0
    := ‹(minimalPolynomial T)(T) v = minimalPolynomial T μ • v›.symm.trans this
  By scalar_times_nonzero, minimalPolynomial T μ = 0, as desired
    := scalar_times_nonzero (a := minimalPolynomial T μ) ‹v ≠ 0 ∧ T v = μ • v›.1 this

Theorem minimal_annihilator_degree
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let q ∈ F → F.
  Suppose q is a polynomial.
  Suppose q ≠ 0.
  Suppose q(T) = 0.
  Then degree (minimalPolynomial T) ≤ degree q.
Proof
  Choose c ∈ F such that c ≠ 0 ∧ ∃ r : F → F,
      r is monic ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q using polynomial_normalize
    := polynomial_normalize (p := q) ‹PolynomialFunction q› ‹q ≠ 0›
  Choose r ∈ F → F such that
      r is monic ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q
    := ‹c ≠ 0 ∧ ∃ r : F → F, monic r ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q›.2
  We have r = fun z : F ↦ c ⋅ q z
    := funext this.2.1
  We have r is a polynomial using monic_polynomial
    := monic_polynomial ‹monic r ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q›.1
  We have (fun z : F ↦ c ⋅ q z) is a polynomial using polynomial_smul
    := polynomial_smul (c := c) ‹PolynomialFunction q›
  We have r(T) = (fun z : F ↦ c ⋅ q z)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction r› this
      ‹r = fun z : F ↦ c ⋅ q z›
  By polyApply_smul, r(T) = c • q(T)
    := by rw [this]; exact polyApply_smul (p := q) (c := c) (T := T) ‹PolynomialFunction q›
  By 1.31, r(T) = 0
    := by rw [this, ‹q(T) = 0›, smul_zero]
  By 5.24, (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ s : F → F, s is monic ∧ ((s)(T)) = 0 → degree (minimalPolynomial T) ≤ degree s
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By 5.24, degree (minimalPolynomial T) ≤ degree r
    := this.2.2 r ⟨‹monic r ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q›.1, ‹r(T) = 0›⟩
  Thus degree (minimalPolynomial T) ≤ degree q, as desired
    := by rw [← ‹monic r ∧ (∀ z : F, r z = c ⋅ q z) ∧ degree r = degree q›.2.2]; exact this

Theorem 5.27 zeros_minimalPolynomial (eigenvalues are the zeros of the minimal polynomial)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then ∀ μ : F, minimalPolynomial T μ = 0 ↔ μ is an eigenvalue of T.
Proof
  Let μ ∈ F
  First suppose minimalPolynomial T μ = 0
    Define p = minimalPolynomial T
    By 5.24, p is monic ∧ p(T) = 0 ∧
        ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q
      := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
    By monic_polynomial, p is a polynomial
      := monic_polynomial this.1
    Choose m ∈ ℕ such that p has degree m using monic_has_degree
      := monic_has_degree (p := p) ‹monic p ∧ p(T) = 0 ∧
        ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q›.1
    Choose a ∈ Fin (m + 1) → F such that
        a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    We claim that 0 < m
      Suppose not
      We have m = 0
        := by omega
      Substituting 0 for m
      We have (∑ i, a i ⋅ μ ^ i.val) = a 0 ⋅ μ ^ 0 using sum_one
        := sum_one _
      We have p μ = a 0 using scalar_power_zero
        := by rw [‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 μ, this, scalar_power_zero]; ring
      We have a 0 = 0
        := this.symm.trans ‹minimalPolynomial T μ = 0›
      But a 0 ≠ 0, a contradiction
        := ‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
    Choose q ∈ polynomials (F := F) such that
        q has degree (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z using 4.6
      := (zero_iff_factor ‹0 < m› ‹PolynomialFunction p› μ ‹HasDegree p m›).mp
        ‹minimalPolynomial T μ = 0›
    We have q is a polynomial
      := ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.1
    We have q has degree (m - 1)
      := ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.2.1
    By hasDegree_ne_zero, q ≠ 0
      := hasDegree_ne_zero (p := q) (m := m - 1) this
    We have degree q = (m - 1 : ℕ)
      := by rw [← (degree_spec q).2.1 (m - 1)]; exact ‹HasDegree q (m - 1)›
    We have degree p = m
      := by rw [← (degree_spec p).2.1 m]; exact ‹HasDegree p m›
    We claim that q(T) ≠ 0
      Suppose q(T) = 0
      By minimal_annihilator_degree, degree p ≤ degree q
        := minimal_annihilator_degree ‹IsFiniteDimensional V› (T := T)
          (q := q) ‹PolynomialFunction q› ‹q ≠ 0› this
      By withBot_coe_le_iff, m ≤ m - 1
        := (withBot_coe_le_iff m (m - 1)).mp
          (by rw [← ‹degree p = m›, ← ‹degree q = (m - 1 : ℕ)›]; exact this)
      Because 0 < m, ¬ (m ≤ m - 1), a contradiction
        := by omega
    We claim that ∃ v : V, q(T) v ≠ 0
      Suppose not
      We have ∀ v : V, q(T) v = 0
        := by inspection
      We claim that ∀ v : V, q(T) v = (0 : LinearMap V V) v
        Let v ∈ V
        Then q(T) v = (0 : LinearMap V V) v using map_zero
          := by rw [‹∀ v : V, q(T) v = 0› v]; exact (map_zero_spec v).symm
      We have q(T) = 0
        := linear_map_ext this
      This is a contradiction
    Choose v ∈ V such that q(T) v ≠ 0
      := this
    Define r = fun z : F ↦ z - μ
    Define b = ![-μ, 1]
    We claim that ∀ z : F, r z = ∑ i, b i ⋅ z ^ i.val
      Let z ∈ F
      We have (∑ i, b i ⋅ z ^ i.val) = (-μ) ⋅ z ^ 0 + 1 ⋅ z ^ 1 using sum_two
        := sum_two _
      Then r z = ∑ i, b i ⋅ z ^ i.val using scalar_power_zero and scalar_power_successor
        := by rw [this, scalar_power_successor z 0, scalar_power_zero]; simp only [r]; ring
    We have r is a polynomial
      := ⟨1, b, this⟩
    We have p = r ⋅ q
      := funext ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - μ) ⋅ q z›.2.2
    We have (r ⋅ q) is a polynomial using polynomial_product_polynomial
      := polynomial_product_polynomial ‹PolynomialFunction r› ‹PolynomialFunction q›
    We have p(T) = (r ⋅ q)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction p› this ‹p = r ⋅ q›
    By 5.17, p(T) = (r(T)) ⋅ (q(T))
      := by rw [this]; exact (polyApply_mul (p := r) (q := q) (T := T) ‹PolynomialFunction r› ‹PolynomialFunction q›).1
    By polyApply_linear_factor, r(T) = T - μ • I (V := V)
      := polyApply_linear_factor T μ
    We have (T - μ • I (V := V)) (q(T) v) = 0 using operator_composition_apply and map_zero
      := by
        rw [← this, ← operator_composition_apply, ← ‹p(T) = (r(T)) ⋅ (q(T))›,
          ‹monic p ∧ p(T) = 0 ∧ ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q›.2.1]
        exact map_zero_spec v
    By shifted_operator_zero, T (q(T) v) = μ • q(T) v
      := (shifted_operator_zero T μ (q(T) v)).mp this
    Then μ is an eigenvalue of T, as desired
      := ⟨q(T) v, ‹q(T) v ≠ 0›, this⟩
  Conversely, suppose μ is an eigenvalue of T
    By eigenvalue_zero_minimalPolynomial, minimalPolynomial T μ = 0, as desired
      := eigenvalue_zero_minimalPolynomial ‹IsFiniteDimensional V› (T := T) (μ := μ) this

end MinimalPolynomials

Theorem monic_complex_factors
  Let p ∈ ℂ → ℂ.
  Suppose p is monic.
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ, ∀ z : ℂ, p z = ∏ i, (z - μ i).
Proof
  We claim that (¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)) →
      ∃ c : ℂ, ∃ l : List ℂ, ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod
    Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)
    By monic_polynomial, p is a polynomial
      := monic_polynomial ‹monic p›
    By 4.13, choose c ∈ ℂ and l ∈ List ℂ such that
        (∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod) ∧
        ∀ c' : ℂ, ∀ l' : List ℂ,
          (∀ z : ℂ, p z = c' ⋅ (l'.map (fun a ↦ z - a)).prod) → c' = c ∧ l'.Perm l
      := fta2 ‹PolynomialFunction p› ‹¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)›
    Take c, l
    Then ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod, as desired
      := this.1
  By monic_complex_factors_of_factorization, the desired result holds
    := monic_complex_factors_of_factorization ‹monic p› this

Theorem 5.27(b) minimalPolynomial_factors (complex minimal polynomial factors through all eigenvalues)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Let T be a linear map from W to W.
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ,
    (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
      ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a.
Proof
  By 5.24, (minimalPolynomial T) is monic
    := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional W›).1
  Choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)
      using monic_complex_factors
    := monic_complex_factors (p := minimalPolynomial T) this
  Choose μ ∈ Fin m → ℂ such that ∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)
    := this
  We claim that ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    Let a ∈ ℂ
    First suppose a is an eigenvalue of T
      By eigenvalue_zero_minimalPolynomial, minimalPolynomial T a = 0
        := eigenvalue_zero_minimalPolynomial ‹IsFiniteDimensional W› (T := T) (μ := a) this
      We have (∏ k, (a - μ k)) = 0
        := by rw [← ‹∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)› a]; exact this
      By product_zero_iff, ∃ k, a - μ k = 0
        := (product_zero_iff (f := fun k ↦ a - μ k)).mp this
      Choose k ∈ Fin m such that a - μ k = 0
        := this
      We claim that μ k = a
        Suppose not
        Then a ≠ μ k
          := Ne.symm this
        By scalar_difference_nonzero, a - μ k ≠ 0
          := scalar_difference_nonzero (b := μ k) this
        This is a contradiction
      Then ∃ k, μ k = a
        := ⟨k, this⟩
    Conversely, suppose ∃ k, μ k = a
      Choose k ∈ Fin m such that μ k = a
        := this
      We have a - μ k = 0
        := by rw [this]; ring
      By product_zero_iff, (∏ j, (a - μ j)) = 0
        := (product_zero_iff (f := fun j ↦ a - μ j)).mpr ⟨k, this⟩
      We have minimalPolynomial T a = 0
        := by rw [‹∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)› a]; exact this
      By 5.27, a is an eigenvalue of T
        := (zeros_minimalPolynomial ‹IsFiniteDimensional W› (T := T) a).mp this
  Take m, μ
  Then ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a, as desired
    := this

section AnnihilatingPolynomials

Throughout, let V be a vector space over F.

Theorem 5.29 polyApply_eq_zero_iff (annihilating polynomials are multiples of the minimal polynomial)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let q : F → F.
  Suppose q is a polynomial.
  Then (q(T)) = 0 ↔ ∃ s : F → F, s is a polynomial ∧
    ∀ z : F, q z = minimalPolynomial T z ⋅ s z.
Proof
  Define p = minimalPolynomial T
  By 5.24, p is monic ∧ p(T) = 0 ∧
      ∀ r : F → F, r is monic ∧ r(T) = 0 → degree p ≤ degree r
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By monic_polynomial, p is a polynomial
    := monic_polynomial this.1
  By monic_ne_zero, p ≠ 0
    := monic_ne_zero (p := p) ‹monic p ∧ p(T) = 0 ∧
      ∀ r : F → F, monic r ∧ r(T) = 0 → degree p ≤ degree r›.1
  We claim that ∀ v : V, (0 : LinearMap V V) v = 0
    Let v ∈ V
    Then (0 : LinearMap V V) v = 0 using map_zero
      := map_zero_spec v
  First suppose q(T) = 0
    By division_algorithm, (∃ s ∈ polynomials, ∃ r ∈ polynomials,
        q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r)
      := division_algorithm ‹PolynomialFunction q› ‹PolynomialFunction p› ‹p ≠ 0›
    Choose s ∈ polynomials (F := F) such that ∃ r ∈ polynomials,
        q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r
      := this
    Choose r ∈ polynomials (F := F) such that q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r
      := this.2
    We have r is a polynomial
      := this.1
    We have q = p ⋅ s + r ∧ degree r < degree p
      := ⟨‹r ∈ polynomials ∧ q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r›.2.1,
        ‹r ∈ polynomials ∧ q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r›.2.2.1⟩
    We have s is a polynomial
      := ‹s ∈ polynomials ∧ ∃ r ∈ polynomials, q = p ⋅ s + r ∧ degree r < degree p ∧
        ∀ s' ∈ polynomials, ∀ r' ∈ polynomials,
          q = p ⋅ s' + r' → degree r' < degree p → s' = s ∧ r' = r›.1
    By polynomial_product_polynomial, (p ⋅ s) is a polynomial
      := polynomial_product_polynomial (q := s) ‹PolynomialFunction p› ‹PolynomialFunction s›
    We have (p ⋅ s + r) is a polynomial using polynomial_function_add
      := polynomial_function_add ‹PolynomialFunction (p ⋅ s)› ‹PolynomialFunction r›
    We have q(T) = (p ⋅ s + r)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction q› this
        ‹q = p ⋅ s + r ∧ degree r < degree p›.1
    By polyApply_add, q(T) = (p ⋅ s)(T) + r(T)
      := by
        rw [this]
        exact polyApply_add (p := p ⋅ s) (q := r) (T := T)
          ‹PolynomialFunction (p ⋅ s)› ‹PolynomialFunction r›
    By 5.17, (p ⋅ s)(T) = (p(T)) ⋅ ((s)(T))
      := (polyApply_mul (p := p) (q := s) (T := T) ‹PolynomialFunction p› ‹PolynomialFunction s›).1
    We claim that ∀ v : V, r(T) v = 0
      Let v ∈ V
      We have ((p ⋅ s)(T) + r(T)) v =
          (p ⋅ s)(T) v + r(T) v using map_add
        := map_add_spec ((p ⋅ s)(T)) (r(T)) v
      We have q(T) v = (p ⋅ s)(T) v + r(T) v
        := by rw [‹q(T) = (p ⋅ s)(T) + r(T)›, this]
      We have (p ⋅ s)(T) v = p(T) ((s)(T) v) using operator_composition_apply
        := by rw [‹(p ⋅ s)(T) = (p(T)) ⋅ ((s)(T))›]; exact operator_composition_apply _ _ v
      We have (p ⋅ s)(T) v = 0
        := by
          rw [this, ‹monic p ∧ p(T) = 0 ∧
            ∀ r : F → F, monic r ∧ r(T) = 0 → degree p ≤ degree r›.2.1]
          exact ‹∀ v : V, (0 : LinearMap (F := F) V V) v = 0› _
      We have q(T) v = 0
        := by rw [‹q(T) = 0›]; exact ‹∀ v : V, (0 : LinearMap (F := F) V V) v = 0› v
      We have 0 = 0 + r(T) v
        := by
          rw [‹q(T) v = (p ⋅ s)(T) v + r(T) v›,
            ‹(p ⋅ s)(T) v = 0›] at this
          exact this.symm
      Then r(T) v = 0 using VectorSpace.commutativity and VectorSpace.additive_identity
        := by rw [VectorSpace.commutativity, VectorSpace.additive_identity] at this; exact this.symm
    We claim that ∀ v : V, r(T) v = (0 : LinearMap V V) v
      Let v ∈ V
      Then r(T) v = (0 : LinearMap V V) v
        := by
          rw [‹∀ v : V, (0 : LinearMap (F := F) V V) v = 0› v]
          exact ‹∀ v : V, r(T) v = 0› v
    We have r(T) = 0
      := linear_map_ext this
    We claim that r = 0
      Suppose not
      By minimal_annihilator_degree, degree p ≤ degree r
        := minimal_annihilator_degree ‹IsFiniteDimensional V› (T := T)
          (q := r) ‹PolynomialFunction r› ‹r ≠ 0› ‹r(T) = 0›
      Because degree r < degree p, ¬ (degree p ≤ degree r), a contradiction
        := fun h ↦ withBot_le_not_gt h ‹degree r < degree p›
    We claim that ∀ z : F, q z = minimalPolynomial T z ⋅ s z
      Let z ∈ F
      We have q z = p z ⋅ s z + r z
        := congrFun ‹q = p ⋅ s + r ∧ degree r < degree p›.1 z
      We have r z = 0
        := congrFun ‹r = 0› z
      Then q z = minimalPolynomial T z ⋅ s z
        := by rw [‹q z = p z ⋅ s z + r z›, this]; simp only [p]; ring
    Take s
    Then s is a polynomial ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z, as desired
      := ⟨‹PolynomialFunction s›, this⟩
  Conversely, suppose ∃ s : F → F, s is a polynomial ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z
    Choose s ∈ F → F such that s is a polynomial ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z
      := this
    We have q = p ⋅ s
      := funext this.2
    We have s is a polynomial
      := ‹PolynomialFunction s ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z›.1
    We have (p ⋅ s) is a polynomial using polynomial_product_polynomial
      := polynomial_product_polynomial ‹PolynomialFunction p› this
    We have q(T) = (p ⋅ s)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction q› this ‹q = p ⋅ s›
    By 5.17, q(T) = (p(T)) ⋅ ((s)(T))
      := by rw [this]; exact (polyApply_mul (p := p) (q := s) (T := T) ‹PolynomialFunction p›
        ‹PolynomialFunction s ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z›.1).1
    We claim that ∀ v : V, q(T) v = (0 : LinearMap V V) v
      Let v ∈ V
      We have q(T) v = p(T) ((s)(T) v) using operator_composition_apply
        := by rw [‹q(T) = (p(T)) ⋅ ((s)(T))›]; exact operator_composition_apply _ _ v
      Then q(T) v = (0 : LinearMap V V) v
        := by rw [this,
          ‹monic p ∧ p(T) = 0 ∧ ∀ r : F → F, monic r ∧ r(T) = 0 → degree p ≤ degree r›.2.1,
          ‹∀ v : V, (0 : LinearMap (F := F) V V) v = 0› ((s)(T) v),
          ‹∀ v : V, (0 : LinearMap (F := F) V V) v = 0› v]
    Then q(T) = 0, as desired
      := linear_map_ext this

Theorem 5.31 minimalPolynomial_restrict_multiple (minimal polynomial of a restriction operator)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Then ∃ s : F → F, s is a polynomial ∧
    ∀ z : F, minimalPolynomial T z = minimalPolynomial (T|_U) z ⋅ s z.
Proof
  We have (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q using 5.24
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By monic_polynomial, (minimalPolynomial T) is a polynomial
    := monic_polynomial ‹monic (minimalPolynomial T) ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, monic q ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q›.1
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional (U := U) ‹IsFiniteDimensional V› ‹Subspace U›
  By restricted_space_finite_dimension,
      (Set.univ : Set U) is finite-dimensional ∧
      dim (Set.univ : Set U) = dim U, and call this carrier_dimension
    := restricted_space_finite_dimension (U := U) ‹Subspace U› this
  We claim that ∀ u : U, (minimalPolynomial T)(T|_U) u = 0
    Let u : U
    By polyApply_restrict_apply, (minimalPolynomial T)(T|_U) u =
        (minimalPolynomial T)(T) u
      := polyApply_restrict_apply (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T›
        ‹PolynomialFunction (minimalPolynomial T)› u
    We have ((minimalPolynomial T)(T|_U) u : V) = 0 using map_zero
      := by
        rw [this, ‹monic (minimalPolynomial T) ∧ (minimalPolynomial T)(T) = 0 ∧
          ∀ q : F → F, monic q ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q›.2.1]
        exact map_zero_spec (u : V)
    By Subtype.ext, (minimalPolynomial T)(T|_U) u = 0
      := Subtype.ext this
  We claim that ∀ u : U, (minimalPolynomial T)(T|_U) u =
      (0 : LinearMap U U) u
    Let u : U
    Then (minimalPolynomial T)(T|_U) u =
        (0 : LinearMap U U) u using map_zero
      := by
        rw [‹∀ u : U, (minimalPolynomial T)(T|_U) u = 0› u]
        exact (map_zero_spec u).symm
  We have (minimalPolynomial T)(T|_U) = 0
    := linear_map_ext this
  By 5.29 and carrier_dimension, ∃ s : F → F, s is a polynomial ∧
      ∀ z : F, minimalPolynomial T z = minimalPolynomial (T|_U) z ⋅ s z, as desired
    := (polyApply_eq_zero_iff (V := U)
      carrier_dimension.1 (T|_U)
      ‹PolynomialFunction (minimalPolynomial T)›).mp this

Theorem 5.32 not_invertible_iff_coeff_zero (invertibility and the constant term of the minimal polynomial)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then ¬ (T is invertible) ↔ polynomialCoefficient (minimalPolynomial T) 0 = 0.
Proof
  By 1.30, (0 : F) • I (V := V) = 0
    := zero_smul (I (F := F) (V := V))
  By 1.32 and 1.31, -(0 : LinearMap V V) = 0
    := by rw [← neg_one_smul 0]; exact smul_zero (-1)
  We have T - (0 : F) • I (V := V) = T + -((0 : F) • I (V := V))
    := rfl
  Hence T - (0 : F) • I (V := V) = T
    := by
      rw [this, ‹(0 : F) • I (F := F) (V := V) = 0›,
        ‹-(0 : LinearMap (F := F) V V) = 0›, VectorSpace.additive_identity (F := F)]
  By 5.7, 0 is an eigenvalue of T ↔
      ¬ ((T - (0 : F) • I (V := V)) is invertible)
    := by
      rw [(eigenvalue_conditions ‹IsFiniteDimensional V› T 0).1,
        (eigenvalue_conditions ‹IsFiniteDimensional V› T 0).2.1]
      exact (eigenvalue_conditions ‹IsFiniteDimensional V› T 0).2.2.1
  Hence 0 is an eigenvalue of T ↔ ¬ (T is invertible)
    := by
      rw [‹T - (0 : F) • I (F := F) (V := V) = T›] at this
      exact this
  By 5.27, minimalPolynomial T 0 = 0 ↔ 0 is an eigenvalue of T
    := zeros_minimalPolynomial ‹IsFiniteDimensional V› T 0
  Thus ¬ (T is invertible) ↔ minimalPolynomial T 0 = 0
    := (‹0 is an eigenvalue of T ↔ ¬ (T is invertible)›).symm.trans this.symm
  By minimalPolynomial_polynomial, (minimalPolynomial T) is a polynomial
    := minimalPolynomial_polynomial ‹IsFiniteDimensional V› T
  By coefficientRepresentation_spec,
      ∀ z : F, minimalPolynomial T z =
        ∑ k, (coefficientRepresentation (minimalPolynomial T)).2 k ⋅ z ^ k.val,
      and call this representation
    := coefficientRepresentation_spec this
  By represented_polynomial_coefficient,
      polynomialCoefficient (minimalPolynomial T) 0 =
        (coefficientRepresentation (minimalPolynomial T)).2 0 using representation
    := represented_polynomial_coefficient representation 0
  By polynomial_at_zero, polynomialCoefficient (minimalPolynomial T) 0 = minimalPolynomial T 0
      using representation
    := by rw [this, representation 0]; exact (polynomial_at_zero _).symm
  Then ¬ (T is invertible) ↔ polynomialCoefficient (minimalPolynomial T) 0 = 0, as desired
    := by rw [this]; exact ‹¬IsInvertible T ↔ minimalPolynomial T 0 = 0›

end AnnihilatingPolynomials

Theorem quadratic_operator_apply
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F and v ∈ V.
  Then (T ^ 2 + b • T + c • I (F := F) (V := V)) v = T (T v) + b • T v + c • v.
Proof
  By opPower_successor, T ^ 2 = T ⋅ (T ^ 1)
    := opPower_successor T 1
  By opPower_one, T ^ 1 = T
    := opPower_one T
  We have (T ^ 2) v = T (T v) using operator_composition_apply
    := by rw [‹T ^ 2 = T ⋅ (T ^ 1)›, this, operator_composition_apply]
  We have (b • T) v = b • T v using map_smul
    := map_smul_spec b T v
  We have (c • I) v = c • I v using map_smul
    := map_smul_spec c (I (F := F) (V := V)) v
  We have (c • I) v = c • v using I
    := by rw [this, map_id_spec v]
  We have (T ^ 2 + b • T) v = (T ^ 2) v + (b • T) v using map_add
    := map_add_spec (T ^ 2) (b • T) v
  We have (T ^ 2 + b • T + c • I (V := V)) v =
      (T ^ 2 + b • T) v + (c • I) v using map_add
    := map_add_spec (T ^ 2 + b • T) (c • I (F := F) (V := V)) v
  Then (T ^ 2 + b • T + c • I (V := V)) v = T (T v) + b • T v + c • v,
      as desired
    := by
      rw [this, ‹(T ^ 2 + b • T) v = (T ^ 2) v + (b • T) v›,
        ‹(T ^ 2) v = T (T v)›, ‹(b • T) v = b • T v›,
        ‹(c • I (F := F) (V := V)) v = c • v›]

Theorem quadratic_positive
  Let b, c, x ∈ ℝ.
  Suppose b ^ 2 < 4 ⋅ c.
  Then 0 < x ^ 2 + b ⋅ x + c.
Proof
  By Arta.Almanac.Reals.real_square_nonnegative, 0 ≤ (x + b / 2) ^ 2
    := Arta.Almanac.Reals.real_square_nonnegative (x + b / 2)
  Because b ^ 2 < 4 ⋅ c, 0 < x ^ 2 + b ⋅ x + c, as desired
    := by linarith only [‹b ^ 2 < 4 ⋅ c›, this]

Theorem quadratic_operator_has_no_eigenvectors
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Suppose ∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0.
  Suppose T ^ 2 + b • T + c • I (F := F) (V := V) = 0.
  Then ∀ μ : F, ∀ v : V, T v = μ • v → v = 0.
Proof
  Let μ ∈ F
  Let v ∈ V
  Suppose T v = μ • v
  We have T (T v) = (μ ⋅ μ) • v using LinearMap.homogeneity
    := by rw [‹T v = μ • v›, LinearMap.homogeneity, ‹T v = μ • v›, ← VectorSpace.scalar_associativity]
  We have μ ⋅ μ = μ ^ 2
    := by ring
  We have T (T v) = μ ^ 2 • v
    := by rw [← this]; exact ‹T (T v) = (μ ⋅ μ) • v›
  We have b • T v = (b ⋅ μ) • v
    := by rw [‹T v = μ • v›, ← VectorSpace.scalar_associativity]
  By quadratic_operator_apply,
      (T ^ 2 + b • T + c • I (V := V)) v = T (T v) + b • T v + c • v
    := quadratic_operator_apply T b c v
  We have (T ^ 2 + b • T + c • I (V := V)) v = (μ ^ 2 + b ⋅ μ + c) • v
    := by
      rw [this, ‹T (T v) = μ ^ 2 • v›, ‹b • T v = (b ⋅ μ) • v›,
        ← VectorSpace.distributivity_over_scalars, ← VectorSpace.distributivity_over_scalars]
  Because T ^ 2 + b • T + c • I = 0, (μ ^ 2 + b ⋅ μ + c) • v = 0
    := by rw [← this, ‹T ^ 2 + b • T + c • I (F := F) (V := V) = 0›]; exact map_zero_spec v
  Suppose not
  By scalar_times_nonzero, μ ^ 2 + b ⋅ μ + c = 0
    := scalar_times_nonzero ‹v ≠ 0› ‹(μ ^ 2 + b ⋅ μ + c) • v = 0›
  Because ∀ a : F, a ^ 2 + b ⋅ a + c ≠ 0, μ ^ 2 + b ⋅ μ + c ≠ 0, a contradiction
    := ‹∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0› μ

Theorem zero_space_basis
  Let V be a vector space over F.
  Then (fun _i : Fin 0 ↦ (0 : V)) is a basis of ({0} : Set V).
Proof
  Define z = fun _i : Fin 0 ↦ (0 : V)
  We claim that z is linearly independent
    Let a ∈ Fin 0 → F
    Suppose (∑ i, a i • z i) = 0
    Let i ∈ Fin 0
    Then a i = 0
      := Fin.elim0 i
  We claim that span z ⊆ {0}
    Let x ∈ span z
    Choose a ∈ Fin 0 → F such that x = ∑ i, a i • z i
      := this
    By sum_fin_zero, x = 0
      := by rw [‹x = ∑ i, a i • z i›, sum_fin_zero]
    Then x ∈ ({0} : Set V)
      := this
  We claim that {0} ⊆ span z
    Let x ∈ ({0} : Set V)
    We have x = 0
      := this
    Define a = fun _i : Fin 0 ↦ (0 : F)
    By sum_fin_zero, (∑ i, a i • z i) = 0
      := sum_fin_zero (fun i ↦ a i • z i)
    We have x = ∑ i, a i • z i
      := ‹x = 0›.trans this.symm
    Then x ∈ span z
      := ⟨a, this⟩
  By Arta.Almanac.Sets.subset_antisymm, span z = {0}
    := Arta.Almanac.Sets.subset_antisymm ‹span z ⊆ ({0} : Set V)› this
  Then (fun _i : Fin 0 ↦ 0) is a basis of ({0} : Set V), as desired
    := ⟨‹LinIndep z›, this⟩

Theorem maximal_even_invariant_subspace
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then ∃ U : Set V, U is invariant under T ∧ Even (dim U) ∧
    ∀ Z : Set V, Z is invariant under T ∧ Even (dim Z) → dim Z ≤ dim U.
Proof
  By zero_space_basis, (fun _i : Fin 0 ↦ 0) is a basis of ({0} : Set V)
    := zero_space_basis
  By dim_eq_length, dim ({0} : Set V) = 0
    := dim_eq_length ‹IsBasis (fun _i : Fin 0 ↦ (0 : V)) ({0} : Set V)›
  We have Even (dim ({0} : Set V))
    := ⟨0, this⟩
  By 2.6, (span (fun _i : Fin 0 ↦ (0 : V))) is a subspace of V
    := (span_smallest (fun _i : Fin 0 ↦ 0)).1
  We have ({0} : Set V) is a subspace of V
    := by rw [← ‹IsBasis (fun _i : Fin 0 ↦ (0 : V)) ({0} : Set V)›.2]; exact this
  We claim that ∀ x ∈ ({0} : Set V), T x ∈ ({0} : Set V)
    Let x ∈ ({0} : Set V)
    We have x = 0
      := this
    By 3.10, T x = 0
      := by rw [this]; exact linear_map_zero T
    Then T x ∈ ({0} : Set V)
      := this
  We have {0} is invariant under T
    := ⟨‹Subspace ({0} : Set V)›, this⟩
  Define P = fun k : ℕ ↦ ∃ U : Set V, U is invariant under T ∧
    Even (dim U) ∧ dim U + k = dim V
  We have dim ({0} : Set V) + dim V = dim V
    := by omega
  We have P (dim V)
    := ⟨{0}, ‹invariant_subspace ({0} : Set V) T›, ‹Even (dim ({0} : Set V))›, this⟩
  We have ∃ k, P k
    := ⟨dim V, this⟩
  Choose k ∈ ℕ such that P k ∧ ∀ j < k, ¬ P j using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness this
  Choose U ∈ Set V such that U is invariant under T ∧
      Even (dim U) ∧ dim U + k = dim V
    := ‹P k ∧ ∀ j < k, ¬ P j›.1
  We claim that ∀ Z : Set V, Z is invariant under T ∧ Even (dim Z) → dim Z ≤ dim U
    Let Z ∈ Set V
    Suppose Z is invariant under T ∧ Even (dim Z)
    By 2.37, dim Z ≤ dim V
      := dim_le ‹IsFiniteDimensional V›
        ‹invariant_subspace Z T ∧ Even (dim Z)›.1.1
    Define j = dim V - dim Z
    We have dim Z + j = dim V
      := by omega
    We have P j
      := ⟨Z, ‹invariant_subspace Z T ∧ Even (dim Z)›.1,
        ‹invariant_subspace Z T ∧ Even (dim Z)›.2, this⟩
    Suppose not
    We have j < k
      := by omega
    Because j < k, ¬ P j, a contradiction
      := ‹P k ∧ ∀ j < k, ¬ P j›.2 j ‹j < k›
  Then ∃ U : Set V, U is invariant under T ∧ Even (dim U) ∧
      ∀ Z : Set V, Z is invariant under T ∧ Even (dim Z) → dim Z ≤ dim U,
      as desired
    := ⟨U, ‹invariant_subspace U T ∧ Even (dim U) ∧
      dim U + k = dim V›.1,
      ‹invariant_subspace U T ∧ Even (dim U) ∧
      dim U + k = dim V›.2.1, this⟩

Theorem independent_list_of_full_subspace_dimension
  Let V be a vector space over F.
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Let n ∈ ℕ and u : Fin n → V.
  Suppose u is linearly independent.
  Suppose ∀ i, u i ∈ U.
  Suppose n = dim U.
  Then u is a basis of U.
Proof
  Choose k ∈ ℕ such that ∃ v : Fin k → V, (Fin.append u v) is a basis of U using extend_basis_in
    := extend_basis_in ‹IsFiniteDimensional U› ‹LinIndep u› ‹∀ i, u i ∈ U›
  Choose v ∈ Fin k → V such that (Fin.append u v) is a basis of U
    := this
  By dim_eq_length, dim U = n + k
    := dim_eq_length this
  We have k = 0
    := by omega
  Substituting 0 for k
  We claim that ∀ i : Fin n, Fin.append u v i = u i
    Let i ∈ Fin n
    By Arta.Almanac.FiniteSets.append_left, Fin.append u v i = u i
      := Arta.Almanac.FiniteSets.append_left u v i
  We have Fin.append u v = u
    := funext this
  Then u is a basis of U, as desired
    := by rw [← this]; exact ‹IsBasis (Fin.append u v) U›

Theorem no_eigenvectors_pair_independent
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Suppose ∀ μ : F, ∀ v : V, T v = μ • v → v = 0.
  Let w ∈ V.
  Suppose w ≠ 0.
  Then (![w, T w] : Fin 2 → V) is linearly independent.
Proof
  Define u = fun i : Fin 1 ↦ w
  We claim that u is linearly independent
    Let a ∈ Fin 1 → F
    Suppose (∑ i, a i • u i) = 0
    By sum_one, a 0 • w = 0
      := by rw [sum_one] at this; exact this
    By scalar_times_nonzero, a 0 = 0
      := scalar_times_nonzero ‹w ≠ 0› this
    Let i ∈ Fin 1
    We have i = 0
      := by omega
    Then a i = 0
      := by rw [this]; exact ‹a 0 = 0›
  We claim that T w ∉ span u
    Suppose T w ∈ span u
    Choose a ∈ Fin 1 → F such that T w = ∑ i, a i • u i
      := this
    By sum_one, T w = a 0 • w
      := by rw [‹T w = ∑ i, a i • u i›, sum_one]
    Because (∀ μ : F, ∀ v : V, T v = μ • v → v = 0), w = 0, a contradiction
      := ‹∀ μ : F, ∀ v : V, T v = μ • v → v = 0› (a 0) w this
  By independent_snoc, (Fin.snoc (α := fun _ ↦ V) u (T w)) is linearly independent
    := independent_snoc (x := T w) ‹LinIndep u› this
  We have ∀ i : Fin 2, Fin.snoc (α := fun _ ↦ V) u (T w) i = (![w, T w] : Fin 2 → V) i
      using Arta.Almanac.FiniteSets.forall_two
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨rfl, rfl⟩
  We have Fin.snoc (α := fun _ ↦ V) u (T w) = (![w, T w] : Fin 2 → V)
    := funext this
  Then (![w, T w] : Fin 2 → V) is linearly independent, as desired
    := by rw [← this]; exact ‹LinIndep (Fin.snoc (α := fun _ ↦ V) u (T w))›

Theorem invariant_span_of_images
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose ∀ i, T (v i) ∈ span v.
  Then (span v) is invariant under T.
Proof
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  We claim that ∀ x ∈ span v, T x ∈ span v
    Let x ∈ span v
    Choose a ∈ Fin n → F such that x = ∑ i, a i • v i
      := this
    By operator_combination, T x = ∑ i, a i • T (v i)
      := by rw [‹x = ∑ i, a i • v i›, operator_combination]
    We claim that ∀ i, a i • T (v i) ∈ span v
      Let i ∈ Fin n
      Because (∀ j, T (v j) ∈ span v), T (v i) ∈ span v
        := ‹∀ i, T (v i) ∈ span v› i
      Then a i • T (v i) ∈ span v
        := ‹Subspace (span v)›.2.1 (a i) (T (v i)) this
    By subspace_sum, (∑ i, a i • T (v i)) ∈ span v
      := subspace_sum (U := span v) (w := fun i ↦ a i • T (v i)) ‹Subspace (span v)› this
    Then T x ∈ span v
      := by rw [‹T x = ∑ i, a i • T (v i)›]; exact this
  Then (span v) is invariant under T, as desired
    := ⟨‹Subspace (span v)›, this⟩

Theorem quadratic_pair_invariant
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F and w ∈ V.
  Suppose T ^ 2 + b • T + c • I (F := F) (V := V) = 0.
  Then (span (![w, T w] : Fin 2 → V)) is invariant under T.
Proof
  Define P = span (![w, T w] : Fin 2 → V)
  By 2.6, P is a subspace of V
    := (span_smallest (![w, T w] : Fin 2 → V)).1
  By 2.6, w ∈ P
    := (span_smallest (![w, T w] : Fin 2 → V)).2.1 0
  By 2.6, T w ∈ P
    := (span_smallest (![w, T w] : Fin 2 → V)).2.1 1
  We have b • T w ∈ P
    := ‹Subspace P›.2.1 b (T w) this
  We have c • w ∈ P
    := ‹Subspace P›.2.1 c w ‹w ∈ P›
  We have b • T w + c • w ∈ P
    := ‹Subspace P›.1 _ ‹b • T w ∈ P› _ this
  By subspace_neg, -(b • T w + c • w) ∈ P
    := subspace_neg (U := P) ‹Subspace P› this
  Because T ^ 2 + b • T + c • I = 0, T (T w) + b • T w + c • w = 0
    := by rw [← quadratic_operator_apply T b c w, ‹T ^ 2 + b • T + c • I (F := F) (V := V) = 0›]; exact map_zero_spec w
  We have T (T w) + (b • T w + c • w) = 0
    := by rw [← VectorSpace.associativity (F := F)]; exact this
  By add_eq_neg, T (T w) = -(b • T w + c • w)
    := (add_eq_neg _ _).mp this
  We have T (T w) ∈ P
    := by rw [this]; exact ‹-(b • T w + c • w) ∈ P›
  We have ∀ i : Fin 2, T ((![w, T w] : Fin 2 → V) i) ∈ P
      using Arta.Almanac.FiniteSets.forall_two
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹T w ∈ P›, this⟩
  By invariant_span_of_images, (span (![w, T w] : Fin 2 → V)) is invariant under T, as desired
    := invariant_span_of_images (v := (![w, T w] : Fin 2 → V)) this

Theorem invariant_plane_intersection_zero
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Suppose ∀ μ : F, ∀ v : V, T v = μ • v → v = 0.
  Let U, P ⊆ V.
  Suppose U is invariant under T.
  Suppose P is invariant under T.
  Suppose P is finite-dimensional.
  Suppose dim P = 2.
  Let w ∈ P.
  Suppose w ∉ U.
  Then U ∩ P = {0}.
Proof
  We have 0 ∈ U ∩ P
    := ⟨‹U is invariant under T›.1.2.2.1, ‹P is invariant under T›.1.2.2.1⟩
  We claim that ∀ x ∈ U ∩ P, x = 0
    Let x ∈ U ∩ P
    Suppose not
    By no_eigenvectors_pair_independent, (![x, T x] : Fin 2 → V) is linearly independent
      := no_eigenvectors_pair_independent (w := x) ‹∀ μ : F, ∀ v : V, T v = μ • v → v = 0› ‹x ≠ 0›
    Because P is invariant under T, T x ∈ P
      := ‹P is invariant under T›.2 x ‹x ∈ U ∩ P›.2
    We have ∀ i : Fin 2, (![x, T x] : Fin 2 → V) i ∈ P
        using Arta.Almanac.FiniteSets.forall_two
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹x ∈ U ∩ P›.2, this⟩
    By independent_list_of_full_subspace_dimension,
        (![x, T x] : Fin 2 → V) is a basis of P
      := independent_list_of_full_subspace_dimension (U := P) (u := (![x, T x] : Fin 2 → V))
        ‹IsFiniteDimensional P› ‹LinIndep (![x, T x])› this ‹dim P = 2›.symm
    Because U is invariant under T, T x ∈ U
      := ‹U is invariant under T›.2 x ‹x ∈ U ∩ P›.1
    We have ∀ i : Fin 2, (![x, T x] : Fin 2 → V) i ∈ U
        using Arta.Almanac.FiniteSets.forall_two
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹x ∈ U ∩ P›.1, this⟩
    By 2.6, span (![x, T x] : Fin 2 → V) ⊆ U
      := (span_smallest (![x, T x] : Fin 2 → V)).2.2 U ‹U is invariant under T›.1 this
    We have P ⊆ U
      := by rw [← ‹IsBasis (![x, T x] : Fin 2 → V) P›.2]; exact this
    Then w ∈ U, a contradiction
      := this ‹w ∈ P›
  By Arta.Almanac.Sets.equal_singleton, U ∩ P = {0}, as desired
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨‹0 ∈ U ∩ P›, this⟩

Theorem invariant_sum_spaces
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let n ∈ ℕ and U : Fin n → Set V.
  Suppose ∀ i, (U i) is invariant under T.
  Then (sum_space U) is invariant under T.
Proof
  We claim that ∀ i, (U i) is a subspace of V
    Let i ∈ Fin n
    Because (∀ j, (U j) is invariant under T), (U i) is invariant under T
      := ‹∀ i, (U i) is invariant under T› i
    Then (U i) is a subspace of V
      := this.1
  By 1.40, (sum_space U) is a subspace of V
    := (sum_smallest (U := U) this).1
  We claim that ∀ x ∈ sum_space U, T x ∈ sum_space U
    Let x ∈ sum_space U
    Choose w ∈ Fin n → V such that (∀ i, w i ∈ U i) ∧ x = ∑ i, w i
      := this
    We claim that ∀ i, T (w i) ∈ U i
      Let i ∈ Fin n
      We have w i ∈ U i
        := ‹(∀ i, w i ∈ U i) ∧ x = ∑ i, w i›.1 i
      Because (∀ j, (U j) is invariant under T), T (w i) ∈ U i
        := (‹∀ i, (U i) is invariant under T› i).2 (w i) this
    By 3.10, T 0 = 0
      := linear_map_zero T
    By sum_map, T (∑ i, w i) = ∑ i, T (w i) using LinearMap.additivity
      := sum_map Finset.univ (f := fun x ↦ T x) w this (fun x y ↦ LinearMap.additivity T x y)
    We have T x = ∑ i, T (w i)
      := by rw [‹(∀ i, w i ∈ U i) ∧ x = ∑ i, w i›.2]; exact this
    Define z = fun i : Fin n ↦ T (w i)
    Then T x ∈ sum_space U
      := ⟨z, ‹∀ i, T (w i) ∈ U i›, ‹T x = ∑ i, T (w i)›⟩
  Then (sum_space U) is invariant under T, as desired
    := ⟨‹Subspace (sum_space U)›, this⟩

Theorem quadratic_operator_even_dimension
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Suppose ∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0.
  Suppose T ^ 2 + b • T + c • I (F := F) (V := V) = 0.
  Then Even (dim V).
Proof
  By quadratic_operator_has_no_eigenvectors, ∀ μ : F, ∀ v : V, T v = μ • v → v = 0
    := quadratic_operator_has_no_eigenvectors (T := T) (b := b) (c := c) ‹∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0› ‹T ^ 2 + b • T + c • I (F := F) (V := V) = 0›
  We have ∀ μ : F, ∀ v : V, T v = μ • v → v = 0, and call this noEigenvectors
    := this
  Choose U ∈ Set V such that U is invariant under T ∧ Even (dim U) ∧
      ∀ Z : Set V, Z is invariant under T ∧ Even (dim Z) → dim Z ≤ dim U
      using maximal_even_invariant_subspace
    := maximal_even_invariant_subspace ‹IsFiniteDimensional V› T
  We have U is invariant under T, and call this invariantU
    := ‹invariant_subspace U T ∧ Even (dim U) ∧
      ∀ Z : Set V, invariant_subspace Z T ∧ Even (dim Z) → dim Z ≤ dim U›.1
  We have Even (dim U), and call this evenU
    := ‹invariant_subspace U T ∧ Even (dim U) ∧
      ∀ Z : Set V, invariant_subspace Z T ∧ Even (dim Z) → dim Z ≤ dim U›.2.1
  We have ∀ Z : Set V, Z is invariant under T ∧ Even (dim Z) → dim Z ≤ dim U,
      and call this maximalU
    := ‹invariant_subspace U T ∧ Even (dim U) ∧
      ∀ Z : Set V, invariant_subspace Z T ∧ Even (dim Z) → dim Z ≤ dim U›.2.2
  We consider the cases of U = V
  Case U = V
    By evenU, Even (dim V), as desired
      := by rw [← this]; exact evenU
  Case U ≠ V
    We claim that ¬ (∀ w : V, w ∈ U)
      Suppose ∀ w : V, w ∈ U
      By Arta.Almanac.Sets.eq_univ_of_forall, U = V, a contradiction
        := Arta.Almanac.Sets.eq_univ_of_forall this
    Choose w ∈ V such that w ∉ U
      := Classical.not_forall.mp this
    We claim that w ≠ 0
      Suppose w = 0
      By invariantU, w ∈ U, a contradiction
        := by rw [this]; exact invariantU.1.2.2.1
    Define v = (![w, T w] : Fin 2 → V)
    Define P = span v
    By quadratic_pair_invariant, P is invariant under T
      := quadratic_pair_invariant (T := T) (b := b) (c := c) (w := w) ‹T ^ 2 + b • T + c • I (F := F) (V := V) = 0›
    We have P is invariant under T, and call this invariantP
      := this
    By no_eigenvectors_pair_independent, (![w, T w] : Fin 2 → V) is linearly independent using noEigenvectors
      := no_eigenvectors_pair_independent (T := T) (w := w) noEigenvectors ‹w ≠ 0›
    We have (![w, T w] : Fin 2 → V) is a basis of P
      := ⟨this, rfl⟩
    We have P is finite-dimensional
      := ⟨2, v, rfl⟩
    By dim_eq_length, dim P = 2
      := dim_eq_length ‹IsBasis (![w, T w] : Fin 2 → V) P›
    By 2.6, w ∈ P
      := (span_smallest (![w, T w] : Fin 2 → V)).2.1 0
    By invariant_plane_intersection_zero, U ∩ P = {0} using noEigenvectors, invariantU and invariantP
      := invariant_plane_intersection_zero (T := T) (U := U) (P := P) (w := w)
        noEigenvectors invariantU invariantP ‹IsFiniteDimensional P› ‹dim P = 2› this ‹w ∉ U›
    By zero_space_basis, (fun _i : Fin 0 ↦ 0) is a basis of ({0} : Set V)
      := zero_space_basis
    By dim_eq_length, dim ({0} : Set V) = 0
      := dim_eq_length this
    We have dim (U ∩ P) = 0
      := by rw [‹U ∩ P = {0}›]; exact this
    Define Q = sum_space (![U, P] : Fin 2 → Set V)
    We have ∀ i : Fin 2, ((![U, P] : Fin 2 → Set V) i) is invariant under T
        using Arta.Almanac.FiniteSets.forall_two, invariantU and invariantP
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨invariantU, invariantP⟩
    By invariant_sum_spaces, Q is invariant under T
      := invariant_sum_spaces (T := T) (U := ![U, P]) this
    We have Q is invariant under T, and call this invariantQ
      := this
    By 2.43, dim Q = dim U + (dim P : ℤ) - dim (U ∩ P)
      := dim_sum ‹IsFiniteDimensional V› invariantU.1 invariantP.1
    We have dim Q = dim U + 2
      := by omega
    Choose r ∈ ℕ such that dim U = r + r using evenU
      := evenU
    We have dim Q = (r + 1) + (r + 1)
      := by rw [‹dim Q = dim U + 2›, ‹dim U = r + r›]; omega
    We have Even (dim Q)
      := ⟨r + 1, this⟩
    By maximalU, dim Q ≤ dim U using invariantQ
      := maximalU Q ⟨invariantQ, this⟩
    Because dim Q = dim U + 2, ¬ (dim Q ≤ dim U), a contradiction
      := by rw [‹dim Q = dim U + 2›]; omega

Theorem polynomial_quadratic_operator
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Then (fun z : F ↦ z ^ 2 + b ⋅ z + c) is a polynomial ∧
    (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = T ^ 2 + b • T + c • I (F := F) (V := V).
Proof
  Define a = (![c, b, 1] : Fin 3 → F)
  We have a 0 = c ∧ a 1 = b ∧ a 2 = 1
    := ⟨rfl, rfl, rfl⟩
  We have (2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1
    := ⟨rfl, rfl⟩
  By quadratic_polynomial_representation, ∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i, a i ⋅ z ^ i.val
    := quadratic_polynomial_representation b c
  We have (fun z : F ↦ z ^ 2 + b ⋅ z + c) is a polynomial
    := ⟨2, a, this⟩
  By polynomialEvaluation_spec, (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec (fun z : F ↦ z ^ 2 + b ⋅ z + c) T) this 2 a
      ‹∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i, a i ⋅ z ^ i.val›
  By sum_remove_index, (∑ i, a i • T ^ i.val) =
      a 2 • T ^ 2 + ∑ i : Fin 2, a ((2 : Fin 3).succAbove i) • T ^ ((2 : Fin 3).succAbove i).val
    := sum_remove_index _ 2
  By sum_two, (∑ i : Fin 2, a ((2 : Fin 3).succAbove i) • T ^ ((2 : Fin 3).succAbove i).val) =
      a ((2 : Fin 3).succAbove 0) • T ^ ((2 : Fin 3).succAbove 0).val +
      a ((2 : Fin 3).succAbove 1) • T ^ ((2 : Fin 3).succAbove 1).val
    := sum_two _
  We have (∑ i, a i • T ^ i.val) = a 2 • T ^ 2 + (a 0 • T ^ 0 + a 1 • T ^ 1)
    := by
      rw [‹(∑ i, a i • T ^ i.val) =
        a 2 • T ^ 2 + ∑ i : Fin 2, a ((2 : Fin 3).succAbove i) • T ^ ((2 : Fin 3).succAbove i).val›,
        this, ‹(2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1›.1,
        ‹(2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1›.2]
      exact rfl
  We have (∑ i, a i • T ^ i.val) = T ^ 2 + b • T + c • I (V := V)
      using opPower_zero and opPower_one
    := by
      rw [this, ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.1,
        ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.2.1, ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.2.2,
        VectorSpace.multiplicative_identity, opPower_zero, opPower_one,
        VectorSpace.commutativity (F := F) (c • I) (b • T), ← VectorSpace.associativity (F := F)]
  We have (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = T ^ 2 + b • T + c • I (V := V)
    := ‹(fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = ∑ i, a i • T ^ i.val›.trans this
  Then (fun z : F ↦ z ^ 2 + b ⋅ z + c) is a polynomial ∧
      (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = T ^ 2 + b • T + c • I (V := V),
      as desired
    := ⟨‹PolynomialFunction (fun z : F ↦ z ^ 2 + b ⋅ z + c)›, this⟩

Theorem quadratic_null_invariant
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Then (null (T ^ 2 + b • T + c • I (F := F) (V := V))) is invariant under T.
Proof
  By polynomial_quadratic_operator,
      (fun z : F ↦ z ^ 2 + b ⋅ z + c) is a polynomial ∧
      (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = T ^ 2 + b • T + c • I (V := V)
    := polynomial_quadratic_operator T b c
  By 5.18, (null ((fun z : F ↦ z ^ 2 + b ⋅ z + c)(T))) is invariant under T
    := (null_range_invariant (T := T) (p := fun z : F ↦ z ^ 2 + b ⋅ z + c) this.1).1
  Then (null (T ^ 2 + b • T + c • I (V := V))) is invariant under T, as desired
    := by
      rw [← ‹PolynomialFunction (fun z : F ↦ z ^ 2 + b ⋅ z + c) ∧
        (fun z : F ↦ z ^ 2 + b ⋅ z + c)(T) = T ^ 2 + b • T + c • I (V := V)›.2]
      exact this

Theorem quadratic_restriction_zero
  Let V be a vector space over F.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Suppose ∀ u ∈ U, (T ^ 2 + b • T + c • I (F := F) (V := V)) u = 0.
  Then (T|_U) ^ 2 + b • (T|_U) + c • I (F := F) (V := U) = 0.
Proof
  Define S = (T|_U)
  Define Q = S ^ 2 + b • S + c • I (V := U)
  We claim that ∀ u : U, S u = T u
    Let u : U
    By restrictOp, S u = T u
      := restrictOp_spec (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T› u
  We have ∀ u : U, S u = T u, and call this restriction
    := this
  We claim that ∀ u : U, Q u = 0
    Let u : U
    By restriction, S (S u) = T (S u)
      := restriction (S u)
    We have S (S u) = T (T u) using restriction
      := by rw [this, restriction u]
    By quadratic_operator_apply, Q u = S (S u) + b • S u + c • u
      := quadratic_operator_apply S b c u
    We have (Q u : V) = (S (S u) : V) + b • (S u : V) + c • (u : V)
      := congrArg (fun x : U ↦ (x : V)) this
    We have Q u = T (T u) + b • T u + c • u using restriction
      := by rw [this, ‹S (S u) = T (T u)›, restriction u]
    By quadratic_operator_apply, Q u = (T ^ 2 + b • T + c • I (V := V)) u
      := by rw [quadratic_operator_apply T b c u]; exact this
    Because (∀ v ∈ U, (T ^ 2 + b • T + c • I (V := V)) v = 0), (T ^ 2 + b • T + c • I (V := V)) u = 0
      := ‹∀ u ∈ U, (T ^ 2 + b • T + c • I (F := F) (V := V)) u = 0› u u.property
    We have (Q u : V) = 0
      := ‹(Q u : V) = (T ^ 2 + b • T + c • I (V := V)) u›.trans this
    By Subtype.ext, Q u = 0
      := Subtype.ext this
  We claim that ∀ u : U, Q u = (0 : LinearMap U U) u
    Let u : U
    Then Q u = (0 : LinearMap U U) u using map_zero
      := by rw [‹∀ u : U, Q u = 0› u]; exact (map_zero_spec u).symm
  Then (T|_U) ^ 2 + b • (T|_U) + c • I (V := U) = 0, as desired
    := linear_map_ext this

Theorem quadratic_null_even_dimension
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let b, c ∈ F.
  Suppose ∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0.
  Then Even (dim (null (T ^ 2 + b • T + c • I (F := F) (V := V)))).
Proof
  Define U = null (T ^ 2 + b • T + c • I (V := V))
  By quadratic_null_invariant, U is invariant under T
    := quadratic_null_invariant T b c
  We have U is a subspace of V
    := this.1
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By restricted_space_finite_dimension,
      (Set.univ : Set U) is finite-dimensional ∧
      dim (Set.univ : Set U) = dim U, and call this carrier_dimension
    := restricted_space_finite_dimension ‹Subspace U› ‹IsFiniteDimensional U›
  We claim that ∀ u ∈ U, (T ^ 2 + b • T + c • I (V := V)) u = 0
    Let u ∈ U
    Then (T ^ 2 + b • T + c • I (V := V)) u = 0
      := this
  By quadratic_restriction_zero,
      (T|_U) ^ 2 + b • (T|_U) + c • I (V := U) = 0
    := quadratic_restriction_zero (T := T) (b := b) (c := c) (U := U)
      ‹Subspace U› ‹invariant_subspace U T› this
  By quadratic_operator_even_dimension and carrier_dimension, Even (dim U)
    := by
      rw [← carrier_dimension.2]
      exact quadratic_operator_even_dimension (F := F) carrier_dimension.1
        (T := (T|_U)) ‹∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0›
        ‹(T|_U) ^ 2 + b • (T|_U) + c • I (F := F) (V := U) = 0›
Theorem 5.33 even_dim_null (even-dimensional null space)
  Let W be a vector space over ℝ.
  Suppose W is finite-dimensional.
  Let T be a linear map from W to W.
  Let b, c ∈ ℝ.
  Suppose b ^ 2 < 4 ⋅ c.
  Then Even (dim (null (T ^ 2 + b • T + c • I))).
Proof
  We claim that ∀ μ : ℝ, μ ^ 2 + b ⋅ μ + c ≠ 0
    Let μ ∈ ℝ
    By quadratic_positive, 0 < μ ^ 2 + b ⋅ μ + c
      := quadratic_positive (x := μ) ‹b ^ 2 < 4 ⋅ c›
    Hence μ ^ 2 + b ⋅ μ + c ≠ 0, as desired
      := by linarith
  By quadratic_null_even_dimension,
      Even (dim (null (T ^ 2 + b • T + c • I))), as desired
    := quadratic_null_even_dimension (F := ℝ) (T := T) (b := b) (c := c)
      ‹IsFiniteDimensional W› this

Theorem real_polynomial_root_or_quadratic
  Let p ∈ ℝ → ℝ.
  Suppose p is a polynomial.
  Suppose ¬ (∃ c : ℝ, ∀ z : ℝ, p z = c).
  Then (∃ μ : ℝ, p μ = 0) ∨
    ∃ b c : ℝ, b ^ 2 < 4 ⋅ c ∧ ∃ q : ℝ → ℝ,
      q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
      ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c).
Proof
  By 4.16, choose a ∈ ℝ and l ∈ List ℝ and Q ∈ List (ℝ × ℝ) such that
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      (∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
      ∀ c' : ℝ, ∀ l' : List ℝ, ∀ Q' : List (ℝ × ℝ),
        (∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2) →
        (∀ z : ℝ, p z = c' ⋅ (l'.map (fun μ ↦ z - μ)).prod ⋅
          (Q'.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) →
        c' = a ∧ l'.Perm l ∧ Q'.Perm Q
    := real_factorization ‹PolynomialFunction p› ‹¬ (∃ c : ℝ, ∀ z : ℝ, p z = c)›
  We have ∃ a : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
    := ⟨a, l, Q, this.1, this.2.1⟩
  By real_polynomial_root_or_quadratic_of_factorization, the desired result holds
    := real_polynomial_root_or_quadratic_of_factorization
      ‹¬ (∃ c : ℝ, ∀ z : ℝ, p z = c)› this
Theorem one_dimensional_eigenvalue
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Suppose dim V = 1.
  Let T be a linear map from V to V.
  Then ∃ μ : F, μ is an eigenvalue of T.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := this
  By dim_eq_length, dim V = n
    := dim_eq_length (U := Set.univ) this
  We have n = 1
    := by omega
  Substituting 1 for n
  We claim that v 0 ≠ 0
    Suppose v 0 = 0
    Define a = fun _ : Fin 1 ↦ (1 : F)
    We have (∑ i, a i • v i) = 0 using sum_one and smul_zero
      := by rw [sum_one, ‹v 0 = 0›, smul_zero]
    We have a 0 = 0
      := ‹IsBasis v V›.1 a this 0
    By the definition of a, a 0 ≠ 0, a contradiction
      := by rw [a_def]; norm_num
  We have T (v 0) ∈ span v
    := by rw [‹IsBasis v V›.2]; exact True.intro
  Choose a ∈ Fin 1 → F such that T (v 0) = ∑ i, a i • v i
    := this
  We have T (v 0) = a 0 • v 0 using sum_one
    := by rw [sum_one] at this; exact this
  Take a 0
  Then (a 0) is an eigenvalue of T, as desired
    := ⟨v 0, ‹v 0 ≠ 0›, this⟩

Theorem minimal_polynomial_nonconstant
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Suppose 0 < dim V.
  Let T be a linear map from V to V.
  Then ¬ (∃ c : F, ∀ z : F, minimalPolynomial T z = c).
Proof
  Suppose ∃ c : F, ∀ z : F, minimalPolynomial T z = c
  Choose c ∈ F such that ∀ z : F, minimalPolynomial T z = c
    := this
  We have minimalPolynomial T = fun _ : F ↦ c
    := funext this
  By 5.24, (minimalPolynomial T) is monic ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, q is monic ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q
    := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
  By monic_ne_zero, minimalPolynomial T ≠ 0
    := monic_ne_zero (p := minimalPolynomial T) this.1
  We claim that c ≠ 0
    Suppose c = 0
    We have minimalPolynomial T = 0
      := by rw [‹minimalPolynomial T = fun _ : F ↦ c›, this]; exact rfl
    This is a contradiction
  We have (minimalPolynomial T) is a polynomial using monic_polynomial
    := monic_polynomial ‹monic (minimalPolynomial T) ∧ (minimalPolynomial T)(T) = 0 ∧
      ∀ q : F → F, monic q ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q›.1
  We have (fun _ : F ↦ c) is a polynomial using constant_polynomial
    := constant_polynomial c
  We have (minimalPolynomial T)(T) = (fun _ : F ↦ c)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction (minimalPolynomial T)› this
      ‹minimalPolynomial T = fun _ : F ↦ c›
  By polyApply_constant, (minimalPolynomial T)(T) = c • I
    := by rw [this]; exact polyApply_constant T c
  We claim that ∀ v : V, v = 0
    Let v ∈ V
    We have (c • I) v = c • I v using map_smul
      := map_smul_spec c (I (F := F) (V := V)) v
    We have (minimalPolynomial T)(T) v = c • v using I
      := by rw [‹(minimalPolynomial T)(T) = c • I›, this, map_id_spec v]
    We have (minimalPolynomial T)(T) v = 0 using map_zero
      := by
        rw [‹monic (minimalPolynomial T) ∧ (minimalPolynomial T)(T) = 0 ∧
          ∀ q : F → F, monic q ∧ q(T) = 0 → degree (minimalPolynomial T) ≤ degree q›.2.1]
        exact map_zero_spec v
    We have c • v = 0
      := ‹(minimalPolynomial T)(T) v = c • v›.symm.trans this
    Suppose not
    By scalar_times_nonzero, c = 0, a contradiction
      := scalar_times_nonzero (a := c) (v := v) ‹v ≠ 0› ‹c • v = 0›
  By Arta.Almanac.Sets.equal_singleton, V = {0}
    := (Arta.Almanac.Sets.equal_singleton V 0).mpr ⟨True.intro, fun v _ ↦ this v⟩
  By zero_space_basis, (fun _i : Fin 0 ↦ 0) is a basis of V
    := by rw [this]; exact zero_space_basis
  By dim_eq_length, dim V = 0
    := dim_eq_length (U := Set.univ) (v := fun _i : Fin 0 ↦ (0 : V)) this
  By hypothesis, 0 < dim V, a contradiction
    := ‹0 < dim V›

Theorem odd_dimension_from_quadratic_factors
  Suppose ∀ p : F → F, p is a polynomial → ¬ (∃ a : F, ∀ z : F, p z = a) →
    (∃ μ : F, p μ = 0) ∨
      ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
        ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
          ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c).
  Let V be a vector space over F.
  Suppose V is finite-dimensional.
  Suppose Odd (dim V).
  Let T be a linear map from V to V.
  Then ∃ μ : F, μ is an eigenvalue of T.
Proof
  We use strong induction on d = dim V
  We consider the cases of dim V = 1
  Case dim V = 1
    By one_dimensional_eigenvalue, ∃ μ : F, μ is an eigenvalue of T, as desired
      := one_dimensional_eigenvalue ‹IsFiniteDimensional V› this T
  Case dim V ≠ 1
    Recall that ∀ p : F → F, p is a polynomial → ¬ (∃ a : F, ∀ z : F, p z = a) →
      (∃ μ : F, p μ = 0) ∨
        ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c), and call this factors
      := ‹∀ p : F → F, p is a polynomial → ¬ (∃ a : F, ∀ z : F, p z = a) → (∃ μ : F, p μ = 0) ∨ ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧ ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧ ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)›
    Choose k ∈ ℕ such that dim V = 2 ⋅ k + 1
      := ‹Odd (dim V)›
    We have 3 ≤ dim V
      := by omega
    Define p = minimalPolynomial T
    By 5.24, p is monic ∧ p(T) = 0 ∧
        ∀ q : F → F, q is monic ∧ q(T) = 0 → degree p ≤ degree q
      := (minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›
    By monic_polynomial, p is a polynomial
      := monic_polynomial this.1
    We have 0 < dim V
      := by omega
    By minimal_polynomial_nonconstant, ¬ (∃ a : F, ∀ z : F, p z = a)
      := minimal_polynomial_nonconstant ‹IsFiniteDimensional V› this T
    By factors, (∃ μ : F, p μ = 0) ∨
        ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
      := factors p ‹PolynomialFunction p› ‹¬ (∃ a : F, ∀ z : F, p z = a)›
    We consider the cases (∃ μ : F, p μ = 0) and
        ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
      := this
    Case ∃ μ : F, p μ = 0
      Choose μ ∈ F such that p μ = 0
        := this
      By 5.27, μ is an eigenvalue of T
        := (zeros_minimalPolynomial ‹IsFiniteDimensional V› T μ).mp this
      Then ∃ μ : F, μ is an eigenvalue of T, as desired
        := ⟨μ, this⟩
    Case ∃ b c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
        ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
          ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
      Choose b ∈ F such that ∃ c : F, (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        := this
      Choose c ∈ F such that (∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        := this
      We have ∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0, and call this rootless
        := this.1
      Choose q ∈ F → F such that q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
          ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c), and call this factorization
        := ‹(∀ μ : F, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
          ∃ q : F → F, PolynomialFunction q ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : F, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)›.2
      Define r = fun z : F ↦ z ^ 2 + b ⋅ z + c
      Define Q = T ^ 2 + b • T + c • I
      By polynomial_quadratic_operator, r is a polynomial ∧ r(T) = Q
        := polynomial_quadratic_operator T b c
      We have p = q ⋅ r using factorization
        := funext factorization.2.2.2
      We have q is a polynomial using factorization
        := factorization.1
      We have r is a polynomial
        := ‹PolynomialFunction r ∧ r(T) = Q›.1
      We have (q ⋅ r) is a polynomial using polynomial_product_polynomial
        := polynomial_product_polynomial ‹PolynomialFunction q› this
      We have p(T) = (q ⋅ r)(T) using polynomialEvaluation_congr
        := polynomialEvaluation_congr T ‹PolynomialFunction p› this ‹p = q ⋅ r›
      By 5.17, p(T) = (q(T)) ⋅ Q using factorization
        := by
          rw [this]
          rw [(polyApply_mul (p := q) (q := r) (T := T) factorization.1
            ‹PolynomialFunction r ∧ r(T) = Q›.1).1, ‹PolynomialFunction r ∧ r(T) = Q›.2]
      Define U = range Q
      We claim that ∀ v ∈ U, q(T) v = 0
        Let v ∈ U
        Choose w ∈ V such that Q w = v
          := this
        We have q(T) v = p(T) w using operator_composition_apply
          := by rw [← this, ← operator_composition_apply, ← ‹p(T) = (q(T)) ⋅ Q›]
        Then q(T) v = 0 using map_zero
          := by
            rw [this, ‹monic p ∧ p(T) = 0 ∧
              ∀ q : F → F, monic q ∧ q(T) = 0 → degree p ≤ degree q›.2.1]
            exact map_zero_spec w
      We claim that U ≠ Set.univ
        Suppose U = Set.univ
        We claim that ∀ v : V, q(T) v = (0 : LinearMap V V) v
          Let v ∈ V
          We have v ∈ U
            := by rw [‹U = Set.univ›]; exact True.intro
          Then q(T) v = (0 : LinearMap V V) v using map_zero
            := by rw [‹∀ v ∈ U, q(T) v = 0› v this]; exact (map_zero_spec v).symm
        We have q(T) = 0
          := linear_map_ext this
        By minimal_annihilator_degree, degree p ≤ degree q using factorization
          := minimal_annihilator_degree ‹IsFiniteDimensional V› (T := T)
            (q := q) factorization.1 factorization.2.1 this
        Because degree q < degree p, ¬ (degree p ≤ degree q), a contradiction
          := fun h ↦ withBot_le_not_gt h ‹degree q < degree p›
      By 3.21, U is finite-dimensional ∧
          dim V = dim (null Q) + dim U
        := fundamental_theorem ‹IsFiniteDimensional V› Q
      By quadratic_null_even_dimension, Even (dim (null Q)) using rootless
        := quadratic_null_even_dimension (T := T) (b := b) (c := c)
          ‹IsFiniteDimensional V› rootless
      Choose j ∈ ℕ such that dim (null Q) = j + j
        := this
      We have dim U = 2 ⋅ (k - j) + 1
        := by omega
      By Arta.Almanac.Naturals.odd_of_double_add_one, Odd (dim U)
        := Arta.Almanac.Naturals.odd_of_double_add_one this
      By 3.18, U is a subspace of V
        := range_subspace Q
      By 2.37, dim U ≤ dim V
        := dim_le ‹IsFiniteDimensional V› ‹Subspace U›
      We claim that dim U < dim V
        Suppose not
        We have dim V ≤ dim U
          := Nat.le_of_not_gt this
        We have dim U = dim V
          := Nat.le_antisymm ‹dim U ≤ dim V› this
        By 2.39, U = Set.univ, a contradiction
          := eq_univ_of_dim_eq ‹IsFiniteDimensional V› ‹Subspace U› this
      By 5.18, U is invariant under T
        := by
          unfold U
          rw [← ‹PolynomialFunction r ∧ r(T) = Q›.2]
          exact (null_range_invariant T ‹PolynomialFunction r ∧ r(T) = Q›.1).2
      By restricted_space_finite_dimension,
          (Set.univ : Set U) is finite-dimensional ∧
          dim (Set.univ : Set U) = dim U, and call this carrier_dimension
        := restricted_space_finite_dimension ‹Subspace U›
          ‹IsFiniteDimensional U ∧ dim V = dim (null Q) + dim U›.1
      We have dim U < d
        := by rw [← ‹dim V = d›]; exact ‹dim U < dim V›
      By the induction hypothesis, ∃ μ : F, μ is an eigenvalue of (T|_U)
          using carrier_dimension
        := ‹∀ k < d, ∀ {W} [VectorSpace W F],
          IsFiniteDimensional W → Odd (dim W) →
            ∀ S : LinearMap W W, dim W = k →
              ∃ μ : F, eigenvalue μ S› (dim U) this carrier_dimension.1
          (by rw [carrier_dimension.2]; exact ‹Odd (dim U)›)
          (T|_U) carrier_dimension.2
      Choose μ ∈ F such that μ is an eigenvalue of (T|_U)
        := this
      Choose u : U such that u ≠ 0 ∧ (T|_U) u = μ • u
        := this
      We claim that (u : V) ≠ 0
        Suppose (u : V) = 0
        We have u = 0 using Subtype.ext
          := Subtype.ext this
        This is a contradiction
      We have ((T|_U) u : V) = (μ • u : U)
        := congrArg Subtype.val ‹u ≠ 0 ∧ (T|_U) u = μ • u›.2
      We have T u = μ • u using restrictOp
        := by
          rw [← restrictOp_spec (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T› u]
          exact this
      Take μ
      Then μ is an eigenvalue of T, as desired
        := ⟨u, ‹(u : V) ≠ 0›, this⟩

section OddDimensionalOperators

Throughout, let V be a vector space over F.

Theorem 5.34 odd_dim_eigenvalue (operators on odd-dimensional vector spaces have eigenvalues)
  Suppose V is finite-dimensional.
  Suppose Odd (dim V).
  Let T be a linear map from V to V.
  Then ∃ μ : F, μ is an eigenvalue of T.
Proof
  We consider the cases F = ℝ and F = ℂ
    := RealOrComplex.eq_real_or_eq_complex F
  Case F = ℝ
    Substituting ℝ for F
      := ‹F = ℝ›
    We claim that ∀ p : ℝ → ℝ, p is a polynomial → ¬ (∃ a : ℝ, ∀ z : ℝ, p z = a) →
        (∃ μ : ℝ, p μ = 0) ∨
          ∃ b c : ℝ, (∀ μ : ℝ, μ ^ 2 + b ⋅ μ + c ≠ 0) ∧
            ∃ q : ℝ → ℝ, q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
              ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
      Let p ∈ ℝ → ℝ
      Suppose p is a polynomial
      Suppose ¬ (∃ a : ℝ, ∀ z : ℝ, p z = a)
      Define negative_discriminant = fun b c : ℝ ↦ b ^ 2 < 4 ⋅ c
      By real_polynomial_root_or_quadratic,
          (∃ μ : ℝ, p μ = 0) ∨
            ∃ b c : ℝ, negative_discriminant b c ∧ ∃ q : ℝ → ℝ,
              q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
                ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        := real_polynomial_root_or_quadratic ‹PolynomialFunction p›
          ‹¬ (∃ a : ℝ, ∀ z : ℝ, p z = a)›
      We consider the cases (∃ μ : ℝ, p μ = 0) and
          ∃ b c : ℝ, negative_discriminant b c ∧ ∃ q : ℝ → ℝ,
            q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
              ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        := this
      Case ∃ μ : ℝ, p μ = 0
        Since ∃ μ : ℝ, p μ = 0, the desired result holds
          := Or.inl this
      Case ∃ b c : ℝ, negative_discriminant b c ∧ ∃ q : ℝ → ℝ,
          q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        Choose b ∈ ℝ such that ∃ c : ℝ, negative_discriminant b c ∧ ∃ q : ℝ → ℝ,
            q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
              ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
          := this
        Choose c ∈ ℝ such that negative_discriminant b c ∧ ∃ q : ℝ → ℝ,
            q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
              ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
          := this
        We have b ^ 2 < 4 ⋅ c
          := this.1
        Choose q ∈ ℝ → ℝ such that q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c), and call this factorization
          := ‹negative_discriminant b c ∧ ∃ q : ℝ → ℝ, PolynomialFunction q ∧ q ≠ 0 ∧ degree q < degree p ∧
            ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)›.2
        We claim that ∀ μ : ℝ, μ ^ 2 + b ⋅ μ + c ≠ 0
          Let μ ∈ ℝ
          By quadratic_positive, 0 < μ ^ 2 + b ⋅ μ + c
            := quadratic_positive (x := μ) ‹b ^ 2 < 4 ⋅ c›
          Hence μ ^ 2 + b ⋅ μ + c ≠ 0, as desired
            := by linarith
        Then the desired result holds using factorization
          := Or.inr ⟨b, c, this, q, factorization⟩
    By odd_dimension_from_quadratic_factors,
        ∃ μ : ℝ, μ is an eigenvalue of T, as desired
      := odd_dimension_from_quadratic_factors this ‹IsFiniteDimensional V›
        ‹Odd (dim V)› T
  Case F = ℂ
    Substituting ℂ for F
      := ‹F = ℂ›
    We claim that V ≠ {0}
      Suppose V = {0}
      By zero_space_basis, (fun _i : Fin 0 ↦ 0) is a basis of V
        := by rw [this]; exact zero_space_basis
      By dim_eq_length, dim V = 0
        := dim_eq_length (U := Set.univ) (v := fun _i : Fin 0 ↦ 0) this
      Choose k ∈ ℕ such that dim V = 2 ⋅ k + 1
        := ‹Odd (dim V)›
      Because dim V = 0, dim V ≠ 2 ⋅ k + 1, a contradiction
        := by omega
    By 5.19, ∃ μ : ℂ, μ is an eigenvalue of T, as desired
      := exists_eigenvalue ‹IsFiniteDimensional V› this T

end OddDimensionalOperators

end Corpus.Axler
