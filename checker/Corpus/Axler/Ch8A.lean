import Corpus.Axler.PolynomialFactors
import ArtaReader.Almanac.LeanLibrary.Int

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open Arta.Almanac.PolynomialFunctions (monic_divisor_monomial)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.

namespace PowerSubspaces

open Arta.Almanac.FiniteSums

Throughout, let V be a vector space over F.

section SubspaceCarriers

Throughout, let U ⊆ V, and suppose U is a subspace of V.

Theorem subspace_type_combination
  Let n ∈ ℕ and u : Fin n → U and a : Fin n → F.
  Then (∑ k, a k • u k).val = ∑ k, a k • (u k : V).
Proof
  Then (∑ k, a k • u k).val = ∑ k, a k • (u k : V)
    := sum_map (S := Finset.univ) (f := fun x : U ↦ (x : V))
      (g := fun k ↦ a k • u k) rfl (fun _ _ ↦ rfl)

Theorem subspace_type_basis
  Let n ∈ ℕ and u : Fin n → U.
  Suppose (fun k ↦ (u k : V)) is a basis of U.
  Then u is a basis of U.
Proof
  We claim that u is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • u k) = 0
    By subspace_type_combination, (∑ k, a k • (u k : V)) = 0
      := by rw [← subspace_type_combination (U := U) ‹Subspace U› u a]; exact congrArg (fun x : U ↦ (x : V)) this
    Because (fun k ↦ (u k : V)) is a basis of U, ∀ k, a k = 0
      := ‹IsBasis (fun k ↦ (u k : V)) U›.1 a this
  We claim that ∀ x, x ∈ span u
    Let x
    Because (fun k ↦ (u k : V)) is a basis of U, (x : V) ∈ span (fun k ↦ (u k : V))
      := by rw [‹IsBasis (fun k ↦ (u k : V)) U›.2]; exact x.property
    Choose a ∈ Fin n → F such that x = ∑ k, a k • (u k : V)
      := this
    By subspace_type_combination, x = (∑ k, a k • u k).val
      := by rw [subspace_type_combination (U := U) ‹Subspace U› u a]; exact ‹x = ∑ k, a k • (u k : V)›
    Then x = ∑ k, a k • u k
      := Subtype.ext this
    Then x ∈ span u
      := ⟨a, this⟩
  By Arta.Almanac.Sets.eq_univ_of_forall, span u = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Then u is a basis of U, as desired
    := ⟨‹LinIndep u›, this⟩

Theorem subspace_type_finite
  Suppose U is finite-dimensional.
  Then (Set.univ : Set U) is finite-dimensional.
Proof
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose u ∈ Fin n → V such that u is a basis of U
     := ‹∃ u : Fin n → V, IsBasis u U›
  By basis_vectors_mem, ∀ k, u k ∈ U
    := basis_vectors_mem (v := u) ‹IsBasis u U›
  Choose b ∈ Fin n → U such that ∀ k, b k = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ U› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k : V)) = u
    := funext ‹∀ k, b k = u k›
  We have (fun k ↦ (b k : V)) is a basis of U
    := by rw [this]; exact ‹IsBasis u U›
  By subspace_type_basis, b is a basis of U
    := subspace_type_basis (U := U) (u := b) ‹Subspace U› this
  Then (Set.univ : Set U) is finite-dimensional, as desired
    := ⟨n, b, this.2⟩

Theorem subspace_type_dimension
  Suppose U is finite-dimensional.
  Then dim (Set.univ : Set U) = dim U.
Proof
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose u ∈ Fin n → V such that u is a basis of U
     := ‹∃ u : Fin n → V, IsBasis u U›
  By basis_vectors_mem, ∀ k, u k ∈ U
    := basis_vectors_mem (v := u) ‹IsBasis u U›
  Choose b ∈ Fin n → U such that ∀ k, b k = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ U› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k : V)) = u
    := funext ‹∀ k, b k = u k›
  We have (fun k ↦ (b k : V)) is a basis of U
    := by rw [this]; exact ‹IsBasis u U›
  By subspace_type_basis, b is a basis of U
    := subspace_type_basis (U := U) (u := b) ‹Subspace U› this
  By dim_eq_length, dim (Set.univ : Set U) = n
    := dim_eq_length (U := Set.univ) (v := b) this
  By dim_eq_length, dim (Set.univ : Set U) = dim U, as desired
    := by rw [this]; exact (dim_eq_length (v := u) ‹IsBasis u U›).symm

Theorem subspace_type_basis_out
  Let n ∈ ℕ and u ∈ Fin n → U.
  Suppose u is a basis of U.
  Then (fun k ↦ (u k : V)) is a basis of U.
Proof
  Define v = fun k ↦ (u k : V)
  We claim that v is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • v k) = 0
    By subspace_type_combination, (∑ k, a k • u k).val = 0
      := by rw [subspace_type_combination (U := U) ‹Subspace U› u a]; exact this
    Then (∑ k, a k • u k) = 0
      := Subtype.ext this
    Because u is a basis of U, ∀ k, a k = 0, as desired
      := ‹IsBasis u (Set.univ : Set U)›.1 a this
  We claim that ∀ k, v k ∈ U
    Let k ∈ Fin n
    Then v k ∈ U, as desired
      := (u k).property
  By 2.6, span v ⊆ U
    := (span_smallest v).2.2 U ‹Subspace U› this
  We claim that U ⊆ span v
    Let x ∈ U
    Choose y : U such that y = x
      := ⟨⟨x, ‹x ∈ U›⟩, rfl⟩
    Because u is a basis of U, y ∈ span u
      := by rw [‹IsBasis u (Set.univ : Set U)›.2]; exact True.intro
    Choose a ∈ Fin n → F such that y = ∑ k, a k • u k
      := this
    By subspace_type_combination, x = ∑ k, a k • v k
      := by rw [← ‹y = x›, this]; exact subspace_type_combination (U := U) ‹Subspace U› u a
    Thus x ∈ span v, as desired
      := ⟨a, this⟩
  Then span v = U
    := Arta.Almanac.Sets.subset_antisymm ‹span v ⊆ U› this
  Thus v is a basis of U, as desired
    := ⟨‹LinIndep v›, this⟩

Theorem subspace_type_nonzero
  Suppose U ≠ {0}.
  Then (Set.univ : Set U) ≠ {0}.
Proof
  Suppose (Set.univ : Set U) = {0}
  We claim that ∀ v ∈ U, v = 0
    Let v ∈ U
    Choose u : U such that u = v
      := ⟨⟨v, ‹v ∈ U›⟩, rfl⟩
    We have u ∈ (Set.univ : Set U)
      := True.intro
    Then u = 0
      := by rw [‹(Set.univ : Set U) = {0}›] at this; exact this
    Thus v = 0, as desired
      := by rw [← ‹u = v›]; exact congrArg Subtype.val this
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  Then U = {0}
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨this, ‹∀ v ∈ U, v = 0›⟩
  This is a contradiction

Theorem subspace_type_sub
  Let u, v : U.
  Then (u - v).val = u - v.
Proof
  We have u - v = u + -v
    := rfl
  By 1.32, -v = (-1) • v
    := (neg_one_smul v).symm
  By 1.32, (-1) • (v : V) = -v
    := neg_one_smul (v : V)
  Thus (u - v).val = u - v, as desired
    := by rw [‹u - v = u + -v›, ‹-v = (-1) • v›]; exact congrArg (fun w : V ↦ (u : V) + w) this

end SubspaceCarriers

end PowerSubspaces

section PowerCalculations

Throughout, let V be a vector space over F.

Theorem opPower_zero_apply
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then (T ^ 0) v = v.
Proof
  Then (T ^ 0) v = v, as desired
    := rfl

Theorem opPower_succ_apply
  Let T be a linear map from V to V.
  Let k ∈ ℕ and v ∈ V.
  Then (T ^ (k + 1)) v = T ((T ^ k) v).
Proof
  By opPower_successor and operator_composition_apply, (T ^ (k + 1)) v = T ((T ^ k) v), as desired
    := by rw [opPower_successor, operator_composition_apply]

Theorem opPower_add_apply
  Let T be a linear map from V to V.
  Let m, n ∈ ℕ and v ∈ V.
  Then (T ^ (m + n)) v = (T ^ m) ((T ^ n) v).
Proof
  We use induction on m
  Case zero
    Then (T ^ (0 + n)) v = (T ^ 0) ((T ^ n) v), as desired
      := by rw [Nat.zero_add, opPower_zero_apply]
  Case succ m
    By the induction hypothesis, (T ^ (m + n)) v = (T ^ m) ((T ^ n) v)
      := ih
    Then (T ^ (m + 1 + n)) v = (T ^ (m + 1)) ((T ^ n) v), as desired
      := by rw [Nat.add_right_comm m 1 n, opPower_succ_apply, this, opPower_succ_apply]

Theorem operator_shift_zero
  Let T be a linear map from V to V.
  Then T - 0 • I = T.
Proof
  We have T - 0 • I = T + -(0 • I)
    := rfl
  By 1.30 and 1.31, T - 0 • I = T, as desired
    := by rw [this, zero_smul, ← neg_one_smul, smul_zero, VectorSpace.additive_identity]

Theorem opPower_apply_commute
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v ∈ V.
  Then (T ^ n) (T v) = T ((T ^ n) v).
Proof
  By opPower_add_apply, (T ^ (n + 1)) v = (T ^ n) ((T ^ 1) v)
    := opPower_add_apply T n 1 v
  By opPower_succ_apply and opPower_zero_apply, (T ^ n) (T v) = T ((T ^ n) v), as desired
    := by simp only [opPower_succ_apply, opPower_zero_apply] at this; exact this.symm

Theorem operator_neg_apply
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then (-T) v = -(T v).
Proof
  By 1.32 and map_smul_apply, (-T) v = -(T v), as desired
    := by rw [← neg_one_smul T, map_smul_apply, neg_one_smul]

Theorem operator_sub_apply
  Let S and T be linear maps from V to V.
  Let v ∈ V.
  Then (S - T) v = S v - T v.
Proof
  We have S - T = S + -T
    := rfl
  By map_add_apply and operator_neg_apply, (S - T) v = S v - T v, as desired
    := by rw [this, map_add_apply, operator_neg_apply]; exact rfl

Theorem operator_shift_apply
  Let T be a linear map from V to V.
  Let μ ∈ F and v ∈ V.
  Then (T - μ • I (V := V)) v = T v - μ • v.
Proof
  By operator_sub_apply and map_smul_apply, (T - μ • I (V := V)) v = T v - μ • v, as desired
    := by rw [operator_sub_apply, map_smul_apply, map_id_spec]

Theorem scalar_zero_of_smul_zero
  Let a ∈ F and v ∈ V.
  Suppose a • v = 0.
  Suppose v ≠ 0.
  Then a = 0.
Proof
  Suppose not
  By ScalarField.multiplicative_inverse, a⁻¹ ⋅ a = 1
    := by rw [ScalarField.multiplicative_commutativity]; exact ScalarField.multiplicative_inverse a ‹a ≠ 0›
  Then v = 0
    := by rw [← VectorSpace.multiplicative_identity (F := F) v, ← this,
      VectorSpace.scalar_associativity, ‹a • v = 0›, smul_zero]
  This is a contradiction

Theorem opPower_eigen_apply
  Let T be a linear map from V to V.
  Let v ∈ V and μ ∈ F.
  Suppose T v = μ • v.
  Let k ∈ ℕ.
  Then (T ^ k) v = μ ^ k • v.
Proof
  We use induction on k
  Case zero
    By opPower_zero_apply and Arta.Almanac.RealOrComplex.scalar_nat_power_zero, (T ^ 0) v = μ ^ 0 • v, as desired
      := by rw [opPower_zero_apply, Arta.Almanac.RealOrComplex.scalar_nat_power_zero, VectorSpace.multiplicative_identity]
  Case succ k
    By the induction hypothesis, (T ^ k) v = μ ^ k • v
      := ih
    By opPower_succ_apply and Arta.Almanac.RealOrComplex.scalar_nat_power_successor, (T ^ (k + 1)) v = μ ^ (k + 1) • v, as desired
      := by rw [opPower_succ_apply, this, LinearMap.homogeneity, ‹T v = μ • v›,
        ← VectorSpace.scalar_associativity, Arta.Almanac.RealOrComplex.scalar_nat_power_successor]

Theorem shifted_power_restriction
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let μ ∈ F and n ∈ ℕ and u : U.
  Then (((T|_U) - μ • I (V := U)) ^ n) u =
    ((T - μ • I (V := V)) ^ n) u.
Proof
  We use induction on n
  Case zero
    By opPower_zero_apply,
        (((T|_U) - μ • I (V := U)) ^ 0) u =
          ((T - μ • I (V := V)) ^ 0) u, as desired
      := by rw [opPower_zero_apply, opPower_zero_apply]
  Case succ n
    Define w = (((T|_U) - μ • I (V := U)) ^ n) u
    By restrictOp, (T|_U) w = T w
      := restrictOp_spec (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T› w
    By operator_shift_apply and PowerSubspaces.subspace_type_sub,
        ((T|_U) - μ • I (V := U)) w = T w - μ • w
      := by rw [operator_shift_apply,
          show ∀ a b : U,
            (a - b : U) = (a : V) - (b : V) from
            PowerSubspaces.subspace_type_sub (U := U) ‹Subspace U›,
          this]; exact rfl
    By opPower_succ_apply, operator_shift_apply and the induction hypothesis,
        (((T|_U) - μ • I (V := U)) ^ (n + 1)) u =
          ((T - μ • I (V := V)) ^ (n + 1)) u, as desired
      := by rw [opPower_succ_apply, this, opPower_succ_apply, operator_shift_apply, ih]

Theorem power_restriction
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let n ∈ ℕ and u : U.
  Then ((T|_U) ^ n) u = (T ^ n) u.
Proof
  By shifted_power_restriction,
      (((T|_U) - (0 : F) • I (V := U)) ^ n) u =
        ((T - (0 : F) • I (V := V)) ^ n) u
    := shifted_power_restriction ‹Subspace U› ‹invariant_subspace U T› 0 n u
  By operator_shift_zero, ((T|_U) ^ n) u = (T ^ n) u, as desired
    := by rw [operator_shift_zero, operator_shift_zero] at this; exact this

end PowerCalculations

namespace ShiftPolynomials

open Arta.Almanac.FiniteSums

@[junk_condition]
Theorem power_polynomial
  Let p ∈ F → F.
  Suppose p is a polynomial.
  Let n ∈ ℕ.
  Then (fun z ↦ p z ^ n) is a polynomial.
Proof
  Then (fun z ↦ p z ^ n) is a polynomial
    := Arta.Almanac.PolynomialFunctions.power_polynomial ‹PolynomialFunction p› n

@[junk_condition]
Theorem shifted_power_polynomial
  Let μ ∈ F and n ∈ ℕ.
  Then (fun z : F ↦ (z - μ) ^ n) is a polynomial.
Proof
  By linear_factor_polynomial, (fun z : F ↦ z - μ) is a polynomial
    := linear_factor_polynomial μ
  By power_polynomial, (fun z : F ↦ (z - μ) ^ n) is a polynomial, as desired
    := power_polynomial this n

Throughout, let V be a vector space over F.

Theorem constant_apply
  Let T be a linear map from V to V.
  Let c ∈ F.
  Then (fun _ : F ↦ c)(T) = c • I.
Proof
  Define a = fun _ : Fin 1 ↦ c
  We claim that ∀ z : F, c = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    By Arta.Almanac.FiniteSums.sum_one and scalar_nat_power_zero, c = ∑ i, a i ⋅ z ^ i.val, as desired
      := by rw [sum_one]; exact (show c = c ⋅ z ^ 0 from by rw [scalar_nat_power_zero]; ring)
  By constant_polynomial, (fun _ : F ↦ c) is a polynomial
    := constant_polynomial c
  By polynomialEvaluation_spec, (fun _ : F ↦ c)(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec (fun _ : F ↦ c) T) this 0 a ‹∀ z : F, c = ∑ i, a i ⋅ z ^ i.val›
  By sum_one, (fun _ : F ↦ c)(T) = c • I, as desired
    := by rw [this, sum_one]; exact rfl

Theorem linear_factor_apply
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then (fun z : F ↦ z - μ)(T) = T - μ • I.
Proof
  Define a = (![-μ, 1] : Fin 2 → F)
  We claim that ∀ z : F, z - μ = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    By Arta.Almanac.FiniteSums.sum_two, scalar_nat_power_zero and scalar_nat_power_successor, z - μ = ∑ i, a i ⋅ z ^ i.val, as desired
      := by rw [sum_two]; exact (show z - μ = (-μ) ⋅ z ^ 0 + 1 ⋅ z ^ 1 from by rw [scalar_nat_power_successor, scalar_nat_power_zero]; ring)
  By linear_factor_polynomial, (fun z : F ↦ z - μ) is a polynomial
    := linear_factor_polynomial μ
  By polynomialEvaluation_spec, (fun z : F ↦ z - μ)(T) = ∑ i, a i • T ^ i.val
    := (polynomialEvaluation_spec (fun z : F ↦ z - μ) T) this 1 a ‹∀ z : F, z - μ = ∑ i, a i ⋅ z ^ i.val›
  By sum_two, (fun z : F ↦ z - μ)(T) = (-μ) • T ^ 0 + (1 : F) • T ^ 1
    := by rw [this, sum_two]; exact rfl
  We claim that ∀ v : V, (fun z : F ↦ z - μ)(T) v = (T - μ • I (V := V)) v
    Let v ∈ V
    By map_add_apply, map_smul_apply, opPower_zero_apply and opPower_succ_apply,
        (fun z : F ↦ z - μ)(T) v = (-μ) • v + T v
      := by rw [‹(fun z : F ↦ z - μ)(T) = (-μ) • T ^ 0 + (1 : F) • T ^ 1›,
        map_add_apply, map_smul_apply, map_smul_apply, opPower_succ_apply, opPower_zero_apply,
        VectorSpace.multiplicative_identity]
    By scalar_neg_smul, (-μ) • v = -(μ • v)
      := scalar_neg_smul μ v
    By operator_shift_apply, (fun z : F ↦ z - μ)(T) v = (T - μ • I (V := V)) v, as desired
      := by rw [‹(fun z : F ↦ z - μ)(T) v = (-μ) • v + T v›, this,
        operator_shift_apply, VectorSpace.commutativity]; exact rfl
  By linear_map_ext, (fun z : F ↦ z - μ)(T) = T - μ • I, as desired
    := linear_map_ext this

Theorem power_apply
  Let T be a linear map from V to V.
  Let p ∈ F → F.
  Suppose p is a polynomial.
  Let n ∈ ℕ.
  Then (fun z ↦ p z ^ n)(T) = (p(T)) ^ n.
Proof
  We use induction on n
  Case zero
    We have (fun z ↦ p z ^ 0) = (fun _ : F ↦ 1) using scalar_nat_power_zero
      := funext (fun z ↦ scalar_nat_power_zero (p z))
    By power_polynomial, (fun z ↦ p z ^ 0) is a polynomial
      := power_polynomial ‹PolynomialFunction p› 0
    By constant_polynomial, (fun _ : F ↦ 1) is a polynomial
      := constant_polynomial 1
    We have (fun z ↦ p z ^ 0)(T) = (fun _ : F ↦ 1)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction (fun z ↦ p z ^ 0)› this
        ‹(fun z ↦ p z ^ 0) = (fun _ : F ↦ 1)›
    By constant_apply, (fun z ↦ p z ^ 0)(T) = I
      := by rw [this, constant_apply T 1]; exact VectorSpace.multiplicative_identity I
    Then (fun z ↦ p z ^ 0)(T) = (p(T)) ^ 0, as desired
      := this
  Case succ n
    By power_polynomial, (fun z ↦ p z ^ n) is a polynomial
      := power_polynomial ‹PolynomialFunction p› n
    By 5.17,
        ((fun z ↦ p z ^ n) ⋅ p)(T) = ((fun z ↦ p z ^ n)(T)) ⋅ (p(T))
      := (polyApply_mul T this ‹PolynomialFunction p›).1
    By the induction hypothesis, ((fun z ↦ p z ^ n) ⋅ p)(T) = (p(T)) ^ (n + 1)
      := by rw [ih] at this; exact this
    We have (fun z ↦ p z ^ (n + 1)) = (fun z ↦ p z ^ n) ⋅ p using scalar_nat_power_successor
      := funext (fun z ↦ scalar_nat_power_successor (p z) n)
    By power_polynomial, (fun z ↦ p z ^ (n + 1)) is a polynomial
      := power_polynomial ‹PolynomialFunction p› (n + 1)
    By polynomial_product_polynomial, ((fun z ↦ p z ^ n) ⋅ p) is a polynomial
      := polynomial_product_polynomial ‹PolynomialFunction (fun z ↦ p z ^ n)› ‹PolynomialFunction p›
    We have (fun z ↦ p z ^ (n + 1))(T) = ((fun z ↦ p z ^ n) ⋅ p)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction (fun z ↦ p z ^ (n + 1))› this
        ‹(fun z ↦ p z ^ (n + 1)) = (fun z ↦ p z ^ n) ⋅ p›
    Then (fun z ↦ p z ^ (n + 1))(T) = (p(T)) ^ (n + 1), as desired
      := this.trans ‹((fun z ↦ p z ^ n) ⋅ p)(T) = (p(T)) ^ (n + 1)›

Theorem shifted_power_apply
  Let T be a linear map from V to V.
  Let μ ∈ F and n ∈ ℕ.
  Then (fun z : F ↦ (z - μ) ^ n)(T) = (T - μ • I (V := V)) ^ n.
Proof
  By linear_factor_polynomial, (fun z : F ↦ z - μ) is a polynomial
    := linear_factor_polynomial μ
  By power_apply,
      (fun z : F ↦ (z - μ) ^ n)(T) = ((fun z : F ↦ z - μ)(T)) ^ n
    := power_apply T this n
  By linear_factor_apply, (fun z : F ↦ (z - μ) ^ n)(T) = (T - μ • I (V := V)) ^ n, as desired
    := by rw [this, linear_factor_apply]

Theorem commute
  Let T be a linear map from V to V.
  Let α, μ ∈ F and m, n ∈ ℕ and v ∈ V.
  Then ((T - α • I (V := V)) ^ m) (((T - μ • I (V := V)) ^ n) v) =
    ((T - μ • I (V := V)) ^ n) (((T - α • I (V := V)) ^ m) v).
Proof
  By linear_factor_polynomial, (fun z : F ↦ z - α) is a polynomial
    := linear_factor_polynomial α
  By this and power_polynomial,
      (fun z : F ↦ (z - α) ^ m) is a polynomial
    := power_polynomial this m
  By linear_factor_polynomial, (fun z : F ↦ z - μ) is a polynomial
    := linear_factor_polynomial μ
  By this and power_polynomial,
      (fun z : F ↦ (z - μ) ^ n) is a polynomial
    := power_polynomial this n
  By 5.17,
      ((fun z : F ↦ (z - α) ^ m)(T)) ⋅ ((fun z : F ↦ (z - μ) ^ n)(T)) =
        ((fun z : F ↦ (z - μ) ^ n)(T)) ⋅ ((fun z : F ↦ (z - α) ^ m)(T))
    := (polyApply_mul T ‹PolynomialFunction (fun z : F ↦ (z - α) ^ m)› this).2
  By shifted_power_apply,
      ((T - α • I (V := V)) ^ m) ⋅ ((T - μ • I (V := V)) ^ n) =
        ((T - μ • I (V := V)) ^ n) ⋅ ((T - α • I (V := V)) ^ m)
    := by rw [shifted_power_apply, shifted_power_apply] at this; exact this
  By operator_composition_apply,
      ((T - α • I (V := V)) ^ m) (((T - μ • I (V := V)) ^ n) v) =
        ((T - μ • I (V := V)) ^ n) (((T - α • I (V := V)) ^ m) v), as desired
    := by rw [← operator_composition_apply, this, operator_composition_apply]

Theorem zero_shift_power
  Let n ∈ ℕ.
  Then (fun z : F ↦ (z - 0) ^ n) = (fun z : F ↦ z ^ n).
Proof
  We claim that ∀ z : F, (z - 0) ^ n = z ^ n
    Let z ∈ F
    We have z - 0 = z
      := by ring
    Then (z - 0) ^ n = z ^ n, as desired
      := congrArg (fun a : F ↦ a ^ n) this
  Then (fun z : F ↦ (z - 0) ^ n) = (fun z : F ↦ z ^ n), as desired
    := funext this

@[junk_condition]
Theorem monomial_polynomial
  Let n ∈ ℕ.
  Then (fun z : F ↦ z ^ n) is a polynomial.
Proof
  Then (fun z : F ↦ z ^ n) is a polynomial
    := Arta.Almanac.PolynomialFunctions.monomial_polynomial n

Theorem monomial_apply
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Then (fun z : F ↦ z ^ n)(T) = T ^ n.
Proof
  By zero_shift_power, (fun z : F ↦ (z - 0) ^ n) = (fun z : F ↦ z ^ n)
    := zero_shift_power n
  By shifted_power_polynomial, (fun z : F ↦ (z - 0) ^ n) is a polynomial
    := shifted_power_polynomial 0 n
  By monomial_polynomial, (fun z : F ↦ z ^ n) is a polynomial
    := monomial_polynomial n
  We have (fun z : F ↦ (z - 0) ^ n)(T) = (fun z : F ↦ z ^ n)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction (fun z : F ↦ (z - 0) ^ n)› this
      ‹(fun z : F ↦ (z - 0) ^ n) = (fun z : F ↦ z ^ n)›
  By shifted_power_apply and operator_shift_zero,
      (fun z : F ↦ z ^ n)(T) = T ^ n, as desired
    := by rw [← this, shifted_power_apply, operator_shift_zero]

end ShiftPolynomials

namespace PowerSubspaces

open Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets

Throughout, let V be a vector space over F.

Theorem independent_nonzero
  Let n ∈ ℕ and v ∈ Fin n → V.
  Suppose v is linearly independent.
  Let k ∈ Fin n.
  Then v k ≠ 0.
Proof
  Suppose v k = 0
  By 2.6, (span (before v k)) is a subspace of V
    := (span_smallest (before v k)).1
  By this and 1.34, 0 ∈ span (before v k)
    := ((subspace_iff (span (before v k))).mp this).1
  Then v k ∈ span (before v k)
    := by rw [‹v k = 0›]; exact this
  By independent_not_mem_before, v k ∉ span (before v k), a contradiction
    := independent_not_mem_before (k := k) ‹LinIndep v›

Theorem append_basis
  Suppose V is finite-dimensional.
  Let U, W ⊆ V.
  Suppose U is a subspace of V and W is a subspace of V.
  Suppose sum_space ![U, W] = Set.univ.
  Suppose ![U, W] is a direct sum.
  Let m, n ∈ ℕ and u ∈ Fin m → V and w ∈ Fin n → V.
  Suppose u is a basis of U and w is a basis of W.
  Then (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V.
Proof
  Define v = the list u 0, …, u (m - 1), w 0, …, w (n - 1)
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  We claim that ∀ k : Fin m, u k ∈ span v
    Let k ∈ Fin m
    By 2.6 and append_left, u k ∈ span v, as desired
      := by rw [← append_left u w k]; exact (span_smallest v).2.1 (Fin.castAdd n k)
  By 2.6, U ⊆ span v
    := by rw [← ‹IsBasis u U›.2]; exact (span_smallest u).2.2 (span v) ‹Subspace (span v)› this
  We claim that ∀ k : Fin n, w k ∈ span v
    Let k ∈ Fin n
    By 2.6 and append_right, w k ∈ span v, as desired
      := by rw [← append_right u w k]; exact (span_smallest v).2.1 (Fin.natAdd m k)
  By 2.6, W ⊆ span v
    := by rw [← ‹IsBasis w W›.2]; exact (span_smallest w).2.2 (span v) ‹Subspace (span v)› this
  By forall_two, ∀ k : Fin 2, ![U, W] k ⊆ span v
    := (forall_two _).mpr ⟨‹U ⊆ span v›, this⟩
  By forall_two, ∀ k : Fin 2, (![U, W] k) is a subspace of V
    := (forall_two _).mpr ⟨‹Subspace U›, ‹Subspace W›⟩
  By 1.40, sum_space ![U, W] ⊆ span v
    := (sum_smallest this).2.2 (span v) ‹Subspace (span v)›
      ‹∀ k : Fin 2, ![U, W] k ⊆ span v›
  Then V ⊆ span v
    := by rw [← ‹sum_space ![U, W] = Set.univ›]; exact this
  Then span v = Set.univ
    := Arta.Almanac.Sets.subset_antisymm (fun _ _ ↦ True.intro) this
  By 3.94, dim (sum_space ![U, W]) = ∑ k : Fin 2, dim (![U, W] k)
    := (direct_sum_iff_dim ‹IsFiniteDimensional V›
      ‹∀ k : Fin 2, Subspace (![U, W] k)›).mp ‹direct_sum ![U, W]›
  By sum_two, dim V = dim U + dim W
    := by rw [‹sum_space ![U, W] = Set.univ›, sum_two] at this; exact this
  By dim_eq_length, dim V = m + n
    := by rw [this, dim_eq_length ‹IsBasis u U›, dim_eq_length ‹IsBasis w W›]
  By 2.42, v is a basis of V, as desired
    := isBasis_of_span ‹IsFiniteDimensional V› ‹span v = Set.univ› this.symm

end PowerSubspaces

section Powers

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.1 null_pow_mono (sequence of increasing null spaces)
  Let T be a linear map from V to V.
  Then null (T ^ 0) = {0} ∧ ∀ k : ℕ, null (T ^ k) ⊆ null (T ^ (k + 1)).
Proof
  We claim that null (T ^ 0) = {0}
    We have 0 ∈ null (T ^ 0)
      := opPower_zero_apply T 0
    We claim that ∀ v ∈ null (T ^ 0), v = 0
      Let v ∈ null (T ^ 0)
      Then v = 0, as desired
        := by rw [← opPower_zero_apply T v]; exact ‹v ∈ null (T ^ 0)›
    Then null (T ^ 0) = {0}, as desired
      := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨‹0 ∈ null (T ^ 0)›, this⟩
  We claim that ∀ k : ℕ, null (T ^ k) ⊆ null (T ^ (k + 1))
    Let k ∈ ℕ
    Let v ∈ null (T ^ k)
    Then (T ^ k) v = 0
      := ‹v ∈ null (T ^ k)›
    Hence (T ^ (k + 1)) v = 0
      := by rw [opPower_succ_apply, this, linear_map_zero]
    Thus v ∈ null (T ^ (k + 1)), as desired
      := this
  Then null (T ^ 0) = {0} ∧ ∀ k : ℕ, null (T ^ k) ⊆ null (T ^ (k + 1)), as desired
    := ⟨‹null (T ^ 0) = {0}›, this⟩

Theorem null_pow_subset_add
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Then ∀ k : ℕ, null (T ^ m) ⊆ null (T ^ (m + k)).
Proof
  Let k ∈ ℕ
  We use induction on k
  Case zero
    Then null (T ^ m) ⊆ null (T ^ (m + 0)), as desired
      := fun _ h ↦ h
  Case succ k
    By the induction hypothesis, null (T ^ m) ⊆ null (T ^ (m + k))
      := ih
    By 8.1, null (T ^ (m + k)) ⊆ null (T ^ (m + k + 1))
      := (null_pow_mono ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).2 (m + k)
    Let v ∈ null (T ^ m)
    Then v ∈ null (T ^ (m + k))
      := ‹null (T ^ m) ⊆ null (T ^ (m + k))› ‹v ∈ null (T ^ m)›
    Hence v ∈ null (T ^ (m + k + 1))
      := ‹null (T ^ (m + k)) ⊆ null (T ^ (m + k + 1))› this
    Thus v ∈ null (T ^ (m + (k + 1))), as desired
      := by rw [← Nat.add_assoc]; exact this

Theorem 8.2 null_pow_stable (equality in the sequence of null spaces)
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Suppose null (T ^ m) = null (T ^ (m + 1)).
  Then ∀ k : ℕ, null (T ^ m) = null (T ^ (m + k)).
Proof
  We claim that ∀ k : ℕ, null (T ^ (m + k)) = null (T ^ (m + k + 1))
    Let k ∈ ℕ
    By 8.1, null (T ^ (m + k)) ⊆ null (T ^ (m + k + 1))
      := (null_pow_mono ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).2 (m + k)
    We claim that null (T ^ (m + k + 1)) ⊆ null (T ^ (m + k))
      Let v ∈ null (T ^ (m + k + 1))
      Then (T ^ (m + 1)) ((T ^ k) v) = 0
        := by rw [← opPower_add_apply, Nat.add_right_comm m 1 k]; exact ‹v ∈ null (T ^ (m + k + 1))›
      Hence (T ^ k) v ∈ null (T ^ (m + 1))
        := this
      Hence (T ^ k) v ∈ null (T ^ m)
        := by rw [‹null (T ^ m) = null (T ^ (m + 1))›]; exact this
      Thus (T ^ (m + k)) v = 0
        := by rw [opPower_add_apply]; exact this
      Thus v ∈ null (T ^ (m + k)), as desired
        := this
    Then null (T ^ (m + k)) = null (T ^ (m + k + 1)), as desired
      := Arta.Almanac.Sets.subset_antisymm ‹null (T ^ (m + k)) ⊆ null (T ^ (m + k + 1))› this
  Let k ∈ ℕ
  We use induction on k
  Case zero
    Then null (T ^ m) = null (T ^ (m + 0)), as desired
      := rfl
  Case succ k
    By the induction hypothesis, null (T ^ m) = null (T ^ (m + k))
      := ih
    Hence null (T ^ m) = null (T ^ (m + (k + 1))), as desired
      := by rw [← Nat.add_assoc, this]; exact ‹∀ k : ℕ, null (T ^ (m + k)) = null (T ^ (m + k + 1))› k

Theorem dimension_strict_inclusion
  Let U, W ⊆ V.
  Suppose U is a subspace of V and W is a subspace of V.
  Suppose U ⊆ W.
  Suppose ¬ W ⊆ U.
  Then dim U < dim W.
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  Choose m ∈ ℕ such that ∃ u : Fin m → V, u is a basis of U using finite_basis
    := finite_basis this
  Choose u ∈ Fin m → V such that u is a basis of U
    := ‹∃ u : Fin m → V, IsBasis u U›
  By 2.25, W is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace W›
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w is a basis of W using finite_basis
    := finite_basis this
  Choose w ∈ Fin n → V such that w is a basis of W
    := ‹∃ w : Fin n → V, IsBasis w W›
  Choose x ∈ V such that ¬ (x ∈ W → x ∈ U)
    := Classical.not_forall.mp ‹¬ W ⊆ U›
  Then x ∈ W ∧ x ∉ U
    := Classical.not_imp.mp this
  Then x ∉ span u
    := by rw [‹IsBasis u U›.2]; exact ‹x ∈ W ∧ x ∉ U›.2
  By independent_snoc, (Fin.snoc u x) is linearly independent
    := independent_snoc ‹IsBasis u U›.1 this
  We claim that ∀ j, u j ∈ span w
    Let j ∈ Fin m
    By basis_vectors_mem, u j ∈ U
      := basis_vectors_mem ‹IsBasis u U› j
    Hence u j ∈ span w
      := by rw [‹IsBasis w W›.2]; exact ‹U ⊆ W› this
  Then x ∈ span w
    := by rw [‹IsBasis w W›.2]; exact ‹x ∈ W ∧ x ∉ U›.1
  By Arta.Almanac.FiniteSets.snoc_forall, ∀ j, Fin.snoc (α := fun _ ↦ V) u x j ∈ span w
    := Arta.Almanac.FiniteSets.snoc_forall ‹∀ j, u j ∈ span w› this
  By independent_length_le_span, m + 1 ≤ n
    := independent_length_le_span ‹LinIndep (Fin.snoc u x)› this
  By dim_eq_length, dim U = m
    := dim_eq_length ‹IsBasis u U›
  By dim_eq_length, dim W = n
    := dim_eq_length ‹IsBasis w W›
  Hence dim U < dim W, as desired
    := by omega

Theorem 8.3 null_pow_dim_stable (null spaces stop growing)
  Let T be a linear map from V to V.
  Then ∀ k : ℕ, null (T ^ (dim V)) =
    null (T ^ (dim V + k)).
Proof
  Define n = dim V
  By 8.2, it suffices to show that null (T ^ n) = null (T ^ (n + 1))
    := null_pow_stable ‹IsFiniteDimensional V› ‹V ≠ {0}›
  Suppose not
  We claim that ∀ k : ℕ, k ≤ n → ¬ null (T ^ (k + 1)) ⊆ null (T ^ k)
    Let k ≤ n
    Suppose null (T ^ (k + 1)) ⊆ null (T ^ k)
    By 8.1, null (T ^ k) ⊆ null (T ^ (k + 1))
      := (null_pow_mono ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).2 k
    Then null (T ^ k) = null (T ^ (k + 1))
      := Arta.Almanac.Sets.subset_antisymm this ‹null (T ^ (k + 1)) ⊆ null (T ^ k)›
    By 8.2, ∀ j : ℕ, null (T ^ k) = null (T ^ (k + j))
      := null_pow_stable ‹IsFiniteDimensional V› ‹V ≠ {0}› this
    We have k + (n - k) = n
      := Nat.add_sub_of_le ‹k ≤ n›
    Then null (T ^ k) = null (T ^ n)
      := by rw [← this]; exact ‹∀ j : ℕ, null (T ^ k) = null (T ^ (k + j))› (n - k)
    We have k + (n + 1 - k) = n + 1
      := by omega
    Then null (T ^ k) = null (T ^ (n + 1))
      := by rw [← this]; exact ‹∀ j : ℕ, null (T ^ k) = null (T ^ (k + j))› (n + 1 - k)
    Hence null (T ^ n) = null (T ^ (n + 1)), a contradiction
      := ‹null (T ^ k) = null (T ^ n)›.symm.trans this
  We claim that ∀ k : ℕ, k ≤ n → dim (null (T ^ k)) < dim (null (T ^ (k + 1)))
    Let k ≤ n
    By 3.13, (null (T ^ k)) is a subspace of V
      := null_subspace (T ^ k)
    By 3.13, (null (T ^ (k + 1))) is a subspace of V
      := null_subspace (T ^ (k + 1))
    We have ¬ null (T ^ (k + 1)) ⊆ null (T ^ k)
      := ‹∀ k : ℕ, k ≤ n → ¬ null (T ^ (k + 1)) ⊆ null (T ^ k)› k ‹k ≤ n›
    By 8.1, null (T ^ k) ⊆ null (T ^ (k + 1))
      := (null_pow_mono ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).2 k
    By dimension_strict_inclusion, dim (null (T ^ k)) < dim (null (T ^ (k + 1)))
      := dimension_strict_inclusion ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹Subspace (null (T ^ k))›
        ‹Subspace (null (T ^ (k + 1)))› this
        ‹¬ null (T ^ (k + 1)) ⊆ null (T ^ k)›
  We claim that ∀ k : ℕ, k ≤ n + 1 → k ≤ dim (null (T ^ k))
    Let k ∈ ℕ
    We use induction on k
    Case zero
      Suppose 0 ≤ n + 1
      Then 0 ≤ dim (null (T ^ 0)), as desired
        := Nat.zero_le _
    Case succ k
      Suppose k + 1 ≤ n + 1
      By the induction hypothesis, k ≤ dim (null (T ^ k))
        := ih (by omega)
      We have dim (null (T ^ k)) < dim (null (T ^ (k + 1)))
        := ‹∀ k : ℕ, k ≤ n → dim (null (T ^ k)) < dim (null (T ^ (k + 1)))› k (by omega)
      Hence k + 1 ≤ dim (null (T ^ (k + 1))), as desired
        := by omega
  Hence n + 1 ≤ dim (null (T ^ (n + 1)))
    := this (n + 1) (by omega)
  By 3.13, (null (T ^ (n + 1))) is a subspace of V
    := null_subspace (T ^ (n + 1))
  By this and 2.37, dim (null (T ^ (n + 1))) ≤ n, a contradiction
    := dim_le ‹IsFiniteDimensional V› this

Theorem 8.4 null_range_pow_direct_sum (V is the direct sum of null T to dim V and range T to dim V)
  Let T be a linear map from V to V.
  Then sum_space ![null (T ^ (dim V)),
    range (T ^ (dim V))] = Set.univ ∧
    ![null (T ^ (dim V)),
      range (T ^ (dim V))] is a direct sum.
Proof
  Define n = dim V
  Define U = null (T ^ n)
  Define W = range (T ^ n)
  By 3.13, U is a subspace of V
    := null_subspace (T ^ n)
  By 3.18, W is a subspace of V
    := range_subspace (T ^ n)
  We claim that ∀ v ∈ U ∩ W, v = 0
    Let v ∈ U ∩ W
    Then (T ^ n) v = 0
      := ‹v ∈ U ∩ W›.1
    Choose u ∈ V such that (T ^ n) u = v
      := ‹v ∈ U ∩ W›.2
    Applying (T ^ n) to both sides of the equation above gives
        (T ^ n) ((T ^ n) u) = (T ^ n) v
      := this
    Hence (T ^ (n + n)) u = 0
      := by rw [opPower_add_apply, this, ‹(T ^ n) v = 0›]
    By 8.3, null (T ^ n) = null (T ^ (n + n))
      := null_pow_dim_stable ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T n
    Hence u ∈ null (T ^ n)
      := by rw [this]; exact ‹(T ^ (n + n)) u = 0›
    Hence (T ^ n) u = 0
      := this
    Thus v = 0, as desired
      := ‹(T ^ n) u = v›.symm.trans this
  By linear_map_zero, (T ^ n) 0 = 0
    := linear_map_zero (T ^ n)
  Then 0 ∈ U ∩ W
    := ⟨this, 0, this⟩
  Then U ∩ W = {0}
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨this, ‹∀ v ∈ U ∩ W, v = 0›⟩
  By 1.46, ![U, W] is a direct sum
    := (direct_sum_two_iff ‹Subspace U› ‹Subspace W›).mpr this
  We have ∀ k : Fin 2, (![U, W] k) is a subspace of V
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹Subspace U›, ‹Subspace W›⟩
  By 3.94, dim (sum_space ![U, W]) = ∑ k, dim (![U, W] k)
    := (direct_sum_iff_dim ‹IsFiniteDimensional V› this).mp ‹direct_sum ![U, W]›
  Then dim (sum_space ![U, W]) = dim U + dim W
    := by rw [this]; exact Arta.Almanac.FiniteSums.sum_two _
  By 3.21, n = dim U + dim W
    := (fundamental_theorem ‹IsFiniteDimensional V› (T ^ n)).2
  Hence dim (sum_space ![U, W]) = dim V
    := ‹dim (sum_space ![U, W]) = dim U + dim W›.trans this.symm
  By 1.40, (sum_space ![U, W]) is a subspace of V
    := (sum_smallest ‹∀ k : Fin 2, Subspace (![U, W] k)›).1
  By 2.39, sum_space ![U, W] = Set.univ
    := eq_univ_of_dim_eq ‹IsFiniteDimensional V› this
      ‹dim (sum_space ![U, W]) = dim V›
  Thus sum_space ![U, W] = Set.univ ∧ ![U, W] is a direct sum, as desired
    := ⟨this, ‹direct_sum ![U, W]›⟩

Theorem dimension_positive
  0 < dim V.
Proof
  By 8.1, null ((I (V := V)) ^ 0) = {0}
    := (null_pow_mono ‹IsFiniteDimensional V›
      ‹V ≠ {0}› I).1
  By 3.13, ({0} : Set V) is a subspace of V
    := by rw [← this]; exact null_subspace (I ^ 0)
  We have V is a subspace of V
    := (subspace_iff Set.univ).mpr ⟨True.intro, fun _ _ _ _ ↦ True.intro, fun _ _ _ ↦ True.intro⟩
  We claim that ¬ V ⊆ {0}
    Suppose V ⊆ {0}
    Then V = {0}
      := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mpr ⟨True.intro, this⟩
    This is a contradiction
  By dimension_strict_inclusion, dim ({0} : Set V) < dim V
    := dimension_strict_inclusion ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹Subspace ({0} : Set V)› ‹Subspace V›
      (fun _ _ ↦ True.intro) this
  By dimension_zero, 0 < dim V, as desired
    := by rw [dimension_zero] at this; exact this

Theorem null_pow_subset_dimension
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Then null (T ^ m) ⊆ null (T ^ (dim V)).
Proof
  Let v ∈ null (T ^ m)
  By null_pow_subset_add, v ∈ null (T ^ (m + dim V))
    := null_pow_subset_add ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T m (dim V) ‹v ∈ null (T ^ m)›
  By 8.3, null (T ^ (dim V)) =
      null (T ^ (dim V + m))
    := null_pow_dim_stable ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T m
  Then v ∈ null (T ^ (dim V)), as desired
    := by rw [this, Nat.add_comm]; exact ‹v ∈ null (T ^ (m + dim V))›

Definition 8.8 generalized_eigenvector (generalized eigenvector)
  Let v ∈ V.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  v is a generalized eigenvector of T with eigenvalue μ iff
    v ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0.

Theorem generalized_eigenvector_iff (8.8 generalized eigenvectors and the dimension power)
  Let v ∈ V.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Suppose v ≠ 0.
  Then v is a generalized eigenvector of T with eigenvalue μ ↔
    ((T - μ • I (V := V)) ^ (dim V)) v = 0.
Proof
  First suppose v is a generalized eigenvector of T with eigenvalue μ
    Choose k ∈ ℕ such that 0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0
      := ‹generalized_eigenvector v T μ›.2
    By null_pow_subset_dimension, ((T - μ • I (V := V)) ^ (dim V)) v = 0, as desired
      := null_pow_subset_dimension ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (T - μ • I) k
        ‹0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0›.2
  Conversely, suppose ((T - μ • I (V := V)) ^ (dim V)) v = 0
    By dimension_positive, 0 < dim V
      := dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
    Then v is a generalized eigenvector of T with eigenvalue μ, as desired
      := ⟨‹v ≠ 0›, dim V, this,
        ‹((T - μ • I (V := V)) ^ (dim V)) v = 0›⟩

Theorem eigenvalue_of_generalized_eigenvector (8.8 a generalized eigenvector's value is an eigenvalue)
  Let v ∈ V.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Suppose v is a generalized eigenvector of T with eigenvalue μ.
  Then μ is an eigenvalue of T.
Proof
  Define S = T - μ • I (V := V)
  Choose m ∈ ℕ such that 0 < m ∧ (S ^ m) v = 0
    := ‹generalized_eigenvector v T μ›.2
  We claim that ¬ (S is injective)
    Suppose S is injective
    We claim that ∀ k : ℕ, (S ^ k) v = 0 → v = 0
      Let k ∈ ℕ
      We use induction on k
      Case zero
        Suppose (S ^ 0) v = 0
        Then v = 0, as desired
          := by rw [← opPower_zero_apply S v]; exact this
      Case succ k
        Suppose (S ^ (k + 1)) v = 0
        Then S ((S ^ k) v) = S 0
          := by rw [← opPower_succ_apply, this, linear_map_zero]
        Hence (S ^ k) v = 0
          := ‹Injective (S : V → V)› _ _ this
        By the induction hypothesis, v = 0, as desired
          := ih this
    Then v = 0
      := this m ‹0 < m ∧ (S ^ m) v = 0›.2
    Because v is a generalized eigenvector of T with eigenvalue μ, v ≠ 0, a contradiction
      := ‹generalized_eigenvector v T μ›.1
  By 5.7, μ is an eigenvalue of T, as desired
    := (eigenvalue_conditions ‹IsFiniteDimensional V› T μ).1.mpr this

Theorem generalized_eigenvector_restriction
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Let u : U and μ ∈ F.
  Suppose u is a generalized eigenvector of (T|_U) with eigenvalue μ.
  Then (u : V) is a generalized eigenvector of T with eigenvalue μ.
Proof
  We claim that (u : V) ≠ 0
    Suppose (u : V) = 0
    Then u = 0
      := Subtype.ext this
    Because u is a generalized eigenvector of (T|_U) with eigenvalue μ, u ≠ 0, a contradiction
      := ‹generalized_eigenvector u (T|_U) μ›.1
  Choose k ∈ ℕ such that 0 < k ∧ (((T|_U) - μ • I (V := U)) ^ k) u = 0
    := ‹generalized_eigenvector u (T|_U) μ›.2
  We have ((((T|_U) - μ • I (V := U)) ^ k) u : V) = 0
    := congrArg Subtype.val this.2
  By shifted_power_restriction, ((T - μ • I (V := V)) ^ k) u = 0
    := by rw [← shifted_power_restriction ‹Subspace U› ‹invariant_subspace U T› μ k u]; exact this
  Then (u : V) is a generalized eigenvector of T with eigenvalue μ, as desired
    := ⟨‹(u : V) ≠ 0›, k,
      ‹0 < k ∧ (((T|_U) - μ • I (V := U)) ^ k) u = 0›.1, this⟩

Theorem one_dimensional_generalized_basis
  Let T be a linear map from V to V.
  Suppose dim V = 1.
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧
    ∀ k, ∃ μ : F, (v k) is a generalized eigenvector of T with eigenvalue μ.
Proof
  By 2.31, choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := this
  By dim_eq_length, dim V = n
    := dim_eq_length ‹IsBasis v Set.univ›
  Then n = 1
    := by omega
  Substituting 1 for n
    := this
  By PowerSubspaces.independent_nonzero, v 0 ≠ 0
    := PowerSubspaces.independent_nonzero ‹IsBasis v Set.univ›.1 0
  We have T (v 0) ∈ span v
    := by rw [‹IsBasis v Set.univ›.2]; exact True.intro
  Choose a ∈ Fin 1 → F such that T (v 0) = ∑ k, a k • v k
    := this
  By Arta.Almanac.FiniteSums.sum_one, T (v 0) = a 0 • v 0
    := by rw [Arta.Almanac.FiniteSums.sum_one] at this; exact this
  By operator_shift_apply, (T - a 0 • I (V := V)) (v 0) = 0
    := by rw [operator_shift_apply, this]; exact (sub_eq_zero _ _).mpr rfl
  By opPower_succ_apply and opPower_zero_apply, ((T - a 0 • I (V := V)) ^ 1) (v 0) = 0
    := by rw [opPower_succ_apply, opPower_zero_apply, this]
  Then (v 0) is a generalized eigenvector of T with eigenvalue (a 0)
    := ⟨‹v 0 ≠ 0›, 1, by omega, this⟩
  We claim that ∀ k, ∃ μ : F, (v k) is a generalized eigenvector of T with eigenvalue μ
    Let k ∈ Fin 1
    We have k = 0
      := Fin.ext (by omega)
    Then (v k) is a generalized eigenvector of T with eigenvalue (a 0)
      := by rw [this]; exact ‹generalized_eigenvector (v 0) T (a 0)›
    Then ∃ μ : F, (v k) is a generalized eigenvector of T with eigenvalue μ, as desired
      := ⟨a 0, this⟩
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧
      ∀ k, ∃ μ : F, (v k) is a generalized eigenvector of T with eigenvalue μ
    := ⟨1, v, ‹IsBasis v Set.univ›, this⟩


end Powers

section ComplexPowers

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.9 exists_generalized_eigenbasis (a basis of generalized eigenvectors)
  Let T be a linear map from W to W.
  Then ∃ n : ℕ, ∃ v : Fin n → W, v is a basis of W ∧
    ∀ k, ∃ μ : ℂ, (v k) is a generalized eigenvector of T with eigenvalue μ.
Proof
  We use strong induction on dim W, for every W
  By dimension_positive, 0 < n
    := by rw [← ‹dim W = n›]; exact
      dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 5.19, choose μ ∈ ℂ such that μ is an eigenvalue of T
    := exists_eigenvalue ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T
  Define A = T - μ • I (F := ℂ) (V := W)
  Define N = null (A ^ n)
  Define R = range (A ^ n)
  By 3.13, N is a subspace of W
    := null_subspace (A ^ n)
  By 3.18, R is a subspace of W
    := range_subspace (A ^ n)
  By 8.4, sum_space ![N, R] = Set.univ ∧ ![N, R] is a direct sum
    := by
      simp only [N, R]
      rw [← ‹dim W = n›]
      exact null_range_pow_direct_sum ‹IsFiniteDimensional W› ‹W ≠ {0}› A
  We claim that N = Set.univ → ∃ m : ℕ, ∃ v : Fin m → W,
      v is a basis of W ∧ ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
    Suppose N = Set.univ
    By 2.31, choose m ∈ ℕ such that ∃ v : Fin m → W, v is a basis of W
      := exists_basis ‹IsFiniteDimensional W›
    Choose v ∈ Fin m → W such that v is a basis of W
      := this
    We claim that ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
      Let k ∈ Fin m
      By PowerSubspaces.independent_nonzero, v k ≠ 0
        := PowerSubspaces.independent_nonzero ‹IsBasis v Set.univ›.1 k
      We have v k ∈ N
        := by rw [‹N = Set.univ›]; exact True.intro
      Then (v k) is a generalized eigenvector of T with eigenvalue μ
        := ⟨‹v k ≠ 0›, n, ‹0 < n›, this⟩
      Then ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν, as desired
        := ⟨μ, this⟩
    Then ∃ m : ℕ, ∃ v : Fin m → W, v is a basis of W ∧
        ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
      := ⟨m, v, ‹IsBasis v Set.univ›, this⟩
  If N = Set.univ, then ∃ m : ℕ, ∃ v : Fin m → W, v is a basis of W ∧
      ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
    := ‹N = Set.univ → ∃ m : ℕ, ∃ v : Fin m → W,
      IsBasis v Set.univ ∧ ∀ k, ∃ ν : ℂ, generalized_eigenvector (v k) T ν› this
  Now suppose N ≠ Set.univ
    := by inspection
    We claim that R ≠ {0}
      Suppose R = {0}
      We claim that ∀ w : W, w ∈ N
        Let w ∈ W
        We have (A ^ n) w ∈ R
          := ⟨w, rfl⟩
        Then (A ^ n) w = 0
          := by rw [‹R = {0}›] at this; exact this
        Then w ∈ N, as desired
          := this
      Then N = Set.univ
        := Arta.Almanac.Sets.eq_univ_of_forall this
      This is a contradiction
    Choose w ∈ W such that w ≠ 0 ∧ T w = μ • w
      := ‹eigenvalue μ T›
    By operator_shift_apply, A w = 0
      := by
        rw (transparency := .default) [operator_shift_apply (F := ℂ), ‹w ≠ 0 ∧ T w = μ • w›.2]
        exact (sub_eq_zero _ _).mpr rfl
    By opPower_succ_apply and opPower_zero_apply, (A ^ 1) w = 0
      := by rw [opPower_succ_apply, opPower_zero_apply, this]
    By null_pow_subset_dimension, w ∈ N
      := by
        simp only [N]
        rw [← ‹dim W = n›]
        exact null_pow_subset_dimension ‹IsFiniteDimensional W› ‹W ≠ {0}› A 1 this
    We claim that N ≠ {0}
      Suppose N = {0}
      Then w ∈ ({0} : Set W)
        := by rw [← this]; exact ‹w ∈ N›
      Hence w = 0
        := this
      This is a contradiction
    By 2.25, N is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional W› ‹Subspace N›
    By 2.25, R is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional W› ‹Subspace R›
    By PowerSubspaces.subspace_type_finite, (Set.univ : Set N) is finite-dimensional
      := PowerSubspaces.subspace_type_finite (U := N) ‹Subspace N› ‹IsFiniteDimensional N›
    By PowerSubspaces.subspace_type_nonzero, (Set.univ : Set N) ≠ {0}
      := PowerSubspaces.subspace_type_nonzero (U := N) ‹Subspace N› ‹N ≠ {0}›
    By dimension_positive and PowerSubspaces.subspace_type_dimension, 0 < dim N
      := by
        rw [← PowerSubspaces.subspace_type_dimension (U := N) ‹Subspace N› ‹IsFiniteDimensional N›]
        exact dimension_positive ‹IsFiniteDimensional (Set.univ : Set N)› this
    By 3.21, dim W = dim N + dim R
      := (fundamental_theorem ‹IsFiniteDimensional W› (A ^ n)).2
    Then dim R < n
      := by omega
    By linear_factor_polynomial, (fun z : ℂ ↦ z - μ) is a polynomial
      := linear_factor_polynomial μ
    By this and ShiftPolynomials.power_polynomial,
        (fun z : ℂ ↦ (z - μ) ^ n) is a polynomial
      := ShiftPolynomials.power_polynomial this n
    By 5.18, (range ((fun z : ℂ ↦ (z - μ) ^ n)(T))) is invariant under T
      := (null_range_invariant T this).2
    By ShiftPolynomials.shifted_power_apply, R is invariant under T
      := by
        rw (transparency := .default) [ShiftPolynomials.shifted_power_apply (F := ℂ)] at this
        exact this
    Define S = (T|_R)
    By PowerSubspaces.subspace_type_finite, (Set.univ : Set R) is finite-dimensional
      := PowerSubspaces.subspace_type_finite (U := R) ‹Subspace R› ‹IsFiniteDimensional R›
    By PowerSubspaces.subspace_type_nonzero, (Set.univ : Set R) ≠ {0}
      := PowerSubspaces.subspace_type_nonzero (U := R) ‹Subspace R› ‹R ≠ {0}›
    By PowerSubspaces.subspace_type_dimension,
        dim (Set.univ : Set R) = dim R
      := PowerSubspaces.subspace_type_dimension (U := R) ‹Subspace R› ‹IsFiniteDimensional R›
    By the induction hypothesis, choose r ∈ ℕ such that ∃ b : Fin r → R,
        b is a basis of R ∧ ∀ k, ∃ ν : ℂ, (b k) is a generalized eigenvector of S with eigenvalue ν
      := ih (dim R) ‹dim R < n›
        ‹IsFiniteDimensional (Set.univ : Set R)›
        ‹(Set.univ : Set R) ≠ {0}› S this
    Choose b ∈ Fin r → R such that
        b is a basis of R ∧ ∀ k, ∃ ν : ℂ, (b k) is a generalized eigenvector of S with eigenvalue ν
      := this
    Define v = fun k ↦ (b k : W)
    By PowerSubspaces.subspace_type_basis_out, v is a basis of R
      := PowerSubspaces.subspace_type_basis_out (U := R) ‹Subspace R›
        ‹IsBasis b R ∧ ∀ k, ∃ ν : ℂ, generalized_eigenvector (b k) S ν›.1
    We claim that ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
      Let k ∈ Fin r
      Choose ν ∈ ℂ such that (b k) is a generalized eigenvector of S with eigenvalue ν
        := ‹IsBasis b R ∧ ∀ k, ∃ ν : ℂ, generalized_eigenvector (b k) S ν›.2 k
      By generalized_eigenvector_restriction, (v k) is a generalized eigenvector of T with eigenvalue ν
        := generalized_eigenvector_restriction ‹IsFiniteDimensional W›
          ‹W ≠ {0}› ‹Subspace R› ‹invariant_subspace R T› this
      Then ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν, as desired
        := ⟨ν, this⟩
    By finite_basis, choose s ∈ ℕ such that ∃ u : Fin s → W, u is a basis of N
      := finite_basis ‹IsFiniteDimensional N›
    Choose u ∈ Fin s → W such that u is a basis of N
      := this
    We claim that ∀ k, (u k) is a generalized eigenvector of T with eigenvalue μ
      Let k ∈ Fin s
      By PowerSubspaces.independent_nonzero, u k ≠ 0
        := PowerSubspaces.independent_nonzero ‹IsBasis u N›.1 k
      By basis_vectors_mem, u k ∈ N
        := basis_vectors_mem ‹IsBasis u N› k
      Then (u k) is a generalized eigenvector of T with eigenvalue μ, as desired
        := ⟨‹u k ≠ 0›, n, ‹0 < n›, this⟩
    By PowerSubspaces.append_basis, (Fin.append u v) is a basis of W
      := PowerSubspaces.append_basis ‹IsFiniteDimensional W›
        ‹Subspace N› ‹Subspace R› ‹sum_space ![N, R] = Set.univ ∧ direct_sum ![N, R]›.1
        ‹sum_space ![N, R] = Set.univ ∧ direct_sum ![N, R]›.2 ‹IsBasis u N› ‹IsBasis v R›
    We claim that ∀ k : Fin s, ∃ ν : ℂ, (Fin.append u v (Fin.castAdd r k)) is a generalized eigenvector of T with eigenvalue ν
      Let k ∈ Fin s
      By Arta.Almanac.FiniteSets.append_left,
          (Fin.append u v (Fin.castAdd r k)) is a generalized eigenvector of T with eigenvalue μ
        := by rw [Arta.Almanac.FiniteSets.append_left]; exact ‹∀ k, generalized_eigenvector (u k) T μ› k
      Then ∃ ν : ℂ, (Fin.append u v (Fin.castAdd r k)) is a generalized eigenvector of T with eigenvalue ν, as desired
        := ⟨μ, this⟩
    We claim that ∀ k : Fin r, ∃ ν : ℂ, (Fin.append u v (Fin.natAdd s k)) is a generalized eigenvector of T with eigenvalue ν
      Let k ∈ Fin r
      By Arta.Almanac.FiniteSets.append_right,
          ∃ ν : ℂ, (Fin.append u v (Fin.natAdd s k)) is a generalized eigenvector of T with eigenvalue ν, as desired
        := by rw [Arta.Almanac.FiniteSets.append_right]; exact ‹∀ k, ∃ ν : ℂ, generalized_eigenvector (v k) T ν› k
    Then ∀ k, ∃ ν : ℂ, (Fin.append u v k) is a generalized eigenvector of T with eigenvalue ν
      := Fin.addCases
        ‹∀ k : Fin s, ∃ ν : ℂ, generalized_eigenvector (Fin.append u v (Fin.castAdd r k)) T ν› this
    Then ∃ m : ℕ, ∃ v : Fin m → W, v is a basis of W ∧
        ∀ k, ∃ ν : ℂ, (v k) is a generalized eigenvector of T with eigenvalue ν
      := ⟨s + r, Fin.append u v, ‹IsBasis (Fin.append u v) Set.univ›, this⟩

end ComplexPowers

section Powers

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.11 generalized_eigenvector_unique (generalized eigenvector corresponds to a unique eigenvalue)
  Let v ∈ V.
  Let T be a linear map from V to V.
  Let α, μ ∈ F.
  Suppose v is a generalized eigenvector of T with eigenvalue α.
  Suppose v is a generalized eigenvector of T with eigenvalue μ.
  Then α = μ.
Proof
  Define A = T - α • I (V := V)
  Define B = T - μ • I (V := V)
  Define n = dim V
  Choose k ∈ ℕ such that 0 < k ∧ (A ^ k) v = 0
    := ‹generalized_eigenvector v T α›.2
  Then ∃ k : ℕ, (A ^ k) v = 0
    := ⟨k, this.2⟩
  By Arta.Almanac.Naturals.least_witness, choose m ∈ ℕ such that
      (A ^ m) v = 0 ∧ ∀ k < m, (A ^ k) v ≠ 0
    := Arta.Almanac.Naturals.least_witness this
  We claim that m ≠ 0
    Suppose m = 0
    We have (A ^ m) v = 0
      := ‹(A ^ m) v = 0 ∧ ∀ k < m, (A ^ k) v ≠ 0›.1
    By opPower_zero_apply, v = 0
      := by rw [‹m = 0›, opPower_zero_apply] at this; exact this
    Because v is a generalized eigenvector of T with eigenvalue α, v ≠ 0, a contradiction
      := ‹generalized_eigenvector v T α›.1
  Then 0 < m
    := by omega
  Define w = (A ^ (m - 1)) v
  We have m - 1 < m
    := by omega
  Then w ≠ 0
    := ‹(A ^ m) v = 0 ∧ ∀ k < m, (A ^ k) v ≠ 0›.2 (m - 1) this
  We have m - 1 + 1 = m
    := by omega
  By opPower_succ_apply, A w = 0
    := by rw [← opPower_succ_apply, this]; exact
      ‹(A ^ m) v = 0 ∧ ∀ k < m, (A ^ k) v ≠ 0›.1
  By operator_shift_apply, T w - α • w = 0
    := by rw [← operator_shift_apply T α w]; exact this
  By sub_eq_zero, T w = α • w
    := (sub_eq_zero (T w) (α • w)).mp this
  By operator_shift_apply and scalar_sub_smul, B w = (α - μ) • w
    := by rw [operator_shift_apply, ‹T w = α • w›, scalar_sub_smul]
  By generalized_eigenvector_iff, (B ^ n) v = 0
    := (generalized_eigenvector_iff ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T μ ‹generalized_eigenvector v T μ›.1).mp
      ‹generalized_eigenvector v T μ›
  By ShiftPolynomials.commute and linear_map_zero, (B ^ n) w = 0
    := by rw [← ShiftPolynomials.commute T α μ (m - 1) n v,
      ‹(B ^ n) v = 0›, linear_map_zero]
  By opPower_eigen_apply, (α - μ) ^ n • w = 0
    := by rw [← opPower_eigen_apply ‹B w = (α - μ) • w› n]; exact this
  By scalar_zero_of_smul_zero, (α - μ) ^ n = 0
    := scalar_zero_of_smul_zero this ‹w ≠ 0›
  By Arta.Almanac.RealOrComplex.zero_of_power_zero, α - μ = 0
    := Arta.Almanac.RealOrComplex.zero_of_power_zero this
  We have α = (α - μ) + μ
    := by ring
  Then α = μ, as desired
    := by rw [this, ‹α - μ = 0›]; ring

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem 8.12 generalized_eigenvectors_linIndep (linearly independent generalized eigenvectors)
  Let T be a linear map from V to V.
  Let m ∈ ℕ and v : Fin m → V and μ : Fin m → F.
  Suppose μ is injective.
  Suppose ∀ k, (v k) is a generalized eigenvector of T with eigenvalue (μ k).
  Then v is linearly independent.
Proof
  Suppose not
  Define dependent_length = fun k : ℕ ↦ ∃ w : Fin k → V, ∃ ν : Fin k → F,
    (ν is injective) ∧ (∀ i, (w i) is a generalized eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
  We have ∃ k, dependent_length k
    := ⟨m, v, μ, ‹Function.Injective μ›, ‹∀ k, generalized_eigenvector (v k) T (μ k)›, ‹¬ LinIndep v›⟩
  Choose k ∈ ℕ such that dependent_length k ∧ ∀ j < k, ¬ dependent_length j
      using Arta.Almanac.Naturals.least_witness
    := Arta.Almanac.Naturals.least_witness (P := dependent_length) this
  Choose w ∈ Fin k → V such that ∃ ν : Fin k → F,
      (ν is injective) ∧ (∀ i, (w i) is a generalized eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
    := ‹dependent_length k ∧ ∀ j < k, ¬ dependent_length j›.1
  Choose ν ∈ Fin k → F such that
      (ν is injective) ∧ (∀ i, (w i) is a generalized eigenvector of T with eigenvalue (ν i)) ∧ ¬ (w is linearly independent)
    := ‹∃ ν : Fin k → F, Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›
  We claim that ∀ j < k, ∀ u : Fin j → V, ∀ η : Fin j → F,
      (η is injective) → (∀ i, (u i) is a generalized eigenvector of T with eigenvalue (η i)) → u is linearly independent
    Let j < k
    Let u ∈ Fin j → V
    Let η ∈ Fin j → F
    Suppose η is injective
    Suppose ∀ i, (u i) is a generalized eigenvector of T with eigenvalue (η i)
    Suppose not
    We have dependent_length j
      := ⟨u, η, ‹Function.Injective η›, ‹∀ i, generalized_eigenvector (u i) T (η i)›, ‹¬ LinIndep u›⟩
    This is a contradiction
  We have ∀ j < k, ∀ u : Fin j → V, ∀ η : Fin j → F,
      (η is injective) → (∀ i, (u i) is a generalized eigenvector of T with eigenvalue (η i)) → u is linearly independent,
      and call this shorter
    := this
  Choose a ∈ Fin k → F such that ¬ ((∑ i, a i • w i) = 0 → ∀ i, a i = 0)
    := Classical.not_forall.mp ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.2
  We have (∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)
    := Classical.not_imp.mp this
  Choose t ∈ Fin k such that a t ≠ 0
    := Classical.not_forall.mp this.2
  We have t.val < k
    := t.isLt
  We have 0 < k
    := by
      omega
  Choose n ∈ ℕ such that k = n + 1
    := ⟨k - 1, by omega⟩
  Substituting n + 1 for k
  Define deleted_vectors = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ w (p.succAbove i)
  Define deleted_values = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ ν (p.succAbove i)
  Define deleted_coefficients = fun p : Fin (n + 1) ↦ fun i : Fin n ↦ a (p.succAbove i)
  We claim that ∀ p : Fin (n + 1), (deleted_values p) is injective
    Let p ∈ Fin (n + 1)
    Let i, j ∈ Fin n
    Suppose ν (p.succAbove i) = ν (p.succAbove j)
    We have p.succAbove i = p.succAbove j
      := ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.1 this
    By skip_index_injective, i = j
      := skip_index_injective p this
  We claim that ∀ p : Fin (n + 1), (deleted_vectors p) is linearly independent
    Let p ∈ Fin (n + 1)
    We have (deleted_values p) is injective
      := ‹∀ p : Fin (n + 1), Function.Injective (deleted_values p)› p
    We claim that ∀ i, (deleted_vectors p i) is a generalized eigenvector of T with eigenvalue (deleted_values p i)
      Let i ∈ Fin n
      Then (deleted_vectors p i) is a generalized eigenvector of T with eigenvalue (deleted_values p i)
        := ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 (p.succAbove i)
    By shorter, (deleted_vectors p) is linearly independent
      := shorter n (by omega) (deleted_vectors p) (deleted_values p)
        ‹Function.Injective (deleted_values p)› this
  We have ∀ p : Fin (n + 1), (deleted_vectors p) is linearly independent, and call this removed
    := this
  We claim that ∀ p : Fin (n + 1), a p ≠ 0
    Let p ∈ Fin (n + 1)
    Suppose a p = 0
    We have (∑ i, a i • w i) = a p • w p + ∑ i : Fin n, a (p.succAbove i) • w (p.succAbove i)
        using sum_remove_index
      := sum_remove_index _ p
    We have (∑ i : Fin n, a (p.succAbove i) • w (p.succAbove i)) = 0 using 1.30
      := by
        rw [‹a p = 0›, zero_smul, VectorSpace.commutativity (0 : V),
        VectorSpace.additive_identity] at this; exact this.symm.trans ‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1
    By removed, ∀ i : Fin n, a (p.succAbove i) = 0
      := removed p (deleted_coefficients p) this
    We consider the cases of t = p
    Case t = p
      Then a t = 0, a contradiction
        := by
          rw [this]; exact ‹a p = 0›
    Case t ≠ p
      Choose i ∈ Fin n such that p.succAbove i = t using exists_succAbove
        := exists_succAbove (i := t) this
      Then a t = 0, a contradiction
        := by
          rw [← this]; exact ‹∀ i : Fin n, a (p.succAbove i) = 0› i
  We have ∀ p : Fin (n + 1), a p ≠ 0, and call this coefficients
    := this
  Define p = Fin.last n
  We claim that 0 < n
    Suppose not
    Define c = fun i : Fin (n + 1) ↦ a i • w i
    We have w p ≠ 0
      := (‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 p).1
    We claim that ∀ i, i ≠ p → c i = 0
      Let i ∈ Fin (n + 1)
      Suppose i ≠ p
      Then i = p, a contradiction
        := Fin.ext (by omega)
    By Arta.Almanac.FiniteSums.sum_only, a p • w p = 0
      := by rw [← ‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1]; exact (Arta.Almanac.FiniteSums.sum_only (j := p) (f := c) this).symm
    By scalar_zero_of_smul_zero, a p = 0
      := scalar_zero_of_smul_zero this ‹w p ≠ 0›
    By coefficients, a p ≠ 0, a contradiction
      := coefficients p
  Define d = dim V
  Define S = ((T - ν p • I (V := V)) ^ d)
  Define u = fun i : Fin n ↦ S (w (p.succAbove i))
  Define η = deleted_values p
  By dimension_positive, 0 < d
    := dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  We claim that ∀ i : Fin n, u i ≠ 0
    Let i ∈ Fin n
    Suppose u i = 0
    We have (w (p.succAbove i)) is a generalized eigenvector of T with eigenvalue (ν (p.succAbove i))
      := ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 (p.succAbove i)
    We have w (p.succAbove i) ≠ 0
      := (‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 (p.succAbove i)).1
    Then (w (p.succAbove i)) is a generalized eigenvector of T with eigenvalue (ν p)
      := ⟨this, d, ‹0 < d›, ‹u i = 0›⟩
    By skip_index_ne, p.succAbove i ≠ p
      := skip_index_ne p i
    Then ν (p.succAbove i) ≠ ν p
      := Function.Injective.ne
        ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.1 this
    By 8.11, ν (p.succAbove i) = ν p, a contradiction
      := generalized_eigenvector_unique ‹IsFiniteDimensional V›
        ‹V ≠ {0}›
        ‹generalized_eigenvector (w (p.succAbove i)) T (ν (p.succAbove i))›
        ‹generalized_eigenvector (w (p.succAbove i)) T (ν p)›
  We have η is injective
    := ‹∀ p : Fin (n + 1), Function.Injective (deleted_values p)› p
  We claim that ∀ i : Fin n, (u i) is a generalized eigenvector of T with eigenvalue (η i)
    Let i ∈ Fin n
    We have (w (p.succAbove i)) is a generalized eigenvector of T with eigenvalue (η i)
      := ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 (p.succAbove i)
    By generalized_eigenvector_iff,
        ((T - η i • I (V := V)) ^ d) (w (p.succAbove i)) = 0
      := (generalized_eigenvector_iff ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T (η i) this.1).mp this
    By ShiftPolynomials.commute and linear_map_zero,
        ((T - η i • I (V := V)) ^ d) (u i) = 0
      := by rw [ShiftPolynomials.commute T (η i) (ν p) d d (w (p.succAbove i)), this, linear_map_zero]
    Then (u i) is a generalized eigenvector of T with eigenvalue (η i), as desired
      := ⟨‹∀ i : Fin n, u i ≠ 0› i, d, ‹0 < d›, this⟩
  By shorter, u is linearly independent
    := shorter n (by omega) u η ‹Function.Injective η› this
  We have (w p) is a generalized eigenvector of T with eigenvalue (ν p)
    := ‹Function.Injective ν ∧ (∀ i, generalized_eigenvector (w i) T (ν i)) ∧ ¬ LinIndep w›.2.1 p
  By generalized_eigenvector_iff, S (w p) = 0
    := (generalized_eigenvector_iff ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T (ν p) this.1).mp this
  We have (∑ i, a i • w i) = 0
    := ‹(∑ i, a i • w i) = 0 ∧ ¬ (∀ i, a i = 0)›.1
  Applying S to both sides of the equation above gives
      S (∑ i, a i • w i) = S 0
    := this
  By linear_map_combination and linear_map_zero, (∑ i, a i • S (w i)) = 0
    := by rw [linear_map_combination, linear_map_zero] at this; exact this
  By sum_remove_index,
      (∑ i, a i • S (w i)) = a p • S (w p) + ∑ i : Fin n, a (p.succAbove i) • u i
    := sum_remove_index _ p
  By 1.31, (∑ i : Fin n, a (p.succAbove i) • u i) = 0
    := by rw [‹S (w p) = 0›, smul_zero, VectorSpace.commutativity (0 : V),
      VectorSpace.additive_identity] at this; exact this.symm.trans ‹(∑ i, a i • S (w i)) = 0›
  Then ∀ i : Fin n, a (p.succAbove i) = 0
    := ‹LinIndep u› (deleted_coefficients p) this
  Define i = (⟨0, ‹0 < n›⟩ : Fin n)
  We have a (p.succAbove i) = 0
    := ‹∀ i : Fin n, a (p.succAbove i) = 0› i
  By coefficients, a (p.succAbove i) ≠ 0, a contradiction
    := coefficients (p.succAbove i)

end

Definition 8.14 Nilpotent (nilpotent)
  Let T be a linear map from V to V.
  T is nilpotent iff ∃ k : ℕ, 0 < k ∧ T ^ k = 0.

Theorem nilpotent_iff_generalized (8.14 nilpotence and generalized eigenvectors)
  Let T be a linear map from V to V.
  Then T is nilpotent ↔ ∀ v : V, v ≠ 0 →
    v is a generalized eigenvector of T with eigenvalue 0.
Proof
  First suppose T is nilpotent
    Choose k ∈ ℕ such that 0 < k ∧ T ^ k = 0
      := this
    Let v ∈ V
    Suppose v ≠ 0
    By operator_shift_zero, ((T - (0 : F) • I (V := V)) ^ k) v = 0
      := by rw [operator_shift_zero, ‹0 < k ∧ T ^ k = 0›.2, map_zero_apply]
    Then v is a generalized eigenvector of T with eigenvalue 0, as desired
      := ⟨‹v ≠ 0›, k, ‹0 < k ∧ T ^ k = 0›.1, this⟩
  Conversely, suppose ∀ v : V, v ≠ 0 → v is a generalized eigenvector of T with eigenvalue 0
    Define n = dim V
    We claim that ∀ v : V, (T ^ n) v = (0 : LinearMap V V) v
      Let v ∈ V
      If v = 0, then (T ^ n) v = (0 : LinearMap V V) v
        := by rw [this, linear_map_zero, map_zero_apply]
      Now suppose v ≠ 0
        := by inspection
        Then v is a generalized eigenvector of T with eigenvalue 0
          := ‹∀ v : V, v ≠ 0 → generalized_eigenvector v T 0› v this
        By generalized_eigenvector_iff, ((T - (0 : F) • I (V := V)) ^ n) v = 0
          := (generalized_eigenvector_iff ‹IsFiniteDimensional V›
            ‹V ≠ {0}› T 0 ‹v ≠ 0›).mp this
        By operator_shift_zero, (T ^ n) v = (0 : LinearMap V V) v, as desired
          := by rw [operator_shift_zero] at this; rw [map_zero_apply]; exact this
    By linear_map_ext, T ^ n = 0
      := linear_map_ext this
    By dimension_positive, 0 < n
      := dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
    Then T is nilpotent, as desired
      := ⟨n, this, ‹T ^ n = 0›⟩

Theorem 8.16 nilpotent_pow_dim (nilpotent operator raised to dimension of domain is zero)
  Let T be a linear map from V to V.
  Suppose T is nilpotent.
  Then T ^ (dim V) = 0.
Proof
  Choose k ∈ ℕ such that 0 < k ∧ T ^ k = 0
    := ‹Nilpotent T›
  We claim that ∀ v : V, (T ^ (dim V)) v = (0 : LinearMap V V) v
    Let v ∈ V
    Then (T ^ k) v = 0
      := by rw [‹0 < k ∧ T ^ k = 0›.2, map_zero_apply]
    By null_pow_subset_dimension, (T ^ (dim V)) v = 0
      := null_pow_subset_dimension ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T k this
    Thus (T ^ (dim V)) v = (0 : LinearMap V V) v, as desired
      := by rw [map_zero_apply v]; exact this
  By linear_map_ext, T ^ (dim V) = 0, as desired
    := linear_map_ext this

Theorem 8.17 nilpotent_eigenvalues (eigenvalues of nilpotent operator)
  Let T be a linear map from V to V.
  Suppose T is nilpotent.
  Then 0 is an eigenvalue of T ∧ ∀ μ : F, μ is an eigenvalue of T → μ = 0.
Proof
  Choose k ∈ ℕ such that 0 < k ∧ T ^ k = 0
    := ‹Nilpotent T›
  We claim that ¬ ∀ v : V, v = 0
    Suppose ∀ v : V, v = 0
    We claim that ∀ v ∈ V, v = 0
      Let v ∈ V
      Then v = 0, as desired
        := ‹∀ v : V, v = 0› v
    Then V = {0}
      := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨True.intro, this⟩
    This is a contradiction
  Choose v ∈ V such that v ≠ 0
    := Classical.not_forall.mp this
  By operator_shift_zero, ((T - (0 : F) • I (V := V)) ^ k) v = 0
    := by rw [operator_shift_zero, ‹0 < k ∧ T ^ k = 0›.2, map_zero_apply]
  Then v is a generalized eigenvector of T with eigenvalue 0
    := ⟨‹v ≠ 0›, k, ‹0 < k ∧ T ^ k = 0›.1, this⟩
  By eigenvalue_of_generalized_eigenvector, 0 is an eigenvalue of T
    := eigenvalue_of_generalized_eigenvector ‹IsFiniteDimensional V›
      ‹V ≠ {0}› this
  We claim that ∀ μ : F, μ is an eigenvalue of T → μ = 0
    Let μ ∈ F
    Suppose μ is an eigenvalue of T
    Choose w ∈ V such that w ≠ 0 ∧ T w = μ • w
      := this
    By opPower_eigen_apply, (T ^ k) w = μ ^ k • w
      := opPower_eigen_apply ‹w ≠ 0 ∧ T w = μ • w›.2 k
    Then μ ^ k • w = 0
      := by rw [‹0 < k ∧ T ^ k = 0›.2, map_zero_apply] at this; exact this.symm
    By scalar_zero_of_smul_zero, μ ^ k = 0
      := scalar_zero_of_smul_zero this ‹w ≠ 0 ∧ T w = μ • w›.1
    By Arta.Almanac.RealOrComplex.zero_of_power_zero, μ = 0, as desired
      := Arta.Almanac.RealOrComplex.zero_of_power_zero this
  Thus 0 is an eigenvalue of T ∧ ∀ μ : F, μ is an eigenvalue of T → μ = 0, as desired
    := ⟨‹eigenvalue 0 T›, this⟩

end Powers

section ComplexPowers

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.17(b) nilpotent_of_only_zero_eigenvalue (zero is the only eigenvalue implies nilpotence over ℂ)
  Let T be a linear map from W to W.
  Suppose (0 : ℂ) is an eigenvalue of T.
  Suppose ∀ μ : ℂ, μ is an eigenvalue of T → μ = 0.
  Then T is nilpotent.
Proof
  By minimalPolynomial_factors, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ,
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    := minimalPolynomial_factors ‹IsFiniteDimensional W› T
  Choose μ ∈ Fin m → ℂ such that
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    := this
  We claim that ∀ k, μ k = 0
    Let k ∈ Fin m
    We have (μ k) is an eigenvalue of T
      := (‹(∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, eigenvalue a T ↔ ∃ k, μ k = a›.2 (μ k)).mpr ⟨k, rfl⟩
    Then μ k = 0, as desired
      := ‹∀ μ : ℂ, eigenvalue μ T → μ = 0› (μ k) this
  We have ∃ k, μ k = 0
    := (‹(∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, eigenvalue a T ↔ ∃ k, μ k = a›.2 0).mp ‹eigenvalue (0 : ℂ) T›
  By Arta.Almanac.FiniteSets.positive_of_index_exists, 0 < m
    := Arta.Almanac.FiniteSets.positive_of_index_exists this
  We claim that ∀ z : ℂ, minimalPolynomial T z = z ^ m
    Let z ∈ ℂ
    We claim that ∀ k : Fin m, z - μ k = z
      Let k ∈ Fin m
      Then z - μ k = z, as desired
        := by rw [‹∀ k, μ k = 0› k]; ring
    By Arta.Almanac.FiniteSums.product_equal, (∏ k : Fin m, (z - μ k)) = ∏ _k : Fin m, z
      := Arta.Almanac.FiniteSums.product_equal (S := (Finset.univ : Finset (Fin m))) (fun k _ ↦ this k)
    By Arta.Almanac.FiniteSums.product_constant, minimalPolynomial T z = z ^ m, as desired
      := by rw [‹(∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - μ k)) ∧
        ∀ a : ℂ, eigenvalue a T ↔ ∃ k, μ k = a›.1 z, this]; exact Arta.Almanac.FiniteSums.product_constant m z
  Then minimalPolynomial T = (fun z : ℂ ↦ z ^ m)
    := funext this
  By 5.24, (minimalPolynomial T)(T) = 0
    := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional W›).2.1
  By minimalPolynomial_polynomial, (minimalPolynomial T) is a polynomial
    := minimalPolynomial_polynomial ‹IsFiniteDimensional W› T
  By ShiftPolynomials.monomial_polynomial, (fun z : ℂ ↦ z ^ m) is a polynomial
    := ShiftPolynomials.monomial_polynomial m
  We have (minimalPolynomial T)(T) = (fun z : ℂ ↦ z ^ m)(T) using polynomialEvaluation_congr
    := polynomialEvaluation_congr T ‹PolynomialFunction (minimalPolynomial T)› this
      ‹minimalPolynomial T = (fun z : ℂ ↦ z ^ m)›
  By ShiftPolynomials.monomial_apply, T ^ m = 0
    := by
      rw [← ShiftPolynomials.monomial_apply (F := ℂ) T m, ← this]
      exact ‹(minimalPolynomial T)(T) = 0›
  Then T is nilpotent, as desired
    := ⟨m, ‹0 < m›, this⟩

end ComplexPowers

section Powers

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.18 nilpotent_conditions (minimal polynomial and upper-triangular matrix of nilpotent operator)
  Let T be a linear map from V to V.
  Then the following are equivalent:
    (a) T is nilpotent;
    (b) ∃ m : ℕ, 0 < m ∧ ∀ z : F, minimalPolynomial T z = z ^ m;
    (c) ∃ n : ℕ, ∃ v : Fin n → V,
      v is a basis of V ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0.
Proof
  First suppose (a) holds
    Choose n ∈ ℕ such that 0 < n ∧ T ^ n = 0
      := ‹Nilpotent T›
    By ShiftPolynomials.monomial_polynomial, (fun z : F ↦ z ^ n) is a polynomial
      := ShiftPolynomials.monomial_polynomial n
    By ShiftPolynomials.monomial_apply, (fun z : F ↦ z ^ n)(T) = 0
      := by rw [ShiftPolynomials.monomial_apply T n]; exact ‹0 < n ∧ T ^ n = 0›.2
    By 5.29, choose s ∈ F → F such that s is a polynomial ∧
        ∀ z : F, z ^ n = minimalPolynomial T z ⋅ s z
      := (polyApply_eq_zero_iff ‹IsFiniteDimensional V› T
        ‹PolynomialFunction (fun z : F ↦ z ^ n)›).mp this
    By 5.24, (minimalPolynomial T) is monic
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).1
    By monic_divisor_monomial, choose m ∈ ℕ such that
        ∀ z : F, minimalPolynomial T z = z ^ m
      := monic_divisor_monomial this
        ‹PolynomialFunction s ∧ ∀ z : F, z ^ n = minimalPolynomial T z ⋅ s z›.1
        ‹PolynomialFunction s ∧ ∀ z : F, z ^ n = minimalPolynomial T z ⋅ s z›.2
    By 8.17, 0 is an eigenvalue of T
      := (nilpotent_eigenvalues ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹Nilpotent T›).1
    By 5.27, minimalPolynomial T 0 = 0
      := (zeros_minimalPolynomial ‹IsFiniteDimensional V› T 0).mpr this
    We claim that m ≠ 0
      Suppose m = 0
      We have minimalPolynomial T 0 = 0
        := ‹minimalPolynomial T 0 = 0›
      By Arta.Almanac.RealOrComplex.scalar_nat_power_zero, (1 : F) = 0
        := by rw [‹∀ z : F, minimalPolynomial T z = z ^ m› 0,
          ‹m = 0›, Arta.Almanac.RealOrComplex.scalar_nat_power_zero] at this; exact this
      But (1 : F) ≠ 0, a contradiction
        := by norm_num
    Then 0 < m
      := by omega
    Then ∃ m : ℕ, 0 < m ∧ ∀ z : F, minimalPolynomial T z = z ^ m,
        proving that (a) implies (b)
      := ⟨m, this, ‹∀ z : F, minimalPolynomial T z = z ^ m›⟩
  Now suppose (b) holds
    Choose m ∈ ℕ such that 0 < m ∧ ∀ z : F, minimalPolynomial T z = z ^ m
      := this
    We claim that ∀ a : F, a is an eigenvalue of T → a = 0
      Let a ∈ F
      Suppose a is an eigenvalue of T
      By 5.27, minimalPolynomial T a = 0
        := (zeros_minimalPolynomial ‹IsFiniteDimensional V› T a).mpr this
      Then a ^ m = 0
        := by rw [← ‹0 < m ∧ ∀ z : F, minimalPolynomial T z = z ^ m›.2 a]; exact this
      By Arta.Almanac.RealOrComplex.zero_of_power_zero, a = 0, as desired
        := Arta.Almanac.RealOrComplex.zero_of_power_zero this
    Define μ = fun _ : Fin m ↦ (0 : F)
    We claim that ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
      Let z ∈ F
      We claim that ∀ k : Fin m, z - μ k = z
        Let k ∈ Fin m
        Then z - μ k = z, as desired
          := by simp only [μ]; ring
      By Arta.Almanac.FiniteSums.product_equal, (∏ k, (z - μ k)) = ∏ _k : Fin m, z
        := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ this k)
      By Arta.Almanac.FiniteSums.product_constant, minimalPolynomial T z = ∏ k, (z - μ k), as desired
        := by rw [‹0 < m ∧ ∀ z : F, minimalPolynomial T z = z ^ m›.2 z, this,
          Arta.Almanac.FiniteSums.product_constant m z]
    By 5.44, choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ ℳ(T, v) is upper triangular
      := (upper_triangular_iff ‹IsFiniteDimensional V› T).mpr ⟨m, μ, this⟩
    Choose v ∈ Fin n → V such that v is a basis of V ∧ ℳ(T, v) is upper triangular
      := this
    We claim that ∀ k, ℳ(T, v) k k = 0
      Let k ∈ Fin n
      By 5.41, (ℳ(T, v) k k) is an eigenvalue of T
        := (eigenvalues_upper_triangular ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.1
          ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.2 (ℳ(T, v) k k)).mpr ⟨k, rfl⟩
      Then ℳ(T, v) k k = 0, as desired
        := ‹∀ a : F, eigenvalue a T → a = 0› _ this
    We claim that ∀ j k, k ≤ j → ℳ(T, v) j k = 0
      Let j, k ∈ Fin n
      Suppose k ≤ j
      We consider the cases k < j and k = j
        := by omega
      Case k < j
        Then ℳ(T, v) j k = 0, as desired
          := ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.2 j k this
      Case k = j
        Then ℳ(T, v) j k = 0, as desired
          := by rw [this]; exact ‹∀ k, ℳ(T, v) k k = 0› j
    Then ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0,
        proving that (b) implies (c)
      := ⟨n, v, ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.1, this⟩
  Finally, suppose (c) holds
    Choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0
      := this
    Choose v ∈ Fin n → V such that
        v is a basis of V ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0
      := this
    We claim that (ℳ(T, v)) is upper triangular
      Let j, k ∈ Fin n
      Suppose k < j
      Then ℳ(T, v) j k = 0, as desired
        := ‹IsBasis v Set.univ ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0›.2 j k (by omega)
    We claim that ∀ k, ℳ(T, v) k k = 0
      Let k ∈ Fin n
      Then ℳ(T, v) k k = 0, as desired
        := ‹IsBasis v Set.univ ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0›.2 k k (by omega)
    By 5.40, (List.ofFn (fun _ : Fin n ↦ T - 0 • I)).foldr (fun R S ↦ R ⋅ S) I = 0
      := upper_triangular_equation ‹IsBasis v Set.univ ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0›.1
        ‹upper_triangular_matrix ℳ(T, v)› this
    By operator_shift_zero and Arta.Almanac.FiniteSets.list_of_constant,
        (List.replicate n T).foldr (fun R S ↦ R ⋅ S) I = 0
      := by simp only [operator_shift_zero, Arta.Almanac.FiniteSets.list_of_constant] at this; exact this
    We claim that ∀ k : ℕ, (List.replicate k T).foldr (fun R S ↦ R ⋅ S) I = T ^ k
      Let k ∈ ℕ
      We use induction on k
      Case zero
        By opPower_zero, (List.replicate 0 T).foldr (fun R S ↦ R ⋅ S) I = T ^ 0
          := (opPower_zero T).symm
      Case succ k
        By opPower_successor and the induction hypothesis, the desired result holds
          := by simp only [List.replicate_succ, List.foldr_cons, ih, opPower_successor]
    Then T ^ n = 0
      := by rw [← this n]; exact ‹(List.replicate n T).foldr (fun R S ↦ R ⋅ S) I = 0›
    By dim_eq_length, dim V = n
      := dim_eq_length ‹IsBasis v Set.univ ∧ ∀ j k, k ≤ j → ℳ(T, v) j k = 0›.1
    By dimension_positive, 0 < n
      := by
        rw [← this]
        exact dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
    Then T is nilpotent, proving that (c) implies (a)
      := ⟨n, this, ‹T ^ n = 0›⟩

end Powers



end Corpus.Axler
