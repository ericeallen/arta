import Corpus.Axler.Ch7B

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical

open Arta.Almanac.Identifications

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024
Throughout, let F be ℝ or ℂ
-- LADR 1.1, p. 2: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, p. 4: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F
Throughout, let V be an inner product space over F

Definition 7.34 IsPositive (positive operator)
  Let T be a linear map from V to V
  T is positive iff T is self-adjoint ∧
    ∀ v : V, im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫

Definition 7.36 IsSquareRoot (square root)
  Let R and T be linear maps from V to V
  R is a square root of T iff R ^ 2 = T

Theorem diagonal_basis_action
  Let T be a linear map from V to V
  Let n ∈ ℕ and e : Fin n → V
  Suppose e is a basis of V
  Suppose (ℳ(T, e)) is diagonal
  Then ∀ k, T (e k) = ℳ(T, e) k k • e k
Proof
  Let k ∈ Fin n
  We claim that (∀ j, ℳ(T, e) j k • e j = (if j = k then ℳ(T, e) k k else 0) • e j)
    Let j ∈ Fin n
    We consider the cases j = k and j ≠ k
    Case j = k
      Then ℳ(T, e) j k • e j = ℳ(T, e) k k • e j
        := by rw [this]
    Case j ≠ k
      Then ℳ(T, e) j k • e j = 0 • e j
        := by rw [‹diagonal_matrix (ℳ(T, e))› j k this]
  We have T (e k) = ∑ j, ℳ(T, e) j k • e j using 3.31
                    := (matrixOf_spec T e e).1 ⟨‹IsBasis e Set.univ›, ‹IsBasis e Set.univ›⟩ k
                  = ∑ j, (if j = k then ℳ(T, e) k k else 0) • e j
                    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then T (e k) = ℳ(T, e) k k • e k using scalar_combination_single
    := by rw [this]; exact scalar_combination_single e (ℳ(T, e) k k) k

Theorem eigenbasis_combination
  Let T be a linear map from V to V
  Let n ∈ ℕ and e : Fin n → V and d : Fin n → F
  Suppose ∀ k, T (e k) = d k • e k
  Let c : Fin n → F
  Then T (∑ k, c k • e k) = ∑ k, (c k ⋅ d k) • e k
Proof
  We claim that (∀ k, c k • T (e k) = (c k ⋅ d k) • e k)
    Let k ∈ Fin n
    Then c k • T (e k) = (c k ⋅ d k) • e k
      := by rw [‹∀ k, T (e k) = d k • e k› k,
        ← VectorSpace.scalar_associativity]
  Then T (∑ k, c k • e k) = ∑ k, (c k ⋅ d k) • e k using linear_map_combination
    := by
      rw [linear_map_combination T e c]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem operators_equal_on_basis
  Let S and T be linear maps from V to V
  Let n ∈ ℕ and e : Fin n → V
  Suppose e is a basis of V
  Suppose ∀ k, S (e k) = T (e k)
  Then S = T
Proof
  Define w = fun k ↦ T (e k)
  By 3.4, ∃! R : LinearMap V V, ∀ k, R (e k) = w k
    := linear_map_lemma w ‹IsBasis e Set.univ›
  Then S = T using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this ‹∀ k, S (e k) = T (e k)› (fun _ ↦ rfl)

Theorem positive_of_orthonormal_eigenbasis
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let R be a linear map from V to V
  Let n ∈ ℕ and e : Fin n → V and r : Fin n → ℝ
  Suppose IsOrthonormalBasis Set.univ e
  Suppose ∀ k, 0 ≤ r k ∧ R (e k) = (r k : F) • e k
  Then R is positive
Proof
  Define A = fun j k : Fin n ↦ if j = k then (r k : F) else 0
  We claim that (∀ k, R (e k) = ∑ j, A j k • e j)
    Let k ∈ Fin n
    Then R (e k) = ∑ j, A j k • e j using scalar_combination_single
      := by
        rw [(‹∀ k, 0 ≤ r k ∧ R (e k) = (r k : F) • e k› k).2]
        exact (scalar_combination_single e (r k) k).symm
  We have A = ℳ(R, e) using matrixOf_characterization
    := matrixOf_characterization ‹IsOrthonormalBasis Set.univ e›.2
      ‹IsOrthonormalBasis Set.univ e›.2 this
  We claim that (∀ j k : Fin n, star (A k j) = A j k)
    Let j, k ∈ Fin n
    We consider the cases j = k and j ≠ k
    Case j = k
      Then star (A k j) = A j k using conjugate_real
        := by rw [this]; simp only [A, ite_eq_left rfl, conjugate_real]
    Case j ≠ k
      We have k ≠ j
        := Ne.symm this
      Then star (A k j) = A j k using conjugate_zero
        := by simp only [A, ite_eq_right ‹j ≠ k›, ite_eq_right this, conjugate_zero]
  We have conjTranspose A = A using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this
  We have ℳ(adjoint R, e) = conjTranspose (ℳ(R, e)) using 7.9
    := matrix_adjoint ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› R
      ‹IsOrthonormalBasis Set.univ e› ‹IsOrthonormalBasis Set.univ e›
  We have ℳ(R, e) = ℳ(adjoint R, e)
    := by rw [this, ← ‹A = ℳ(R, e)›, ‹conjTranspose A = A›]
  We have R is self-adjoint using operators_equal_of_matrix
    := operators_equal_of_matrix ‹IsOrthonormalBasis Set.univ e›.2 this
  We claim that (∀ v : V, im ⟪R v, v⟫ = 0 ∧ 0 ≤ re ⟪R v, v⟫)
    Let v ∈ V
    We claim that (∀ k, ⟪R v, e k⟫ = r k ⋅ ⟪v, e k⟫)
      Let k ∈ Fin n
      We have ⟪R v, e k⟫ = ⟪v, adjoint R (e k)⟫ using 7.1
        := (adjoint_spec R).1 ‹IsFiniteDimensional V› v (e k)
      Then ⟪R v, e k⟫ = r k ⋅ ⟪v, e k⟫ using inner_scale_right and conjugate_real
        := by rw [this, ← ‹IsSelfAdjoint R›,
          (‹∀ k, 0 ≤ r k ∧ R (e k) = (r k : F) • e k› k).2,
          inner_scale_right, conjugate_real]
    We claim that (∀ k, ⟪R v, e k⟫ ⋅ star ⟪v, e k⟫ =
        (r k ⋅ ‖⟪v, e k⟫‖ ^ 2 : ℝ))
      Let k ∈ Fin n
      We have ⟪R v, e k⟫ ⋅ star ⟪v, e k⟫ =
          r k ⋅ (⟪v, e k⟫ ⋅ star ⟪v, e k⟫)
        := by rw [‹∀ k, ⟪R v, e k⟫ = r k ⋅ ⟪v, e k⟫› k]; ring
      Then ⟪R v, e k⟫ ⋅ star ⟪v, e k⟫ = (r k ⋅ ‖⟪v, e k⟫‖ ^ 2 : ℝ)
          using product_conjugate_square and real_cast_product
        := by rw [this, product_conjugate_square, real_cast_product]
    We have ⟪R v, v⟫ = ∑ k, r k ⋅ ‖⟪v, e k⟫‖ ^ 2
        using 6.30, Arta.Almanac.FiniteSums.sum_equal and real_cast_finite_sum
      := by
        rw [(orthonormal_expansion (R v) v ‹IsOrthonormalBasis Set.univ e›).2.2,
          real_cast_finite_sum]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We claim that (∀ k : Fin n, 0 ≤ r k ⋅ ‖⟪v, e k⟫‖ ^ 2)
      Let k ∈ Fin n
      We have 0 ≤ r k
        := (‹∀ k, 0 ≤ r k ∧ R (e k) = (r k : F) • e k› k).1
      Then 0 ≤ r k ⋅ ‖⟪v, e k⟫‖ ^ 2
        := by positivity
    We have 0 ≤ ∑ k, r k ⋅ ‖⟪v, e k⟫‖ ^ 2 using Arta.Almanac.FiniteSums.sum_nonnegative_real
      := Arta.Almanac.FiniteSums.sum_nonnegative_real this
    Then im ⟪R v, v⟫ = 0 ∧ 0 ≤ re ⟪R v, v⟫ using real_cast_parts
      := by rw [‹⟪R v, v⟫ = (∑ k, r k ⋅ ‖⟪v, e k⟫‖ ^ 2)›,
        (real_cast_parts _).1, (real_cast_parts _).2]; exact ⟨rfl, this⟩
  Then R is positive
    := ⟨‹IsSelfAdjoint R›, this⟩

Theorem 7.38 positive_characterizations (characterizations of positive operators)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Then the following are equivalent:
    (a) T is positive;
    (b) T is self-adjoint ∧ ∀ a : F, a is an eigenvalue of T →
      im a = 0 ∧ 0 ≤ re a;
    (c) ∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k);
    (d) ∃ R : LinearMap V V, R is positive ∧ R is a square root of T;
    (e) ∃ R : LinearMap V V, R is self-adjoint ∧ R is a square root of T;
    (f) ∃ R : LinearMap (F := F) V V, T = adjoint R ⋅ R
Proof
  First suppose (a) holds
    We have T is self-adjoint
      := ‹IsPositive T›.1
    We claim that (∀ a : F, a is an eigenvalue of T → im a = 0 ∧ 0 ≤ re a)
      Let a ∈ F
      Suppose a is an eigenvalue of T
      Choose v ∈ V such that v ≠ 0 ∧ T v = a • v
        := this
      We have im a = 0 using 7.12
        := eigenvalue_real ‹IsFiniteDimensional V›
          ‹V ≠ {0}› ‹IsSelfAdjoint T› a ‹eigenvalue a T›
      We have re a = a using cast_real_part
        := cast_real_part this
      We have re ⟪T v, v⟫ = re a ⋅ ‖v‖ ^ 2
          using inner_scale_left, real_part_real_mul and norm_square_inner
        := by rw [‹v ≠ 0 ∧ T v = a • v›.2, inner_scale_left, ← this,
          real_part_real_mul, (real_cast_parts _).1, norm_square_inner]
      We have 0 ≤ re ⟪T v, v⟫
        := (‹IsPositive T›.2 v).2
      We have 0 < ‖v‖ using norm_positive
        := norm_positive ‹v ≠ 0 ∧ T v = a • v›.1
      We have 0 < ‖v‖ ^ 2
        := by positivity
      We have 0 ≤ re a ⋅ ‖v‖ ^ 2
        := by rw [← ‹RCLike.re ⟪T v, v⟫ = RCLike.re a ⋅ ‖v‖ ^ 2›]; exact ‹0 ≤ RCLike.re ⟪T v, v⟫›
      We have 0 ≤ re a using real_nonnegative_factor
        := real_nonnegative_factor this ‹0 < ‖v‖ ^ 2›
      Then im a = 0 ∧ 0 ≤ re a
        := ⟨‹RCLike.im a = 0›, this⟩
    Then T is self-adjoint ∧ ∀ a : F, a is an eigenvalue of T → im a = 0 ∧ 0 ≤ re a,
        proving that (a) implies (b)
      := ⟨‹IsSelfAdjoint T›, this⟩
  Now suppose (b) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → V,
        IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal
        using selfAdjoint_orthonormal_diagonal
      := selfAdjoint_orthonormal_diagonal ‹IsFiniteDimensional V›
        ‹V ≠ {0}›
        ‹IsSelfAdjoint T ∧ ∀ a : F, eigenvalue a T → RCLike.im a = 0 ∧ 0 ≤ RCLike.re a›.1
    Choose e ∈ Fin n → V such that
        IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal
      := this
    We claim that (∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k))
      Let k ∈ Fin n
      We have T (e k) = ℳ(T, e) k k • e k using diagonal_basis_action
        := diagonal_basis_action (T := T)
          ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2
          ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.2 k
      We have e k ≠ 0 using orthonormal_nonzero
        := orthonormal_nonzero
          ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.1 k
      We have (ℳ(T, e) k k) is an eigenvalue of T
        := ⟨e k, this, ‹T (e k) = ℳ(T, e) k k • e k›⟩
      Then im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
        := ‹IsSelfAdjoint T ∧ ∀ a : F, eigenvalue a T → RCLike.im a = 0 ∧ 0 ≤ RCLike.re a›.2 _ this
    Then ∃ n : ℕ, ∃ e : Fin n → V,
        IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
          ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k),
        proving that (b) implies (c)
      := ⟨n, e, ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1,
        ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.2, this⟩
  Now suppose (c) holds
    Choose n ∈ ℕ such that ∃ e : Fin n → V,
        IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
          ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
      := this
    Choose e ∈ Fin n → V such that
        IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
          ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
      := this
    Define a = fun k ↦ re (ℳ(T, e) k k)
    Define r = fun k ↦ Real.sqrt (a k)
    By 3.4, ∃! R : LinearMap V V, ∀ k, R (e k) = (r k : F) • e k
      := linear_map_lemma (fun k ↦ (r k : F) • e k)
        ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2
    Choose R ∈ LinearMap V V such that ∀ k, R (e k) = (r k : F) • e k
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (∀ k, 0 ≤ r k ∧ R (e k) = (r k : F) • e k)
      Let k ∈ Fin n
      We have 0 ≤ a k
        := (‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.2 k).2
      We have 0 ≤ r k using Arta.Almanac.Reals.sqrt_nonnegative
        := Arta.Almanac.Reals.sqrt_nonnegative this
      Then 0 ≤ r k ∧ R (e k) = (r k : F) • e k
        := ⟨this, ‹∀ k, R (e k) = (r k : F) • e k› k⟩
    We have R is positive using positive_of_orthonormal_eigenbasis
      := positive_of_orthonormal_eigenbasis ‹IsFiniteDimensional V›
        ‹V ≠ {0}›
        ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1 this
    We claim that (∀ k, (R ^ 2) (e k) = T (e k))
      Let k ∈ Fin n
      We have im (ℳ(T, e) k k) = 0 ∧ 0 ≤ a k
        := ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.2 k
      We have r k ^ 2 = a k using Arta.Almanac.Reals.sqrt_square
        := Arta.Almanac.Reals.sqrt_square this.2
      We have r k ⋅ r k = a k
        := by rw [← this]; ring
      We have r k ⋅ r k = ℳ(T, e) k k using real_cast_product and cast_real_part
        := by
          rw [← real_cast_product (r k) (r k), this]
          exact cast_real_part ‹RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ a k›.1
      We have (R ^ 2) (e k) = ℳ(T, e) k k • e k using operator_square_apply
        := by rw [operator_square_apply, ‹∀ k, R (e k) = (r k : F) • e k› k,
          LinearMap.homogeneity, ‹∀ k, R (e k) = (r k : F) • e k› k,
          ← VectorSpace.scalar_associativity, this]
      Then (R ^ 2) (e k) = T (e k) using diagonal_basis_action
        := by
          rw [this]
          exact (diagonal_basis_action (T := T)
            ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
              ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2
            ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
              ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.1 k).symm
    We have R is a square root of T using operators_equal_on_basis
      := operators_equal_on_basis
        ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2 this
    Then ∃ R : LinearMap V V, R is positive ∧ R is a square root of T,
        proving that (c) implies (d)
      := ⟨R, ‹IsPositive R›, this⟩
  Now suppose (d) holds
    Choose R ∈ LinearMap V V such that R is positive ∧ R is a square root of T
      := this
    Then ∃ R : LinearMap V V, R is self-adjoint ∧ R is a square root of T,
        proving that (d) implies (e)
      := ⟨R, this.1.1, this.2⟩
  Now suppose (e) holds
    Choose R ∈ LinearMap V V such that R is self-adjoint ∧ R is a square root of T
      := this
    We claim that (∀ v : V, T v = (adjoint R ⋅ R) v)
      Let v ∈ V
      Then T v = (adjoint R ⋅ R) v using operator_square_apply and operator_composition_apply
        := by rw [← ‹IsSelfAdjoint R ∧ IsSquareRoot R T›.2, operator_square_apply,
          operator_composition_apply, ← ‹IsSelfAdjoint R ∧ IsSquareRoot R T›.1]
    We have T = adjoint R ⋅ R using linear_map_ext
      := linear_map_ext this
    Then ∃ R : LinearMap V V, T = adjoint R ⋅ R,
        proving that (e) implies (f)
      := ⟨R, this⟩
  Finally, suppose (f) holds
    Choose R ∈ LinearMap V V such that T = adjoint R ⋅ R
      := this
    We have adjoint (adjoint R) = R using 7.5
      := (adjoint_properties ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (U := V)
        ‹IsFiniteDimensional V› R).2.2.1
    We have adjoint (adjoint R ⋅ R) = adjoint R ⋅ adjoint (adjoint R) using 7.5
      := (adjoint_properties ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (U := V)
        ‹IsFiniteDimensional V› R).2.2.2.1 (adjoint R)
    We have adjoint T = adjoint R ⋅ R
      := by rw [‹T = adjoint R ⋅ R›, this, ‹adjoint (adjoint R) = R›]
    We have T is self-adjoint
      := ‹T = adjoint R ⋅ R›.trans this.symm
    We claim that (∀ v : V, im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫)
      Let v ∈ V
      We have ⟪T v, v⟫ = ⟪R v, R v⟫ using 7.1 and operator_composition_apply
        := by rw [‹T = adjoint R ⋅ R›, operator_composition_apply,
          (adjoint_spec (adjoint R)).1 ‹IsFiniteDimensional V›,
          ‹adjoint (adjoint R) = R›]
      Then im ⟪T v, v⟫ = 0 ∧ 0 ≤ re ⟪T v, v⟫
        := by rw [this]; exact InnerProductSpace.inner_product_laws.1 (R v)
    Then T is positive, proving that (f) implies (a)
      := ⟨‹IsSelfAdjoint T›, this⟩

Theorem positive_root_eigenvector
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T and R be linear maps from V to V
  Suppose R is positive ∧ R is a square root of T
  Let v ∈ V and a ∈ ℝ
  Suppose 0 ≤ a and T v = (a : F) • v
  Then R v = (Real.sqrt a : F) • v
Proof
  We have R is self-adjoint ∧ ∀ b : F, b is an eigenvalue of R →
      im b = 0 ∧ 0 ≤ re b using 7.38
    := (positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› R).1.mp ‹IsPositive R ∧ IsSquareRoot R T›.1
  Choose n ∈ ℕ such that ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ (ℳ(R, e)) is diagonal ∧
        ∀ k, im (ℳ(R, e) k k) = 0 ∧ 0 ≤ re (ℳ(R, e) k k) using 7.38
    := (positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› R).2.1.mp this
  Choose e ∈ Fin n → V such that
      IsOrthonormalBasis Set.univ e ∧ (ℳ(R, e)) is diagonal ∧
        ∀ k, im (ℳ(R, e) k k) = 0 ∧ 0 ≤ re (ℳ(R, e) k k)
    := this
  Define d = fun k ↦ re (ℳ(R, e) k k)
  We have IsOrthonormalBasis Set.univ e
    := ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(R, e)) ∧
      ∀ k, RCLike.im (ℳ(R, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(R, e) k k)›.1
  We claim that (∀ k, 0 ≤ d k ∧ R (e k) = (d k : F) • e k)
    Let k ∈ Fin n
    We have im (ℳ(R, e) k k) = 0 ∧ 0 ≤ d k
      := ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(R, e)) ∧
        ∀ k, RCLike.im (ℳ(R, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(R, e) k k)›.2.2 k
    We have d k = ℳ(R, e) k k using cast_real_part
      := cast_real_part this.1
    We have R (e k) = (d k : F) • e k using diagonal_basis_action
      := by
        rw [this]
        exact diagonal_basis_action (T := R) ‹IsOrthonormalBasis Set.univ e›.2
          ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(R, e)) ∧
            ∀ k, RCLike.im (ℳ(R, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(R, e) k k)›.2.1 k
    Then 0 ≤ d k ∧ R (e k) = (d k : F) • e k
      := ⟨‹RCLike.im (ℳ(R, e) k k) = 0 ∧ 0 ≤ d k›.2, this⟩
  By 2.28, ∃! c : Fin n → F, v = ∑ k, c k • e k
    := (isBasis_iff_unique e).mp ‹IsOrthonormalBasis Set.univ e›.2 v
  Choose c ∈ Fin n → F such that v = ∑ k, c k • e k using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  We have R v = ∑ k, (c k ⋅ d k) • e k using eigenbasis_combination
    := by
      rw [‹v = ∑ k, c k • e k›]
      exact eigenbasis_combination
        (fun k ↦ (‹∀ k, 0 ≤ d k ∧ R (e k) = (d k : F) • e k› k).2) c
  We have R (R v) = ∑ k, ((c k ⋅ d k) ⋅ d k) • e k using eigenbasis_combination
    := by
      rw [‹R v = ∑ k, (c k ⋅ d k) • e k›]
      exact eigenbasis_combination
        (fun k ↦ (‹∀ k, 0 ≤ d k ∧ R (e k) = (d k : F) • e k› k).2)
        (fun k ↦ c k ⋅ d k)
  We have T v = R (R v) using operator_square_apply
    := by rw [← ‹IsPositive R ∧ IsSquareRoot R T›.2]; exact operator_square_apply R v
  We have (a : F) • v = ∑ k, ((c k ⋅ d k) ⋅ d k) • e k
    := by
      rw [← ‹T v = (a : F) • v›, this]
      exact ‹R (R v) = ∑ k, ((c k ⋅ d k) ⋅ d k) • e k›
  We have (a : F) • v = ∑ k, (a ⋅ c k) • e k using combination_smul
    := by rw [‹v = ∑ k, c k • e k›, combination_smul]
  By 2.28, ∃! b : Fin n → F, (a : F) • v = ∑ k, b k • e k
    := (isBasis_iff_unique e).mp ‹IsOrthonormalBasis Set.univ e›.2 ((a : F) • v)
  Then (fun k ↦ a ⋅ c k) = (fun k ↦ (c k ⋅ d k) ⋅ d k)
      using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this ‹(a : F) • v = ∑ k, (a ⋅ c k) • e k›
      ‹(a : F) • v = ∑ k, ((c k ⋅ d k) ⋅ d k) • e k›
  We claim that (∀ k, c k ⋅ (a - (d k) ^ 2) = 0)
    Let k ∈ Fin n
    We have a ⋅ c k = (c k ⋅ d k) ⋅ d k
      := congrFun ‹(fun k ↦ a ⋅ c k) = (fun k ↦ (c k ⋅ d k) ⋅ d k)› k
    Then c k ⋅ (a - (d k) ^ 2) = 0
      := by rw [show c k ⋅ (a - (d k) ^ 2) =
        a ⋅ c k - (c k ⋅ d k) ⋅ d k from by ring, this]; ring
  We claim that (∀ k, c k ⋅ d k = Real.sqrt a ⋅ c k)
    Let k ∈ Fin n
    We consider the cases c k = 0 and c k ≠ 0
    Case c k = 0
      Then c k ⋅ d k = Real.sqrt a ⋅ c k
        := by rw [this]; ring
    Case c k ≠ 0
      We have c k ⋅ (a - (d k) ^ 2) = 0
        := ‹∀ k, c k ⋅ (a - (d k) ^ 2) = 0› k
      Then c k = 0 ∨ (a : F) - (d k) ^ 2 = 0 using product_zero
        := (product_zero _ _).mp this
      Then (a : F) - (d k) ^ 2 = 0
        := this.resolve_left ‹c k ≠ 0›
      We have (a : F) = (d k) ^ 2
        := by rw [show (a : F) = (a - (d k) ^ 2) + (d k) ^ 2 from by ring,
          this]; ring
      We have (a : F) = ((d k ⋅ d k : ℝ) : F) using real_cast_product
        := by rw [this, real_cast_product]; ring
      Then a = d k ⋅ d k using real_cast_injective
        := (real_cast_injective _ _).mp this
      We have 0 ≤ d k
        := (‹∀ k, 0 ≤ d k ∧ R (e k) = (d k : F) • e k› k).1
      We have (Real.sqrt a) ^ 2 = a using Arta.Almanac.Reals.sqrt_square
        := Arta.Almanac.Reals.sqrt_square ‹0 ≤ a›
      We have 0 ≤ Real.sqrt a using Arta.Almanac.Reals.sqrt_nonnegative
        := Arta.Almanac.Reals.sqrt_nonnegative ‹0 ≤ a›
      Hence d k = Real.sqrt a
        := by nlinarith
      Then c k ⋅ d k = Real.sqrt a ⋅ c k
        := by rw [this]; ring
  We claim that (∀ k, (c k ⋅ d k) • e k = (Real.sqrt a ⋅ c k) • e k)
    Let k ∈ Fin n
    Then (c k ⋅ d k) • e k = (Real.sqrt a ⋅ c k) • e k
      := by rw [‹∀ k, c k ⋅ d k = Real.sqrt a ⋅ c k› k]
  We have (∑ k, (c k ⋅ d k) • e k) = ∑ k, (Real.sqrt a ⋅ c k) • e k
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ)
      (fun k _ ↦ this k)
  Then R v = (Real.sqrt a : F) • v using combination_smul
    := by rw [‹R v = ∑ k, (c k ⋅ d k) • e k›, this,
      combination_smul, ← ‹v = ∑ k, c k • e k›]

Theorem 7.39 positive_sqrt_unique (each positive operator has only one positive square root)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is positive
  Then ∃! R : LinearMap V V, R is positive ∧ R is a square root of T
Proof
  We have T is self-adjoint ∧ ∀ a : F, a is an eigenvalue of T →
      im a = 0 ∧ 0 ≤ re a using 7.38
    := (positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T).1.mp ‹IsPositive T›
  Then ∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k) using 7.38
    := (positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T).2.1.mp this
  Choose R ∈ LinearMap V V such that R is positive ∧ R is a square root of T using 7.38
    := (positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T).2.2.1.mp this
  Choose n ∈ ℕ such that ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
    := ‹∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
        ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›
  Choose e ∈ Fin n → V such that
      IsOrthonormalBasis Set.univ e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
    := this
  Take R
  Then R is positive ∧ R is a square root of T, as desired
    := ‹IsPositive R ∧ IsSquareRoot R T›
  Let S ∈ LinearMap V V
    Suppose S is positive ∧ S is a square root of T
    We claim that (∀ k, S (e k) = R (e k))
      Let k ∈ Fin n
      Define a = re (ℳ(T, e) k k)
      We have im (ℳ(T, e) k k) = 0 ∧ 0 ≤ a
        := ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.2 k
      We have a = ℳ(T, e) k k using cast_real_part
        := cast_real_part this.1
      We have T (e k) = (a : F) • e k using diagonal_basis_action
        := by
          rw [this]
          exact diagonal_basis_action
            ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
              ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2
            ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
              ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.1 k
      We have S (e k) = (Real.sqrt a : F) • e k using positive_root_eigenvector
        := positive_root_eigenvector ‹IsFiniteDimensional V›
          ‹V ≠ {0}› ‹IsPositive S ∧ IsSquareRoot S T›
          ‹RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ a›.2 this
      We have R (e k) = (Real.sqrt a : F) • e k using positive_root_eigenvector
        := positive_root_eigenvector ‹IsFiniteDimensional V›
          ‹V ≠ {0}› ‹IsPositive R ∧ IsSquareRoot R T›
          ‹RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ a›.2 ‹T (e k) = (a : F) • e k›
      Then S (e k) = R (e k)
        := ‹S (e k) = (Real.sqrt a : F) • e k›.trans this.symm
    Then S = R, as desired using operators_equal_on_basis
      := operators_equal_on_basis
        ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e)) ∧
          ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2 this


Definition 7.40 sqrtOp (positive square root)
  Let T be a linear map from V to V
  Define sqrtOp T to be the unique R ∈ LinearMap V V such that
    (((V is finite-dimensional) ∧ T is positive) →
      R is positive ∧ R is a square root of T) ∧
    (¬ ((V is finite-dimensional) ∧ T is positive) → R = 0)
Proof of existence and uniqueness
  We consider the cases (V is finite-dimensional) ∧ T is positive
      and ¬ ((V is finite-dimensional) ∧ T is positive)
  Case (V is finite-dimensional) ∧ T is positive
    We claim that (∃! R : LinearMap V V, R is positive ∧ R is a square root of T)
      We consider the cases V = {0} and V ≠ {0}
      Case V = {0}
        We claim that (∀ S R : LinearMap V V, S = R)
          Let S, R ∈ LinearMap V V
          We claim that (∀ v : V, S v = R v)
            Let v ∈ V
            We have v ∈ V
              := True.intro
            We have v = 0
              := by rw [‹V = {0}›] at this; exact this
            Then S v = R v using 3.10
              := by rw [this, linear_map_zero, linear_map_zero]
          Then S = R using linear_map_ext
            := linear_map_ext this
        We have T is a square root of T
          := this (T ^ 2) T
        Take T
        Then T is positive ∧ T is a square root of T, as desired
          := ⟨‹IsFiniteDimensional V ∧ IsPositive T›.2,
            this⟩
        Let R ∈ LinearMap V V
          Suppose R is positive ∧ R is a square root of T
          Then R = T, as desired
            := ‹∀ S R : LinearMap V V, S = R› R T
      Case V ≠ {0}
        By 7.39, ∃! R : LinearMap V V, R is positive ∧ R is a square root of T
          := positive_sqrt_unique ‹IsFiniteDimensional V ∧ IsPositive T›.1
            this ‹IsFiniteDimensional V ∧ IsPositive T›.2
    Choose R ∈ LinearMap V V such that R is positive ∧ R is a square root of T
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (¬ ((V is finite-dimensional) ∧ T is positive) → R = 0)
      Suppose ¬ ((V is finite-dimensional) ∧ T is positive)
      Then R = 0
        := (this ‹IsFiniteDimensional V ∧ IsPositive T›).elim
    Take R
    Then (((V is finite-dimensional) ∧ T is positive) →
        R is positive ∧ R is a square root of T) ∧
        (¬ ((V is finite-dimensional) ∧ T is positive) → R = 0), as desired
      := ⟨fun _ ↦ ‹IsPositive R ∧ IsSquareRoot R T›, this⟩
    Let S ∈ LinearMap V V
      Suppose (((V is finite-dimensional) ∧ T is positive) →
          S is positive ∧ S is a square root of T) ∧
          (¬ ((V is finite-dimensional) ∧ T is positive) → S = 0)
      We have S is positive ∧ S is a square root of T
        := this.1 ‹IsFiniteDimensional V ∧ IsPositive T›
      Then S = R, as desired using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal
          ‹∃! R : LinearMap V V, IsPositive R ∧ IsSquareRoot R T›
          this ‹IsPositive R ∧ IsSquareRoot R T›
  Case ¬ ((V is finite-dimensional) ∧ T is positive)
    We claim that (((V is finite-dimensional) ∧ T is positive) →
        (0 : LinearMap V V) is positive ∧ 0 is a square root of T)
      Suppose (V is finite-dimensional) ∧ T is positive
      Then (0 : LinearMap V V) is positive ∧ 0 is a square root of T
        := (‹¬ (IsFiniteDimensional V ∧ IsPositive T)› this).elim
    Take 0
    Then (((V is finite-dimensional) ∧ T is positive) →
        (0 : LinearMap V V) is positive ∧ 0 is a square root of T) ∧
        (¬ ((V is finite-dimensional) ∧ T is positive) →
          (0 : LinearMap V V) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let S ∈ LinearMap V V
      Suppose (((V is finite-dimensional) ∧ T is positive) →
          S is positive ∧ S is a square root of T) ∧
          (¬ ((V is finite-dimensional) ∧ T is positive) → S = 0)
      Then S = 0, as desired
        := this.2 ‹¬ (IsFiniteDimensional V ∧ IsPositive T)›

Theorem 7.43 positive_inner_eq_zero (positive quadratic form vanishes only on the null space)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is positive
  Let v ∈ V
  Suppose ⟪T v, v⟫ = 0
  Then T v = 0
Proof
  Define R = sqrtOp T
  We have R is positive ∧ R is a square root of T using 7.40
    := (sqrtOp_spec T).1 ⟨‹IsFiniteDimensional V›, ‹IsPositive T›⟩
  We have R = adjoint R
    := this.1.1
  We have ⟪R (R v), v⟫ = ⟪R v, R v⟫ using 7.1
    := by rw [(adjoint_spec R).1 ‹IsFiniteDimensional V› (R v) v,
      ← this]
  We have R ^ 2 = T using 7.36
    := ‹IsPositive R ∧ IsSquareRoot R T›.2
  We have ⟪R v, R v⟫ = 0 using operator_square_apply
    := by rw [← ‹⟪R (R v), v⟫ = ⟪R v, R v⟫›,
      ← operator_square_apply, this, ‹⟪T v, v⟫ = 0›]
  We have ‖R v‖ ^ 2 = 0 using norm_square_inner and real_part_zero
    := by rw [norm_square_inner, this, real_part_zero]
  Hence ‖R v‖ = 0
    := by nlinarith
  Thus R v = 0 using 6.9
    := (norm_basic (R v)).1.mp this
  Hence T v = 0, as desired using operator_square_apply and 3.10
    := by rw [← ‹R ^ 2 = T›, operator_square_apply, this, linear_map_zero]

end Corpus.Axler
