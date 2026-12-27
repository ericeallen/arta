import Corpus.Axler.Ch7E
import ArtaReader.Almanac.ExtendedReals
import ArtaReader.Almanac.Volume

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.Sets
open Arta.Almanac.Reals (sum_real_monotone)
open scoped BigOperators Classical ENNReal

open Arta.Almanac.Identifications

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ
-- LADR 1.1, p. 2: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, p. 4: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F

section Operators

Throughout, let V be an inner product space over F
Throughout, let W be an inner product space over F

Theorem singular_vector_norm_nonnegative
  Let v ∈ V
  Then 0 ≤ ‖v‖
Proof
  We have 0 ≤ re ⟪v, v⟫
    := (InnerProductSpace.inner_product_laws.1 v).2
  By Arta.Almanac.Reals.sqrt_nonnegative, 0 ≤ ‖v‖, as desired
    := Arta.Almanac.Reals.sqrt_nonnegative this

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem singular_positive_values_bound
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Let m ∈ ℕ and s : Fin m → ℝ and s₁ ∈ ℝ
  Suppose s lists the positive singular values of T
  Suppose IsGreatest (Set.range (singularValues T)) s₁
  Then 0 ≤ s₁ ∧ ∀ k, s k ≤ s₁
Proof
  Choose j ∈ Fin (dim V) such that singularValues T j = s₁
    := ‹IsGreatest (Set.range (singularValues T)) s₁›.1
  By 7.65, ∀ k, 0 ≤ singularValues T k
    := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).1
  Hence 0 ≤ singularValues T j
    := this j
  Hence 0 ≤ s₁
    := by rw [← ‹singularValues T j = s₁›]; exact this
  Define positive = fun a : ℝ ↦ decide (0 < a)
  Choose q ∈ Fin m → Fin (dim V) such that
      q is injective ∧ (∀ k, singularValues T (q k) = s k) ∧
        ∀ i, positive (singularValues T i) = true ↔ i ∈ Set.range q,
      and call this selected using Arta.Almanac.FiniteSets.filtered_tuple_indices
    := Arta.Almanac.FiniteSets.filtered_tuple_indices ‹s lists the positive singular values of T›.2
  We claim that ∀ k, s k ≤ s₁
    Let k ∈ Fin m
    Because IsGreatest (Set.range (singularValues T)) s₁, singularValues T (q k) ≤ s₁
      := ‹IsGreatest (Set.range (singularValues T)) s₁›.2 ⟨q k, rfl⟩
    By selected, s k ≤ s₁
      := by rw [← selected.2.1 k]; exact this
  Thus 0 ≤ s₁ ∧ ∀ k, s k ≤ s₁, as desired
    := ⟨‹0 ≤ s₁›, this⟩

end

Theorem singular_vector_norm_squared
  Let v ∈ V
  Then ‖v‖ ^ 2 = re ⟪v, v⟫
Proof
  We have 0 ≤ re ⟪v, v⟫
    := (InnerProductSpace.inner_product_laws.1 v).2
  By Arta.Almanac.Reals.sqrt_square, ‖v‖ ^ 2 = re ⟪v, v⟫, as desired
    := Arta.Almanac.Reals.sqrt_square this

Theorem singular_orthonormal_norm
  Let n ∈ ℕ and e : Fin n → V and j ∈ Fin n
  Suppose e is orthonormal
  Then ‖e j‖ = 1
Proof
  Because e is orthonormal, ⟪e j, e j⟫ = 1
    := by rw [‹IsOrthonormal e› j j, ite_eq_left rfl]
  By real_part_one, re ⟪e j, e j⟫ = 1
    := by rw [this]; exact real_part_one
  By singular_vector_norm_squared, ‖e j‖ ^ 2 = 1
    := by rw [singular_vector_norm_squared (e j), this]
  By singular_vector_norm_nonnegative, 0 ≤ ‖e j‖
    := singular_vector_norm_nonnegative (e j)
  Thus ‖e j‖ = 1, as desired
    := by nlinarith

Theorem singular_eigenvector_image_norm
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Let n ∈ ℕ and e : Fin n → V and s : Fin n → ℝ
  Suppose e is orthonormal
  Suppose ∀ k, 0 ≤ s k
  Suppose ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
  Then ∀ k, ‖T (e k)‖ = s k
Proof
  Let k ∈ Fin n
  By singular_adjoint_product_inner,
      ⟪T (e k), T (e k)⟫ = ⟪(adjoint T ⋅ T) (e k), e k⟫
    := (singular_adjoint_product_inner ‹IsFiniteDimensional V› T (e k) (e k)).symm
  Then ⟪T (e k), T (e k)⟫ = (s k) ^ 2 ⋅ ⟪e k, e k⟫
    := by rw [this, ‹∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k› k]; exact InnerProductSpace.inner_product_laws.2.2.2.1 _ _ _
  Because e is orthonormal, ⟪e k, e k⟫ = 1
    := by rw [‹IsOrthonormal e› k k, ite_eq_left rfl]
  Hence ⟪T (e k), T (e k)⟫ = (s k) ^ 2 ⋅ 1
    := by rw [‹⟪T (e k), T (e k)⟫ = (s k) ^ 2 ⋅ ⟪e k, e k⟫›, this]
  We have (s k : F) ^ 2 ⋅ 1 = (s k) ^ 2
    := by ring
  Hence ⟪T (e k), T (e k)⟫ = (s k) ^ 2
    := ‹⟪T (e k), T (e k)⟫ = (s k) ^ 2 ⋅ 1›.trans this
  By real_square_real_part, re ⟪T (e k), T (e k)⟫ = (s k) ^ 2
    := by rw [this]; exact real_square_real_part (s k)
  By singular_vector_norm_squared, ‖T (e k)‖ ^ 2 = (s k) ^ 2
    := by rw [singular_vector_norm_squared (T (e k)), this]
  By singular_vector_norm_nonnegative, 0 ≤ ‖T (e k)‖
    := singular_vector_norm_nonnegative (T (e k))
  Because ∀ j, 0 ≤ s j, 0 ≤ s k
    := ‹∀ k, 0 ≤ s k› k
  Thus ‖T (e k)‖ = s k, as desired
    := by nlinarith

Theorem singular_expansion_bound
  Let T be a linear map from V to W
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W and M ∈ ℝ
  Suppose e is orthonormal
  Suppose f is orthonormal
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  Suppose ∀ k, 0 ≤ s k ∧ s k ≤ M
  Suppose 0 ≤ M
  Then ∀ v : V, ‖T v‖ ≤ M ⋅ ‖v‖
Proof
  Let v ∈ V
  Define coefficients = fun k ↦ s k ⋅ ⟪v, e k⟫
  Because ∀ u : V, T u = ∑ k, (s k ⋅ ⟪u, e k⟫) • f k, ‖T v‖ ^ 2 = ‖∑ k, coefficients k • f k‖ ^ 2
    := by rw [‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› v]
  By 6.24, ‖T v‖ ^ 2 = ∑ k, ‖coefficients k‖ ^ 2
    := by rw [this, norm_sq_orthonormal_combination ‹IsOrthonormal f› coefficients]
  We claim that ∀ k : Fin m,
      ‖coefficients k‖ ^ 2 ≤ M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
    Let k ∈ Fin m
    Because ∀ j, 0 ≤ s j ∧ s j ≤ M, 0 ≤ s k
      := (‹∀ k, 0 ≤ s k ∧ s k ≤ M› k).1
    Because ∀ j, 0 ≤ s j ∧ s j ≤ M, s k ≤ M
      := (‹∀ k, 0 ≤ s k ∧ s k ≤ M› k).2
    Hence (s k) ^ 2 ≤ M ^ 2
      := by nlinarith
    We have 0 ≤ ‖⟪v, e k⟫‖ ^ 2
      := by positivity
    By Arta.Almanac.Reals.multiply_le_right,
        (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2 ≤ M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
      := Arta.Almanac.Reals.multiply_le_right ‹(s k) ^ 2 ≤ M ^ 2› this
    By norm_real_mul_squared, ‖coefficients k‖ ^ 2 ≤ M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
      := by rw [norm_real_mul_squared]; exact this
  By Arta.Almanac.Reals.sum_real_monotone, (∑ k, ‖coefficients k‖ ^ 2) ≤ ∑ k, M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
    := Arta.Almanac.Reals.sum_real_monotone this
  By Arta.Almanac.FiniteSums.mul_sum,
      ‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ∑ k, ‖⟪v, e k⟫‖ ^ 2
    := by rw [‹‖T v‖ ^ 2 = ∑ k, ‖coefficients k‖ ^ 2›,
      Arta.Almanac.FiniteSums.mul_sum]; exact this
  By 6.26, (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2
    := bessel v ‹IsOrthonormal e›
  We have 0 ≤ M ^ 2
    := by positivity
  By Arta.Almanac.Reals.multiply_le_left,
      M ^ 2 ⋅ (∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ M ^ 2 ⋅ ‖v‖ ^ 2
    := Arta.Almanac.Reals.multiply_le_left ‹(∑ k, ‖⟪v, e k⟫‖ ^ 2) ≤ ‖v‖ ^ 2› this
  Hence ‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ‖v‖ ^ 2
    := by linarith
  By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
    := singular_vector_norm_nonnegative v
  By Arta.Almanac.Reals.multiply_nonnegative, 0 ≤ M ⋅ ‖v‖
    := Arta.Almanac.Reals.multiply_nonnegative ‹0 ≤ M› this
  Thus ‖T v‖ ≤ M ⋅ ‖v‖, as desired
    := by nlinarith only [‹‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ‖v‖ ^ 2›, ‹0 ≤ M ⋅ ‖v‖›]

Theorem 7.82 norm_apply_le_largest_singularValue (upper bound for the norm of the image)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Let s₁ ∈ ℝ
  Suppose IsGreatest (Set.range (singularValues T)) s₁
  Then ∀ v : V, ‖T v‖ ≤ s₁ ⋅ ‖v‖
Proof
  Choose s ∈ Fin (dim (range T)) → ℝ such that s lists the positive singular values of T,
      and call this values using singular_positive_list
    := singular_positive_list
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T
  Choose e ∈ Fin (dim (range T)) → V such that
      ∃ f : Fin (dim (range T)) → W,
        e is orthonormal ∧ f is orthonormal ∧
          ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
      using values and 7.70
    := singular_value_decomposition
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› values
  Choose f ∈ Fin (dim (range T)) → W such that
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition
    := ‹∃ f : Fin (dim (range T)) → W,
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  We have 0 ≤ s₁ ∧ ∀ k, s k ≤ s₁, and call this bound using values and singular_positive_values_bound
    := singular_positive_values_bound ‹IsFiniteDimensional V› values
      ‹IsGreatest (Set.range (singularValues T)) s₁›
  We claim that ∀ k, 0 ≤ s k ∧ s k ≤ s₁
    Let k ∈ Fin (dim (range T))
    By values, 0 ≤ s k
      := by linarith [values.1 k]
    By bound, 0 ≤ s k ∧ s k ≤ s₁
      := ⟨this, bound.2 k⟩
  By decomposition, bound and singular_expansion_bound,
      ∀ v : V, ‖T v‖ ≤ s₁ ⋅ ‖v‖, as desired
    := singular_expansion_bound decomposition.1 decomposition.2.1 decomposition.2.2 this bound.1

Theorem 7.85 largest_singularValue_isMax (the largest singular value is the maximum image norm)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Let s₁ ∈ ℝ
  Suppose IsGreatest (Set.range (singularValues T)) s₁
  Then IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} s₁
Proof
  We have IsGreatest (Set.range (singularValues T)) s₁, and call this greatest
    := ‹IsGreatest (Set.range (singularValues T)) s₁›
  Choose j ∈ Fin (dim V) such that singularValues T j = s₁ using greatest
    := greatest.1
  We have ∀ k, 0 ≤ singularValues T k, and call this nonnegative using 7.65
    := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).1
  By nonnegative, 0 ≤ s₁
    := by rw [← ‹singularValues T j = s₁›]; exact nonnegative j
  Choose e ∈ Fin (dim V) → V such that
      IsOrthonormalBasis V e ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k,
      and call this spectral using singular_values_eigenbasis
    := singular_values_eigenbasis ‹IsFiniteDimensional V› T
  By spectral and singular_orthonormal_norm, ‖e j‖ = 1
    := singular_orthonormal_norm j spectral.1.1
  Hence ‖e j‖ ≤ 1
    := by linarith
  By spectral, nonnegative and singular_eigenvector_image_norm, ‖T (e j)‖ = singularValues T j
    := singular_eigenvector_image_norm ‹IsFiniteDimensional V›
      spectral.1.1 nonnegative spectral.2 j
  Hence s₁ = ‖T (e j)‖
    := ‹singularValues T j = s₁›.symm.trans this.symm
  We have s₁ ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, and call this attained
    := ⟨e j, ‹‖e j‖ ≤ 1›, this⟩
  We claim that ∀ r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, r ≤ s₁
    Let r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}
    Choose v ∈ V such that ‖v‖ ≤ 1 ∧ r = ‖T v‖, and call this witness
      := ‹r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}›
    By greatest and 7.82, ‖T v‖ ≤ s₁ ⋅ ‖v‖
      := norm_apply_le_largest_singularValue
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› greatest v
    By witness and Arta.Almanac.Reals.multiply_le_left, s₁ ⋅ ‖v‖ ≤ s₁ ⋅ 1
      := Arta.Almanac.Reals.multiply_le_left witness.1 ‹0 ≤ s₁›
    By witness, r ≤ s₁
      := by rw [witness.2]; linarith
  By attained, IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} s₁, as desired
    := ⟨attained, this⟩

Theorem singular_general_norm_formula
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Let n ∈ ℕ and e : Fin n → V and s : Fin n → ℝ
  Suppose IsOrthonormalBasis V e
  Suppose ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
  Then ∀ v : V, ‖T v‖ ^ 2 = ∑ k, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
Proof
  Let v ∈ V
  Define A = (adjoint T ⋅ T)
  Define c = fun k ↦ ⟪v, e k⟫
  Define d = fun k ↦ (s k) ^ 2 ⋅ c k
  By 6.30, v = ∑ k, c k • e k
    := (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).1
  By linear_map_combination, A v = ∑ k, c k • A (e k)
    := by rw [this, linear_map_combination A e c]
  We claim that ∀ k ∈ Finset.univ, c k • A (e k) = d k • e k
    Let k ∈ (Finset.univ : Finset (Fin n))
    We have c k ⋅ (s k) ^ 2 = d k
      := by ring
    Then c k • A (e k) = d k • e k
      := by rw [‹∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k› k, ← VectorSpace.scalar_associativity, this]
  By Arta.Almanac.FiniteSums.sum_equal, A v = ∑ k, d k • e k
    := by rw [‹A v = ∑ k, c k • A (e k)›]; exact Arta.Almanac.FiniteSums.sum_equal this
  By singular_inner_combination, ⟪A v, v⟫ = ∑ k, d k ⋅ ⟪e k, v⟫
    := by rw [this]; exact singular_inner_combination e d v
  We claim that ∀ k ∈ Finset.univ,
      d k ⋅ ⟪e k, v⟫ = (s k) ^ 2 ⋅ (c k ⋅ star (c k))
    Let k ∈ (Finset.univ : Finset (Fin n))
    We have ⟪e k, v⟫ = star (c k)
      := InnerProductSpace.inner_product_laws.2.2.2.2 _ _
    Then d k ⋅ ⟪e k, v⟫ = (s k) ^ 2 ⋅ (c k ⋅ star (c k))
      := by rw [this]; ring
  By Arta.Almanac.FiniteSums.sum_equal,
      ⟪A v, v⟫ = ∑ k, (s k) ^ 2 ⋅ (c k ⋅ star (c k))
    := by rw [‹⟪A v, v⟫ = ∑ k, d k ⋅ ⟪e k, v⟫›]; exact Arta.Almanac.FiniteSums.sum_equal this
  By singular_adjoint_product_inner,
      ⟪T v, T v⟫ = ∑ k, (s k) ^ 2 ⋅ (c k ⋅ star (c k))
    := by rw [← singular_adjoint_product_inner ‹IsFiniteDimensional V› T v v]; exact this
  Hence re ⟪T v, T v⟫ = re (∑ k, (s k) ^ 2 ⋅ (c k ⋅ star (c k)))
    := congrArg RCLike.re this
  By real_part_sum, re ⟪T v, T v⟫ =
      ∑ k, re ((s k) ^ 2 ⋅ (c k ⋅ star (c k)))
    := by rw [this, real_part_sum]
  We claim that ∀ k ∈ Finset.univ,
      re ((s k) ^ 2 ⋅ (c k ⋅ star (c k))) = (s k) ^ 2 ⋅ ‖c k‖ ^ 2
    Let k ∈ (Finset.univ : Finset (Fin n))
    By real_square_conjugate_product, re ((s k) ^ 2 ⋅ (c k ⋅ star (c k))) =
        (s k) ^ 2 ⋅ ‖c k‖ ^ 2
      := real_square_conjugate_product (s k) (c k)
  By Arta.Almanac.FiniteSums.sum_equal,
      re ⟪T v, T v⟫ = ∑ k, (s k) ^ 2 ⋅ ‖c k‖ ^ 2
    := by rw [‹RCLike.re ⟪T v, T v⟫ = ∑ k, RCLike.re ((s k) ^ 2 ⋅ (c k ⋅ star (c k)))›]; exact Arta.Almanac.FiniteSums.sum_equal this
  By singular_vector_norm_squared, ‖T v‖ ^ 2 = ∑ k, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2, as desired
    := by rw [singular_vector_norm_squared (T v)]; exact this

Theorem singular_general_norm_bound
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Let n ∈ ℕ and e : Fin n → V and s : Fin n → ℝ and M ∈ ℝ
  Suppose IsOrthonormalBasis V e
  Suppose ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
  Suppose ∀ k, 0 ≤ s k ∧ s k ≤ M
  Suppose 0 ≤ M
  Then ∀ v : V, ‖T v‖ ≤ M ⋅ ‖v‖
Proof
  Let v ∈ V
  By singular_general_norm_formula,
      ‖T v‖ ^ 2 = ∑ k, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
    := singular_general_norm_formula ‹IsFiniteDimensional V› ‹IsOrthonormalBasis V e› ‹∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k› v
  We claim that ∀ k : Fin n, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2 ≤ M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
    Let k ∈ Fin n
    Because ∀ j, 0 ≤ s j ∧ s j ≤ M, (s k) ^ 2 ≤ M ^ 2
      := by nlinarith [‹∀ k, 0 ≤ s k ∧ s k ≤ M› k]
    We have 0 ≤ ‖⟪v, e k⟫‖ ^ 2
      := by positivity
    By Arta.Almanac.Reals.multiply_le_right,
        (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2 ≤ M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
      := Arta.Almanac.Reals.multiply_le_right ‹(s k) ^ 2 ≤ M ^ 2› this
  By Arta.Almanac.Reals.sum_real_monotone,
      (∑ k, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2) ≤ ∑ k, M ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2
    := Arta.Almanac.Reals.sum_real_monotone this
  By Arta.Almanac.FiniteSums.mul_sum,
      ‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ∑ k, ‖⟪v, e k⟫‖ ^ 2
    := by rw [‹‖T v‖ ^ 2 = ∑ k, (s k) ^ 2 ⋅ ‖⟪v, e k⟫‖ ^ 2›,
      Arta.Almanac.FiniteSums.mul_sum]; exact this
  By 6.30, ‖v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫‖ ^ 2
    := (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).2.1
  Hence ‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ‖v‖ ^ 2
    := by rw [this]; exact ‹‖T v‖ ^ 2 ≤ M ^ 2 ⋅ ∑ k, ‖⟪v, e k⟫‖ ^ 2›
  By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
    := singular_vector_norm_nonnegative v
  By Arta.Almanac.Reals.multiply_nonnegative, 0 ≤ M ⋅ ‖v‖
    := Arta.Almanac.Reals.multiply_nonnegative ‹0 ≤ M› this
  Thus ‖T v‖ ≤ M ⋅ ‖v‖, as desired
    := by nlinarith

Theorem singular_general_norm_maximum
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Then ∃ M : ℝ, IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} M
Proof
  We consider the cases V = {0} and V ≠ {0}
  Case V = {0}
    We claim that ∀ v : V, T v = 0, and call this zero_map
      Let v ∈ V
      We have v ∈ ({0} : Set V)
        := by rw [← ‹V = {0}›]; exact True.intro
      Hence v = 0
        := this
      By 3.10, T v = 0
        := by rw [this]; exact linear_map_zero T
    By 6.9, ‖(0 : V)‖ = 0
      := (norm_basic 0).1.mpr rfl
    Hence ‖(0 : V)‖ ≤ 1
      := by linarith
    By zero_map and 6.9, ‖T 0‖ = 0
      := by rw [zero_map 0]; exact (norm_basic 0).1.mpr rfl
    We have 0 ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, and call this attained
      := ⟨0, ‹‖(0 : V)‖ ≤ 1›, this.symm⟩
    We claim that ∀ r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, r ≤ 0
      Let r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}
      Choose v ∈ V such that ‖v‖ ≤ 1 ∧ r = ‖T v‖, and call this witness
        := ‹r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}›
      By zero_map and 6.9, ‖T v‖ = 0
        := by rw [zero_map v]; exact (norm_basic 0).1.mpr rfl
      By witness, r ≤ 0
        := by linarith [witness.2]
    Take 0
    By attained, IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} 0, as desired
      := ⟨attained, this⟩
  Case V ≠ {0}
    We claim that 0 < dim V, and call this positive_dimension
      Suppose for a contradiction that ¬ 0 < dim V
      Hence dim V = 0
        := by omega
      By finite_dimension_zero, V = {0}
        := finite_dimension_zero ‹IsFiniteDimensional V› this
      This is a contradiction
    Choose j ∈ Fin (dim V) such that j.val = 0
        using positive_dimension
      := ⟨⟨0, positive_dimension⟩, rfl⟩
    Define M = singularValues T j
    We have ∀ k, 0 ≤ singularValues T k using 7.65
      := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).1
    We have ∀ i k, i ≤ k → singularValues T k ≤ singularValues T i using 7.65
      := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).2.1
    We have (∀ k, 0 ≤ singularValues T k) ∧
        (∀ i k, i ≤ k → singularValues T k ≤ singularValues T i), and call this values
      := ⟨‹∀ k, 0 ≤ singularValues T k›, this⟩
    We claim that ∀ k, 0 ≤ singularValues T k ∧ singularValues T k ≤ M, and call this bounds
      Let k ∈ Fin (dim V)
      We have j ≤ k
        := by omega
      By values, singularValues T k ≤ M
        := values.2 j k this
      By values, 0 ≤ singularValues T k ∧ singularValues T k ≤ M
        := ⟨values.1 k, this⟩
    By values, 0 ≤ M
      := values.1 j
    Choose e ∈ Fin (dim V) → V such that
        IsOrthonormalBasis V e ∧
          ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k,
        and call this spectral using singular_values_eigenbasis
      := singular_values_eigenbasis ‹IsFiniteDimensional V› T
    We have ∀ v : V, ‖T v‖ ≤ M ⋅ ‖v‖, and call this norm_bound
        using spectral, bounds and singular_general_norm_bound
      := singular_general_norm_bound ‹IsFiniteDimensional V›
        spectral.1 spectral.2 bounds ‹0 ≤ M›
    By spectral and singular_orthonormal_norm, ‖e j‖ = 1
      := singular_orthonormal_norm j spectral.1.1
    Hence ‖e j‖ ≤ 1
      := by linarith
    By spectral, values and singular_eigenvector_image_norm, ‖T (e j)‖ = M
      := singular_eigenvector_image_norm ‹IsFiniteDimensional V›
        spectral.1.1 values.1 spectral.2 j
    We have M ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, and call this attained
      := ⟨e j, ‹‖e j‖ ≤ 1›, this.symm⟩
    We claim that ∀ r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, r ≤ M
      Let r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}
      Choose v ∈ V such that ‖v‖ ≤ 1 ∧ r = ‖T v‖, and call this witness
        := ‹r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}›
      By norm_bound, ‖T v‖ ≤ M ⋅ ‖v‖
        := norm_bound v
      By witness and Arta.Almanac.Reals.multiply_le_left, M ⋅ ‖v‖ ≤ M ⋅ 1
        := Arta.Almanac.Reals.multiply_le_left witness.1 ‹0 ≤ M›
      By witness, r ≤ M
        := by rw [witness.2]; linarith
    Take M
    By attained, IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} M, as desired
      := ⟨attained, this⟩

Definition 7.86 linearMapNorm (norm of a linear map)
  Let T be a linear map from V to W
  Define linearMapNorm T to be the unique r ∈ ℝ such that
    ((V is finite-dimensional) →
      IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} r) ∧
    (¬ (V is finite-dimensional) → r = 0)
Proof of existence and uniqueness
  We consider the cases V is finite-dimensional and ¬ (V is finite-dimensional)
  Case V is finite-dimensional
    Choose r ∈ ℝ such that IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} r,
        and call this greatest using singular_general_norm_maximum
      := singular_general_norm_maximum ‹IsFiniteDimensional V› T
    We claim that ¬ (V is finite-dimensional) → r = 0
      Suppose ¬ (V is finite-dimensional)
      Thus r = 0, as desired
        := (this ‹IsFiniteDimensional V›).elim
    Take r
    By greatest, ((V is finite-dimensional) →
        IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} r) ∧
        (¬ (V is finite-dimensional) → r = 0), as desired
      := ⟨fun _ ↦ greatest, this⟩
    Let q ∈ ℝ
      Suppose ((V is finite-dimensional) →
          IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} q) ∧
          (¬ (V is finite-dimensional) → q = 0), and call this specified
      We have IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} q,
          and call this other using specified
        := specified.1 ‹IsFiniteDimensional V›
      By greatest and other, q ≤ r
        := greatest.2 other.1
      By greatest and other, r ≤ q
        := other.2 greatest.1
      Thus q = r, as desired
        := by linarith
  Case ¬ (V is finite-dimensional)
    We claim that (V is finite-dimensional) →
        IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} 0
      Suppose V is finite-dimensional
      Thus IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} 0, as desired
        := (‹¬ IsFiniteDimensional V› this).elim
    Take 0
    Then ((V is finite-dimensional) →
        IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} 0) ∧
        (¬ (V is finite-dimensional) → (0 : ℝ) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let q ∈ ℝ
      Suppose ((V is finite-dimensional) →
          IsGreatest {s : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ s = ‖T v‖} q) ∧
          (¬ (V is finite-dimensional) → q = 0), and call this specified
      By specified, q = 0, as desired
        := specified.2 ‹¬ IsFiniteDimensional V›

noncomputable instance linearMapNormInstance {F : RealOrComplex} {V W : Type*}
    [InnerProductSpace V F] [InnerProductSpace W F] : Norm (LinearMap V W) :=
  ⟨linearMapNorm⟩

Theorem singular_norm_positive
  Let v ∈ V
  Suppose v ≠ 0
  Then 0 < ‖v‖
Proof
  By 6.9, ‖v‖ = 0 ↔ v = 0
    := (norm_basic v).1
  Hence ‖v‖ ≠ 0
    := mt this.mp ‹v ≠ 0›
  By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
    := singular_vector_norm_nonnegative v
  Suppose for a contradiction that ¬ 0 < ‖v‖
  Hence ‖v‖ = 0
    := by linarith
  This is a contradiction

Theorem singular_unit_normalization
  Let v ∈ V
  Suppose 0 < ‖v‖
  Then ‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1 ∧
    v = (‖v‖ : F) • (((1 / ‖v‖ : ℝ) : F) • v)
Proof
  We have ‖v‖ ≠ 0
    := by linarith
  We have (0 : ℝ) ≤ 1
    := by norm_num
  By Arta.Almanac.Reals.divide_nonnegative, 0 ≤ 1 / ‖v‖
    := Arta.Almanac.Reals.divide_nonnegative this ‹0 < ‖v‖›
  By scalar_norm_real, ‖((1 / ‖v‖ : ℝ) : F)‖ = 1 / ‖v‖
    := scalar_norm_real this
  By 6.9, ‖((1 / ‖v‖ : ℝ) : F) • v‖ = ‖((1 / ‖v‖ : ℝ) : F)‖ ⋅ ‖v‖
    := (norm_basic v).2 _
  Hence ‖((1 / ‖v‖ : ℝ) : F) • v‖ = (1 / ‖v‖) ⋅ ‖v‖
    := by rw [this, ‹‖((1 / ‖v‖ : ℝ) : F)‖ = 1 / ‖v‖›]
  By Arta.Almanac.Reals.divide_multiply_cancel, (1 / ‖v‖) ⋅ ‖v‖ = 1
    := Arta.Almanac.Reals.divide_multiply_cancel 1 ‹‖v‖ ≠ 0›
  Hence ‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1
    := ‹‖((1 / ‖v‖ : ℝ) : F) • v‖ = (1 / ‖v‖) ⋅ ‖v‖›.trans this
  We have ‖v‖ ⋅ (1 / ‖v‖) = (1 / ‖v‖) ⋅ ‖v‖
    := by ring
  Hence ‖v‖ ⋅ (1 / ‖v‖) = 1
    := this.trans ‹(1 / ‖v‖) ⋅ ‖v‖ = 1›
  By real_cast_product, (‖v‖ : F) ⋅ ((1 / ‖v‖ : ℝ) : F) = ((1 : ℝ) : F)
    := by rw [← real_cast_product, this]
  By real_cast_one, (‖v‖ : F) ⋅ ((1 / ‖v‖ : ℝ) : F) = 1
    := ‹‖v‖ ⋅ (1 / ‖v‖ : ℝ) = ((1 : ℝ) : F)›.trans real_cast_one
  We have (‖v‖ : F) • (((1 / ‖v‖ : ℝ) : F) • v) = v
    := by rw [← VectorSpace.scalar_associativity, this]; exact VectorSpace.multiplicative_identity v
  Thus ‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1 ∧
      v = (‖v‖ : F) • (((1 / ‖v‖ : ℝ) : F) • v), as desired
    := ⟨‹‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1›, this.symm⟩

Theorem 7.87 norm_linearMap_basic (basic properties of norms of linear maps)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Then the following hold:
    (a) 0 ≤ ‖T‖;
    (b) ‖T‖ = 0 ↔ T = 0;
    (c) ∀ a : F, ‖a • T‖ = ‖a‖ ⋅ ‖T‖;
    (d) ∀ S : LinearMap V W, ‖S + T‖ ≤ ‖S‖ + ‖T‖
Proof of (a), (b), (c) and (d)
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} ‖T‖,
      and call this maximal using 7.86
    := (linearMapNorm_spec T).1 ‹IsFiniteDimensional V›
  (a) Choose v ∈ V such that ‖v‖ ≤ 1 ∧ ‖T‖ = ‖T v‖, and call this attained using maximal
    := maximal.1
  By singular_vector_norm_nonnegative, 0 ≤ ‖T v‖
    := singular_vector_norm_nonnegative (T v)
  By attained, 0 ≤ ‖T‖, as desired
    := by rw [attained.2]; exact this
  (b) We claim that (‖T‖ = 0 → T = 0), and call this forward
    Suppose ‖T‖ = 0
    We claim that ∀ v : V, ‖v‖ ≤ 1 → T v = 0, and call this unit_zero
      Let v ∈ V
      Suppose ‖v‖ ≤ 1
      By maximal, ‖T v‖ ≤ ‖T‖
        := maximal.2 ⟨v, this, rfl⟩
      By singular_vector_norm_nonnegative, 0 ≤ ‖T v‖
        := singular_vector_norm_nonnegative (T v)
      Hence ‖T v‖ = 0
        := by linarith
      By 6.9, T v = 0, as desired
        := (norm_basic (T v)).1.mp this
    We claim that ∀ u : V, T u = (0 : LinearMap V W) u
      Let u ∈ V
      We claim that T u = 0
        We consider the cases u = 0 and u ≠ 0
        Case u = 0
          By linear_map_zero, T u = 0, as desired
            := by rw [this]; exact linear_map_zero T
        Case u ≠ 0
          By singular_norm_positive, 0 < ‖u‖
            := singular_norm_positive ‹u ≠ 0›
          By singular_unit_normalization, ‖((1 / ‖u‖ : ℝ) : F) • u‖ = 1 ∧
              u = (‖u‖ : F) • (((1 / ‖u‖ : ℝ) : F) • u)
            := singular_unit_normalization this
          Define v = ((1 / ‖u‖ : ℝ) : F) • u
          We have ‖v‖ ≤ 1
            := by linarith [this.1]
          By unit_zero, T v = 0
            := unit_zero v this
          We have u = (‖u‖ : F) • v
            := ‹‖((1 / ‖u‖ : ℝ) : F) • u‖ = 1 ∧
              u = (‖u‖ : F) • (((1 / ‖u‖ : ℝ) : F) • u)›.2
          Hence T u = (‖u‖ : F) • T v
            := by rw [← LinearMap.homogeneity T _ _]; exact congrArg T this
          Thus T u = 0 using smul_zero
            := by rw [this, ‹T v = 0›]; exact smul_zero _
      Thus T u = (0 : LinearMap V W) u using map_zero_apply
        := by rw [map_zero_apply u]; exact this
    By linear_map_ext, T = 0, as desired
      := linear_map_ext this
  We claim that T = 0 → ‖T‖ = 0, and call this backward
    Suppose T = 0
    Choose v ∈ V such that ‖v‖ ≤ 1 ∧ ‖T‖ = ‖T v‖, and call this attained using maximal
      := maximal.1
    By map_zero_apply, T v = 0
      := by rw [‹T = 0›]; exact map_zero_apply v
    By 6.9, ‖T v‖ = 0
      := (norm_basic (T v)).1.mpr this
    By attained, ‖T‖ = 0, as desired
      := attained.2.trans this
  By forward and backward, ‖T‖ = 0 ↔ T = 0
    := ⟨forward, backward⟩
  (c) Let a ∈ F
  By scalar_norm_nonnegative, 0 ≤ ‖a‖
    := scalar_norm_nonnegative a
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖(a • T) v‖} ‖a • T‖,
      and call this scaled_maximal using 7.86
    := (linearMapNorm_spec (a • T)).1 ‹IsFiniteDimensional V›
  Choose v ∈ V such that ‖v‖ ≤ 1 ∧ ‖a • T‖ = ‖(a • T) v‖,
      and call this attained using scaled_maximal
    := scaled_maximal.1
  By maximal and attained, ‖T v‖ ≤ ‖T‖
    := maximal.2 ⟨v, attained.1, rfl⟩
  By Arta.Almanac.Reals.multiply_le_left, ‖a‖ ⋅ ‖T v‖ ≤ ‖a‖ ⋅ ‖T‖
    := Arta.Almanac.Reals.multiply_le_left this ‹0 ≤ ‖a‖›
  By map_smul_apply and 6.9, ‖(a • T) v‖ = ‖a‖ ⋅ ‖T v‖
    := by rw [map_smul_apply]; exact (norm_basic (T v)).2 a
  Hence ‖a • T‖ ≤ ‖a‖ ⋅ ‖T‖
    := by rw [attained.2, this]; exact ‹‖a‖ ⋅ ‖T v‖ ≤ ‖a‖ ⋅ ‖T‖›
  Choose u ∈ V such that ‖u‖ ≤ 1 ∧ ‖T‖ = ‖T u‖,
      and call this attained_original using maximal
    := maximal.1
  By scaled_maximal and attained_original, ‖(a • T) u‖ ≤ ‖a • T‖
    := scaled_maximal.2 ⟨u, attained_original.1, rfl⟩
  By map_smul_apply and 6.9, ‖(a • T) u‖ = ‖a‖ ⋅ ‖T u‖
    := by rw [map_smul_apply]; exact (norm_basic (T u)).2 a
  Hence ‖a‖ ⋅ ‖T‖ ≤ ‖a • T‖
    := by rw [attained_original.2, ← this]; exact ‹‖(a • T) u‖ ≤ ‖a • T‖›
  Thus ‖a • T‖ = ‖a‖ ⋅ ‖T‖, as desired
    := by linarith only [‹‖a • T‖ ≤ ‖a‖ ⋅ ‖T‖›, ‹‖a‖ ⋅ ‖T‖ ≤ ‖a • T‖›]
  (d) Let S
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖S v‖} ‖S‖,
      and call this maximal_S using 7.86
    := (linearMapNorm_spec S).1 ‹IsFiniteDimensional V›
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖(S + T) v‖} ‖S + T‖,
      and call this maximal_sum using 7.86
    := (linearMapNorm_spec (S + T)).1 ‹IsFiniteDimensional V›
  Choose v ∈ V such that ‖v‖ ≤ 1 ∧ ‖S + T‖ = ‖(S + T) v‖,
      and call this attained using maximal_sum
    := maximal_sum.1
  By maximal_S and attained, ‖S v‖ ≤ ‖S‖
    := maximal_S.2 ⟨v, attained.1, rfl⟩
  By maximal and attained, ‖T v‖ ≤ ‖T‖
    := maximal.2 ⟨v, attained.1, rfl⟩
  By 6.17, ‖S v + T v‖ ≤ ‖S v‖ + ‖T v‖
    := (triangle_inequality (S v) (T v)).1
  By map_add_apply, ‖S + T‖ = ‖S v + T v‖
    := by rw [attained.2, map_add_apply]
  Thus ‖S + T‖ ≤ ‖S‖ + ‖T‖, as desired
    := by linarith


Theorem 7.88 norm_linearMap_formulas (alternative formulas for the norm)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Then the following hold:
    (a) IsGreatest (Set.range (singularValues T)) ‖T‖;
    (b) IsGreatest {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖} ‖T‖;
    (c) IsLeast {c : ℝ | ∀ v : V, ‖T v‖ ≤ c ⋅ ‖v‖} ‖T‖
Proof of (a), (b) and (c)
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} ‖T‖,
      and call this maximal using 7.86
    := (linearMapNorm_spec T).1 ‹IsFiniteDimensional V›
  We claim that 0 < dim V, and call this positive_dimension
    Suppose for a contradiction that ¬ 0 < dim V
    Hence dim V = 0
      := by omega
    By finite_dimension_zero, V = {0}
      := finite_dimension_zero ‹IsFiniteDimensional V› this
    This is a contradiction
  Choose j ∈ Fin (dim V) such that j.val = 0 using positive_dimension
    := ⟨⟨0, positive_dimension⟩, rfl⟩
  We have ∀ i k, i ≤ k → singularValues T k ≤ singularValues T i, and call this decreasing using 7.65
    := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).2.1
  We claim that ∀ r ∈ Set.range (singularValues T), r ≤ singularValues T j
    Let r ∈ Set.range (singularValues T)
    Choose k ∈ Fin (dim V) such that singularValues T k = r
      := ‹r ∈ Set.range (singularValues T)›
    We have j ≤ k
      := by omega
    By decreasing, singularValues T k ≤ singularValues T j
      := decreasing j k this
    Thus r ≤ singularValues T j, as desired
      := by rw [← ‹singularValues T k = r›]; exact this
  We have IsGreatest (Set.range (singularValues T)) (singularValues T j), and call this largest
    := ⟨⟨j, rfl⟩, this⟩
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} (singularValues T j),
      and call this same_maximum using largest and 7.85
    := largest_singularValue_isMax
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› largest
  By maximal and same_maximum, ‖T‖ ≤ singularValues T j
    := same_maximum.2 maximal.1
  By maximal and same_maximum, singularValues T j ≤ ‖T‖
    := maximal.2 same_maximum.1
  Hence ‖T‖ = singularValues T j, and call this norm_value
    := by linarith
  (a) By largest and norm_value, IsGreatest (Set.range (singularValues T)) ‖T‖
    := by rw [norm_value]; exact largest
  (b) Choose v ∈ V such that ‖v‖ ≤ 1 ∧ ‖T‖ = ‖T v‖, and call this attained using maximal
    := maximal.1
  We claim that ∃ u : V, ‖u‖ = 1 ∧ ‖T‖ = ‖T u‖, and call this unit_attained
    We consider the cases v = 0 and v ≠ 0
    Case v = 0
      By linear_map_zero, T v = 0
        := by rw [this]; exact linear_map_zero T
      By 6.9, ‖T v‖ = 0
        := (norm_basic (T v)).1.mpr this
      By attained, ‖T‖ = 0
        := attained.2.trans this
      Choose e ∈ Fin (dim V) → V such that
          IsOrthonormalBasis V e ∧
            ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k,
          and call this spectral using singular_values_eigenbasis
        := singular_values_eigenbasis ‹IsFiniteDimensional V› T
      By spectral and singular_orthonormal_norm, ‖e j‖ = 1
        := singular_orthonormal_norm j spectral.1.1
      Hence ‖e j‖ ≤ 1
        := by linarith
      By maximal, ‖T (e j)‖ ≤ ‖T‖
        := maximal.2 ⟨e j, this, rfl⟩
      By singular_vector_norm_nonnegative, 0 ≤ ‖T (e j)‖
        := singular_vector_norm_nonnegative (T (e j))
      Hence ‖T‖ = ‖T (e j)‖
        := by linarith only [‹‖T‖ = 0›, ‹‖T (e j)‖ ≤ ‖T‖›, ‹0 ≤ ‖T (e j)‖›]
      Take e j
      Then ‖e j‖ = 1 ∧ ‖T‖ = ‖T (e j)‖, as desired
        := ⟨‹‖e j‖ = 1›, this⟩
    Case v ≠ 0
      By singular_norm_positive, 0 < ‖v‖
        := singular_norm_positive ‹v ≠ 0›
      We have ‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1 ∧
          v = (‖v‖ : F) • (((1 / ‖v‖ : ℝ) : F) • v), and call this normalized
          using singular_unit_normalization
        := singular_unit_normalization this
      Define u = ((1 / ‖v‖ : ℝ) : F) • v
      By normalized, ‖u‖ ≤ 1
        := by linarith [normalized.1]
      By maximal, ‖T u‖ ≤ ‖T‖
        := maximal.2 ⟨u, this, rfl⟩
      By normalized, T v = (‖v‖ : F) • T u
        := by rw [← LinearMap.homogeneity T _ _]; exact congrArg T normalized.2
      By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
        := singular_vector_norm_nonnegative v
      By scalar_norm_real, ‖(‖v‖ : F)‖ = ‖v‖
        := scalar_norm_real this
      By 6.9, ‖T v‖ = ‖v‖ ⋅ ‖T u‖
        := by rw [‹T v = (‖v‖ : F) • T u›, (norm_basic (T u)).2, this]
      By singular_vector_norm_nonnegative, 0 ≤ ‖T u‖
        := singular_vector_norm_nonnegative (T u)
      By attained and Arta.Almanac.Reals.multiply_le_right, ‖v‖ ⋅ ‖T u‖ ≤ 1 ⋅ ‖T u‖
        := Arta.Almanac.Reals.multiply_le_right attained.1 this
      By attained, ‖T‖ = ‖T u‖
        := by linarith [attained.2]
      Take u
      By normalized, ‖u‖ = 1 ∧ ‖T‖ = ‖T u‖, as desired
        := ⟨normalized.1, this⟩
  We claim that ∀ r ∈ {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖}, r ≤ ‖T‖
    Let r ∈ {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖}
    Choose u ∈ V such that ‖u‖ = 1 ∧ r = ‖T u‖, and call this witness
      := ‹r ∈ {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖}›
    By witness, ‖u‖ ≤ 1
      := by linarith [witness.1]
    By maximal and witness, r ≤ ‖T‖, as desired
      := maximal.2 ⟨u, this, witness.2⟩
  By unit_attained, IsGreatest {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖} ‖T‖
    := ⟨unit_attained, this⟩
  (c) We claim that (∀ v : V, ‖T v‖ ≤ ‖T‖ ⋅ ‖v‖), and call this global_bound
    Let v ∈ V
    We consider the cases v = 0 and v ≠ 0
    Case v = 0
      By linear_map_zero, T v = 0
        := by rw [this]; exact linear_map_zero T
      By 6.9, ‖T v‖ = 0
        := (norm_basic (T v)).1.mpr this
      By 6.9, ‖v‖ = 0
        := (norm_basic v).1.mpr ‹v = 0›
      Thus ‖T v‖ ≤ ‖T‖ ⋅ ‖v‖, as desired
        := by rw [this, ‹‖T v‖ = 0›]; nlinarith
    Case v ≠ 0
      By singular_norm_positive, 0 < ‖v‖
        := singular_norm_positive ‹v ≠ 0›
      We have ‖((1 / ‖v‖ : ℝ) : F) • v‖ = 1 ∧
          v = (‖v‖ : F) • (((1 / ‖v‖ : ℝ) : F) • v), and call this normalized
          using singular_unit_normalization
        := singular_unit_normalization this
      Define u = ((1 / ‖v‖ : ℝ) : F) • v
      By normalized, ‖u‖ ≤ 1
        := by linarith [normalized.1]
      By maximal, ‖T u‖ ≤ ‖T‖
        := maximal.2 ⟨u, this, rfl⟩
      By normalized, T v = (‖v‖ : F) • T u
        := by rw [← LinearMap.homogeneity T _ _]; exact congrArg T normalized.2
      By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
        := singular_vector_norm_nonnegative v
      By scalar_norm_real, ‖(‖v‖ : F)‖ = ‖v‖
        := scalar_norm_real this
      By 6.9, ‖T v‖ = ‖v‖ ⋅ ‖T u‖
        := by rw [‹T v = (‖v‖ : F) • T u›, (norm_basic (T u)).2, this]
      By Arta.Almanac.Reals.multiply_le_left, ‖v‖ ⋅ ‖T u‖ ≤ ‖v‖ ⋅ ‖T‖
        := Arta.Almanac.Reals.multiply_le_left ‹‖T u‖ ≤ ‖T‖› ‹0 ≤ ‖v‖›
      We have ‖v‖ ⋅ ‖T‖ = ‖T‖ ⋅ ‖v‖
        := by ring
      Thus ‖T v‖ ≤ ‖T‖ ⋅ ‖v‖, as desired
        := by rw [‹‖T v‖ = ‖v‖ ⋅ ‖T u‖›, ← this]; exact ‹‖v‖ ⋅ ‖T u‖ ≤ ‖v‖ ⋅ ‖T‖›
  We claim that ∀ c ∈ {c : ℝ | ∀ v : V, ‖T v‖ ≤ c ⋅ ‖v‖}, ‖T‖ ≤ c
    Let c ∈ {c : ℝ | ∀ v : V, ‖T v‖ ≤ c ⋅ ‖v‖}
    Choose u ∈ V such that ‖u‖ = 1 ∧ ‖T‖ = ‖T u‖, and call this witness using (b)
      := ‹IsGreatest {r : ℝ | ∃ v : V, ‖v‖ = 1 ∧ r = ‖T v‖} ‖T‖›.1
    We have ‖T u‖ ≤ c ⋅ ‖u‖
      := ‹c ∈ {c : ℝ | ∀ v : V, ‖T v‖ ≤ c ⋅ ‖v‖}› u
    By witness, c ⋅ ‖u‖ = c
      := by rw [witness.1]; ring
    By witness, ‖T‖ ≤ c, as desired
      := by linarith [witness.2]
  By global_bound, IsLeast {c : ℝ | ∀ v : V, ‖T v‖ ≤ c ⋅ ‖v‖} ‖T‖, as desired
    := ⟨global_bound, this⟩

Theorem 7.89 norm_apply_le_norm_mul (norm bound for every vector)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Then ∀ v : V, ‖T v‖ ≤ ‖T‖ ⋅ ‖v‖
Proof
  By 7.88, ∀ v : V, ‖T v‖ ≤ ‖T‖ ⋅ ‖v‖, as desired
    := (norm_linearMap_formulas
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.2.1

Theorem singular_norm_adjoint_le
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Then ‖adjoint T‖ ≤ ‖T‖
Proof
  We claim that ∀ w : W, ‖adjoint T w‖ ≤ ‖T‖ ⋅ ‖w‖, and call this bound
    Let w ∈ W
    By 7.1, ⟪T (adjoint T w), w⟫ = ⟪adjoint T w, adjoint T w⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› (adjoint T w) w
    By singular_vector_norm_squared,
        ‖adjoint T w‖ ^ 2 = re ⟪T (adjoint T w), w⟫
      := by rw [singular_vector_norm_squared (adjoint T w), this]
    By real_part_le_norm, re ⟪T (adjoint T w), w⟫ ≤ ‖⟪T (adjoint T w), w⟫‖
      := real_part_le_norm _
    By 6.14, ‖⟪T (adjoint T w), w⟫‖ ≤ ‖T (adjoint T w)‖ ⋅ ‖w‖
      := (cauchy_schwarz (T (adjoint T w)) w).1
    By 7.89, ‖T (adjoint T w)‖ ≤ ‖T‖ ⋅ ‖adjoint T w‖
      := norm_apply_le_norm_mul
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T (adjoint T w)
    By singular_vector_norm_nonnegative, 0 ≤ ‖w‖
      := singular_vector_norm_nonnegative w
    By Arta.Almanac.Reals.multiply_le_right,
        ‖T (adjoint T w)‖ ⋅ ‖w‖ ≤ (‖T‖ ⋅ ‖adjoint T w‖) ⋅ ‖w‖
      := Arta.Almanac.Reals.multiply_le_right ‹‖T (adjoint T w)‖ ≤ ‖T‖ ⋅ ‖adjoint T w‖› this
    Hence ‖adjoint T w‖ ^ 2 ≤ (‖T‖ ⋅ ‖adjoint T w‖) ⋅ ‖w‖
      := by linarith
    By 7.87, 0 ≤ ‖T‖
      := (norm_linearMap_basic
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T).1
    By Arta.Almanac.Reals.multiply_nonnegative, 0 ≤ ‖T‖ ⋅ ‖w‖
      := Arta.Almanac.Reals.multiply_nonnegative this ‹0 ≤ ‖w‖›
    We consider the cases adjoint T w = 0 and adjoint T w ≠ 0
    Case adjoint T w = 0
      By 6.9, ‖adjoint T w‖ = 0
        := (norm_basic (adjoint T w)).1.mpr this
      Thus ‖adjoint T w‖ ≤ ‖T‖ ⋅ ‖w‖, as desired
        := by linarith
    Case adjoint T w ≠ 0
      By singular_norm_positive, 0 < ‖adjoint T w‖
        := singular_norm_positive this
      Thus ‖adjoint T w‖ ≤ ‖T‖ ⋅ ‖w‖, as desired
        := by nlinarith only [‹‖adjoint T w‖ ^ 2 ≤ (‖T‖ ⋅ ‖adjoint T w‖) ⋅ ‖w‖›,
          ‹0 < ‖adjoint T w‖›]
  We have IsLeast {c : ℝ | ∀ w : W, ‖adjoint T w‖ ≤ c ⋅ ‖w‖} ‖adjoint T‖ using 7.88
    := (norm_linearMap_formulas
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› (adjoint T)).2.2
  By bound, ‖adjoint T‖ ≤ ‖T‖, as desired
    := this.2 bound

Theorem 7.91 norm_adjoint (norm of the adjoint)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Then ‖adjoint T‖ = ‖T‖
Proof
  By singular_norm_adjoint_le, ‖adjoint T‖ ≤ ‖T‖
    := singular_norm_adjoint_le
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T
  By singular_norm_adjoint_le, ‖adjoint (adjoint T)‖ ≤ ‖adjoint T‖
    := singular_norm_adjoint_le
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› (adjoint T)
  By 7.5, adjoint (adjoint T) = T
    := (adjoint_properties (U := V)
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional V› T).2.2.1
  Hence ‖adjoint (adjoint T)‖ = ‖T‖
    := congrArg (fun S : LinearMap V W ↦ ‖S‖) this
  Hence ‖T‖ ≤ ‖adjoint T‖
    := by rw [← this]; exact ‹‖adjoint (adjoint T)‖ ≤ ‖adjoint T‖›
  Thus ‖adjoint T‖ = ‖T‖, as desired
    := by linarith only [‹‖adjoint T‖ ≤ ‖T‖›, ‹‖T‖ ≤ ‖adjoint T‖›]

Theorem singular_expansion_map
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Then ∃ A : LinearMap V W,
    ∀ v : V, A v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
Proof
  Define expansion = fun v : V ↦ ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  We claim that ∀ u v : V, expansion (u + v) = expansion u + expansion v
    Let u, v ∈ V
    Define a = fun k ↦ (s k ⋅ ⟪u, e k⟫) • f k
    Define b = fun k ↦ (s k ⋅ ⟪v, e k⟫) • f k
    We claim that ∀ k ∈ Finset.univ,
        (s k ⋅ ⟪u + v, e k⟫) • f k = a k + b k
      Let k ∈ (Finset.univ : Finset (Fin m))
      We have ⟪u + v, e k⟫ = ⟪u, e k⟫ + ⟪v, e k⟫
        := InnerProductSpace.inner_product_laws.2.2.1 u v (e k)
      Hence s k ⋅ ⟪u + v, e k⟫ = s k ⋅ ⟪u, e k⟫ + s k ⋅ ⟪v, e k⟫
        := by rw [this]; ring
      Then (s k ⋅ ⟪u + v, e k⟫) • f k = a k + b k
        := by rw [this]; exact VectorSpace.distributivity_over_scalars _ _ _
    By Arta.Almanac.FiniteSums.sum_equal, expansion (u + v) = ∑ k, (a k + b k)
      := Arta.Almanac.FiniteSums.sum_equal this
    By Arta.Almanac.FiniteSums.sum_add_distrib, expansion (u + v) = expansion u + expansion v
      := by rw [this]; exact Arta.Almanac.FiniteSums.sum_add_distrib Finset.univ a b
  We claim that ∀ c : F, ∀ v : V, expansion (c • v) = c • expansion v
    Let c ∈ F
    Let v ∈ V
    Define a = fun k ↦ (s k ⋅ ⟪v, e k⟫) • f k
    We claim that ∀ k ∈ Finset.univ,
        (s k ⋅ ⟪c • v, e k⟫) • f k = c • a k
      Let k ∈ (Finset.univ : Finset (Fin m))
      We have ⟪c • v, e k⟫ = c ⋅ ⟪v, e k⟫
        := InnerProductSpace.inner_product_laws.2.2.2.1 c v (e k)
      Hence s k ⋅ ⟪c • v, e k⟫ = c ⋅ (s k ⋅ ⟪v, e k⟫)
        := by rw [this]; ring
      Then (s k ⋅ ⟪c • v, e k⟫) • f k = c • a k
        := by rw [this]; exact VectorSpace.scalar_associativity _ _ _
    By Arta.Almanac.FiniteSums.sum_equal, expansion (c • v) = ∑ k, c • a k
      := Arta.Almanac.FiniteSums.sum_equal this
    Define scale = fun w : W ↦ c • w
    By smul_zero, scale 0 = 0
      := smul_zero c
    By VectorSpace.distributivity_over_vectors, ∀ x y : W, scale (x + y) = scale x + scale y
      := VectorSpace.distributivity_over_vectors c
    By Arta.Almanac.FiniteSums.sum_map, expansion (c • v) = c • expansion v
      := by rw [‹expansion (c • v) = ∑ k, c • a k›]; exact (Arta.Almanac.FiniteSums.sum_map Finset.univ
       (f := scale) a ‹scale 0 = 0› this).symm
  Choose A ∈ LinearMap V W such that ∀ v : V, A v = expansion v
    := ⟨⟨expansion, ‹∀ u v : V, expansion (u + v) = expansion u + expansion v›,
      ‹∀ c : F, ∀ v : V, expansion (c • v) = c • expansion v›⟩, fun _ ↦ rfl⟩
  Take A
  Then ∀ v : V, A v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k, as desired
    := ‹∀ v : V, A v = expansion v›

Theorem singular_positive_values_decreasing
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Let m ∈ ℕ and s : Fin m → ℝ
  Suppose s lists the positive singular values of T
  Then ∀ i j, i ≤ j → s j ≤ s i
Proof
  We have ∀ i j, i ≤ j → singularValues T j ≤ singularValues T i using 7.65
    := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).2.1
  By Arta.Almanac.FiniteSets.descending_filter,
      ∀ i j, i ≤ j → s j ≤ s i, as desired
    := Arta.Almanac.FiniteSets.descending_filter this ‹s lists the positive singular values of T›.2

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem singular_orthonormal_restrict
  Let m, n ∈ ℕ and e : Fin m → V and q : Fin n → Fin m
  Suppose e is orthonormal
  Suppose q is injective
  Then (e ∘ q) is orthonormal
Proof
  Let i, j ∈ Fin n
  Because e is orthonormal, ⟪(e ∘ q) i, (e ∘ q) j⟫ = if q i = q j then 1 else 0
    := ‹IsOrthonormal e› (q i) (q j)
  Because q is injective, ⟪(e ∘ q) i, (e ∘ q) j⟫ = if i = j then 1 else 0, as desired
    := by simp only [‹Function.Injective q›.eq_iff] at this; exact this

end

Theorem singular_low_rank_kernel
  Suppose W is finite-dimensional
  Let S be a linear map from V to W
  Let k ∈ ℕ and e : Fin (k + 1) → V
  Suppose e is orthonormal
  Suppose dim (range S) ≤ k
  Then ∃ v : V, v ∈ span e ∧ v ≠ 0 ∧ S v = 0
Proof
  By 3.18, (range S) is a subspace of W
    := range_subspace S
  By this and 2.25, (range S) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional W› this
  Choose n, b such that b is a basis of (range S), and call this basis using finite_basis
    := finite_basis this
  By basis and dim_eq_length, dim (range S) = n
    := dim_eq_length basis
  Define images = fun j ↦ S (e j)
  We claim that ¬ (images is linearly independent), and call this dependent
    Suppose images is linearly independent
    We claim that ∀ j, images j ∈ span b
      Let j ∈ Fin (k + 1)
      By basis, images j ∈ span b
        := by rw [basis.2]; exact ⟨e j, rfl⟩
    By independent_length_le_span, k + 1 ≤ n
      := independent_length_le_span ‹LinIndep images› this
    Because k + 1 ≤ n, ¬ (dim (range S) ≤ k), a contradiction
      := by rw [‹dim (range S) = n›]; omega
  Choose a ∈ Fin (k + 1) → F such that ¬ ((∑ j, a j • images j) = 0 → ∀ j, a j = 0)
      using dependent
    := Classical.not_forall.mp dependent
  We have (∑ j, a j • images j) = 0 ∧ ¬ (∀ j, a j = 0), and call this coefficients
    := Classical.not_imp.mp ‹¬ ((∑ j, a j • images j) = 0 → ∀ j, a j = 0)›
  Define v = ∑ j, a j • e j
  We claim that v ≠ 0, and call this nonzero
    Suppose v = 0
    By 6.25, e is linearly independent
      := orthonormal_linIndep ‹IsOrthonormal e›
    Hence ∀ j, a j = 0
      := this a ‹v = 0›
    This is a contradiction
  By coefficients and linear_map_combination, S v = 0
    := by rw [← coefficients.1]; exact linear_map_combination S e a
  We have v ∈ span e
    := ⟨a, rfl⟩
  Take v
    := this
  By nonzero, v ≠ 0 ∧ S v = 0, as desired
    := ⟨nonzero, ‹S v = 0›⟩

Theorem singular_difference_apply
  Let T and S be linear maps from V to W
  Let v ∈ V
  Then (T - S) v = T v - S v
Proof
  By map_add_apply, (T - S) v = T v + (-S) v
    := map_add_apply T (-S) v
  By 1.32 and map_smul_apply, (-S) v = -(S v)
    := by rw [← neg_one_smul S, map_smul_apply, neg_one_smul]
  Thus (T - S) v = T v - S v, as desired
    := by rw [‹(T - S) v = T v + (-S) v›]; exact congrArg (fun w : W ↦ T v + w) this

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem singular_rank_lower_bound
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T and S be linear maps from V to W
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ j, 0 < s j
  Suppose ∀ i j, i ≤ j → s j ≤ s i
  Suppose e is orthonormal
  Suppose f is orthonormal
  Suppose ∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j
  Let k ∈ Fin m
  Suppose dim (range S) ≤ k.val
  Then s k ≤ ‖T - S‖
Proof
  We have k.val + 1 ≤ m
    := by omega
  Choose q ∈ Fin (k.val + 1) → Fin m such that q is injective ∧
      (∀ i, (q i).val = i.val) ∧ ∀ j, j ∈ Set.range q ↔ j.val < k.val + 1,
      and call this initial_indices using Arta.Almanac.FiniteSets.prefix_embedding
    := Arta.Almanac.FiniteSets.prefix_embedding this
  By initial_indices and singular_orthonormal_restrict, (e ∘ q) is orthonormal
    := singular_orthonormal_restrict ‹IsOrthonormal e› initial_indices.1
  Choose v ∈ V such that v ∈ span (e ∘ q) ∧ v ≠ 0 ∧ S v = 0,
      and call this witness using singular_low_rank_kernel
    := singular_low_rank_kernel ‹IsFiniteDimensional W› this ‹dim (range S) ≤ k.val›
  Choose a ∈ Fin (k.val + 1) → F such that v = ∑ j, a j • (e ∘ q) j,
      and call this expansion using witness
    := witness.1
  Define b = fun j ↦ a j ⋅ s (q j)
  By singular_decomposition_basis_image,
      ∀ j, T (e j) = (s j : F) • f j, and call this images
    := singular_decomposition_basis_image ‹IsOrthonormal e› ‹∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j›
  We claim that ∀ j ∈ Finset.univ,
      a j • T ((e ∘ q) j) = b j • (f ∘ q) j
    Let j ∈ (Finset.univ : Finset (Fin (k.val + 1)))
    By images, a j • T ((e ∘ q) j) = b j • (f ∘ q) j
      := by simp only [Function.comp_apply]; rw [images]; exact (VectorSpace.scalar_associativity _ _ _).symm
  By expansion, linear_map_combination and Arta.Almanac.FiniteSums.sum_equal,
      T v = ∑ j, b j • (f ∘ q) j
    := by rw [expansion, linear_map_combination T (e ∘ q) a]; exact Arta.Almanac.FiniteSums.sum_equal this
  By initial_indices and singular_orthonormal_restrict, (f ∘ q) is orthonormal
    := singular_orthonormal_restrict ‹IsOrthonormal f› initial_indices.1
  By 6.24, ‖T v‖ ^ 2 = ∑ j, ‖b j‖ ^ 2
    := by rw [‹T v = ∑ j, b j • (f ∘ q) j›]; exact norm_sq_orthonormal_combination this b
  We claim that ∀ j ∈ Finset.univ,
      ‖b j‖ ^ 2 = (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
    Let j ∈ (Finset.univ : Finset (Fin (k.val + 1)))
    We have b j = s (q j) ⋅ a j
      := by simp only [b]; ring
    By norm_real_mul_squared, ‖b j‖ ^ 2 = (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
      := by rw [this]; exact norm_real_mul_squared _ _
  By Arta.Almanac.FiniteSums.sum_equal, ‖T v‖ ^ 2 = ∑ j, (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
    := by rw [‹‖T v‖ ^ 2 = ∑ j, ‖b j‖ ^ 2›]; exact Arta.Almanac.FiniteSums.sum_equal this
  We claim that ∀ j : Fin (k.val + 1), (s k) ^ 2 ⋅ ‖a j‖ ^ 2 ≤ (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
    Let j ∈ Fin (k.val + 1)
    By initial_indices, (q j).val = j.val
      := initial_indices.2.1 j
    Hence q j ≤ k
      := by omega
    Because ∀ r i, r ≤ i → s i ≤ s r, s k ≤ s (q j)
      := ‹∀ i j, i ≤ j → s j ≤ s i› (q j) k this
    Because ∀ i, 0 < s i, (s k) ^ 2 ≤ (s (q j)) ^ 2
      := by nlinarith [‹∀ j, 0 < s j› k, ‹∀ j, 0 < s j› (q j)]
    We have 0 ≤ ‖a j‖ ^ 2
      := by positivity
    By Arta.Almanac.Reals.multiply_le_right, (s k) ^ 2 ⋅ ‖a j‖ ^ 2 ≤ (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
      := Arta.Almanac.Reals.multiply_le_right ‹(s k) ^ 2 ≤ (s (q j)) ^ 2› this
  By Arta.Almanac.Reals.sum_real_monotone,
      (∑ j, (s k) ^ 2 ⋅ ‖a j‖ ^ 2) ≤ ∑ j, (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2
    := Arta.Almanac.Reals.sum_real_monotone this
  By Arta.Almanac.FiniteSums.mul_sum, (s k) ^ 2 ⋅ (∑ j, ‖a j‖ ^ 2) ≤ ‖T v‖ ^ 2
    := by rw [Arta.Almanac.FiniteSums.mul_sum, ‹‖T v‖ ^ 2 = ∑ j, (s (q j)) ^ 2 ⋅ ‖a j‖ ^ 2›]; exact this
  By expansion and 6.24, ‖v‖ ^ 2 = ∑ j, ‖a j‖ ^ 2
    := by rw [expansion]; exact norm_sq_orthonormal_combination ‹IsOrthonormal (e ∘ q)› a
  Hence (s k) ^ 2 ⋅ ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2
    := by rw [this]; exact ‹(s k) ^ 2 ⋅ (∑ j, ‖a j‖ ^ 2) ≤ ‖T v‖ ^ 2›
  By singular_vector_norm_nonnegative, 0 ≤ ‖T v‖
    := singular_vector_norm_nonnegative (T v)
  By witness and singular_norm_positive, 0 < ‖v‖
    := singular_norm_positive witness.2.1
  Hence s k ⋅ ‖v‖ ≤ ‖T v‖
    := by nlinarith only [‹(s k) ^ 2 ⋅ ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2›, ‹0 ≤ ‖T v‖›]
  By witness and singular_difference_apply, (T - S) v = T v - 0
    := by rw [singular_difference_apply, witness.2.2]
  We have T v - 0 = T v + -0
    := rfl
  We have T v + -0 = T v using 1.32 and smul_zero
    := by rw [← neg_one_smul 0, smul_zero]; exact VectorSpace.additive_identity _
  Hence T v - 0 = T v
    := ‹T v - 0 = T v + -0›.trans this
  Hence (T - S) v = T v
    := ‹(T - S) v = T v - 0›.trans this
  By 7.89, ‖(T - S) v‖ ≤ ‖T - S‖ ⋅ ‖v‖
    := norm_apply_le_norm_mul
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› (T - S) v
  Hence ‖T v‖ ≤ ‖T - S‖ ⋅ ‖v‖
    := by rw [← ‹(T - S) v = T v›]; exact this
  Thus s k ≤ ‖T - S‖, as desired
    := by nlinarith only [‹s k ⋅ ‖v‖ ≤ ‖T v‖›, ‹‖T v‖ ≤ ‖T - S‖ ⋅ ‖v‖›, ‹0 < ‖v‖›]

end

Theorem singular_positive_expansion_rank
  Let A be a linear map from V to W
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ j, 0 < s j
  Suppose e is orthonormal
  Suppose f is orthonormal
  Suppose ∀ v : V, A v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j
  Then dim (range A) = m
Proof
  We claim that range A ⊆ span f
    Let w ∈ range A
    Choose v ∈ V such that A v = w
      := this
    Then w = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j
      := by rw [← this]; exact ‹∀ v : V, A v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j› v
    Define a = fun j ↦ s j ⋅ ⟪v, e j⟫
    Thus w ∈ span f, as desired
      := ⟨a, this⟩
  We have ∀ j, A (e j) = (s j : F) • f j, and call this images
      using singular_decomposition_basis_image
    := singular_decomposition_basis_image ‹IsOrthonormal e› ‹∀ v : V, A v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j›
  We claim that span f ⊆ range A
    Let w ∈ span f
    Choose a ∈ Fin m → F such that w = ∑ j, a j • f j, and call this expansion
      := ‹w ∈ span f›
    Define b = fun j ↦ a j / s j
    We claim that ∀ j ∈ Finset.univ, b j • A (e j) = a j • f j
      Let j ∈ (Finset.univ : Finset (Fin m))
      By indexed_positive_real_cast_ne_zero, (s j : F) ≠ 0
        := indexed_positive_real_cast_ne_zero ‹∀ j, 0 < s j› j
      By quotient_multiply_cancel, b j ⋅ s j = a j
        := quotient_multiply_cancel _ this
      By images, b j • A (e j) = a j • f j
        := by rw [images, ← VectorSpace.scalar_associativity, this]
    By linear_map_combination and Arta.Almanac.FiniteSums.sum_equal,
        A (∑ j, b j • e j) = ∑ j, a j • f j
      := by rw [linear_map_combination A e b]; exact Arta.Almanac.FiniteSums.sum_equal this
    By expansion, A (∑ j, b j • e j) = w
      := this.trans expansion.symm
    Thus w ∈ range A, as desired
      := ⟨_, this⟩
  By Arta.Almanac.Sets.subset_antisymm, range A = span f
    := Arta.Almanac.Sets.subset_antisymm ‹range A ⊆ span f› this
  By 6.25, f is linearly independent
    := orthonormal_linIndep ‹IsOrthonormal f›
  Hence f is a basis of (span f)
    := ⟨this, rfl⟩
  By dim_eq_length, dim (span f) = m
    := dim_eq_length this
  Thus dim (range A) = m, as desired
    := by rw [‹range A = span f›]; exact this

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem singular_truncated_map
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ j, 0 < s j
  Suppose e is orthonormal
  Suppose f is orthonormal
  Let k ∈ ℕ
  Suppose k ≤ m
  Then ∃ A : LinearMap V W,
    (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
      (s j ⋅ ⟪v, e j⟫) • f j) ∧ dim (range A) = k
Proof
  Choose q ∈ Fin k → Fin m such that q is injective ∧
      (∀ i, (q i).val = i.val) ∧ ∀ j, j ∈ Set.range q ↔ j.val < k,
      and call this initial_indices using Arta.Almanac.FiniteSets.prefix_embedding
    := Arta.Almanac.FiniteSets.prefix_embedding ‹k ≤ m›
  Choose A ∈ LinearMap V W such that
      ∀ v : V, A v = ∑ i, ((s ∘ q) i ⋅ ⟪v, (e ∘ q) i⟫) • (f ∘ q) i,
      and call this expansion using singular_expansion_map
    := singular_expansion_map (s ∘ q) (e ∘ q) (f ∘ q)
  By initial_indices and singular_orthonormal_restrict, (e ∘ q) is orthonormal
    := singular_orthonormal_restrict ‹IsOrthonormal e› initial_indices.1
  By initial_indices and singular_orthonormal_restrict, (f ∘ q) is orthonormal
    := singular_orthonormal_restrict ‹IsOrthonormal f› initial_indices.1
  We claim that ∀ i, 0 < (s ∘ q) i
    Let i ∈ Fin k
    Because ∀ r, 0 < s r, 0 < (s ∘ q) i
      := ‹∀ j, 0 < s j› (q i)
  By expansion and singular_positive_expansion_rank, dim (range A) = k
    := singular_positive_expansion_rank this
      ‹IsOrthonormal (e ∘ q)› ‹IsOrthonormal (f ∘ q)› expansion
  We claim that ∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
      (s j ⋅ ⟪v, e j⟫) • f j, and call this truncated_formula
    Let v ∈ V
    Define terms = fun j ↦ (s j ⋅ ⟪v, e j⟫) • f j
    By initial_indices and Arta.Almanac.FiniteSums.sum_filter_indices,
        (∑ i, terms (q i)) = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k), terms j
      := Arta.Almanac.FiniteSums.sum_filter_indices (f := terms) initial_indices.1 initial_indices.2.2
    By expansion, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
        (s j ⋅ ⟪v, e j⟫) • f j
      := by rw [expansion v]; exact this
  Take A
  By truncated_formula,
      (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
        (s j ⋅ ⟪v, e j⟫) • f j) ∧ dim (range A) = k, as desired
    := ⟨truncated_formula, ‹dim (range A) = k›⟩

end

Theorem singular_truncated_formula
  Let A be a linear map from V to W
  Let m, k ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
    (s j ⋅ ⟪v, e j⟫) • f j
  Then ∀ v : V, A v = ∑ j, ((if j.val < k then s j else 0) ⋅ ⟪v, e j⟫) • f j
Proof
  Let v ∈ V
  Define kept = fun j : Fin m ↦ j.val < k
  Define terms = fun j : Fin m ↦ ((if j.val < k then s j else 0) ⋅ ⟪v, e j⟫) • f j
  We claim that ∀ j ∈ Finset.univ, ¬ j.val < k → terms j = 0
    Let j ∈ (Finset.univ : Finset (Fin m))
    Suppose ¬ j.val < k
    By real_cast_zero and Arta.Almanac.RealOrComplex.zero_mul,
        (if j.val < k then s j else 0) ⋅ ⟪v, e j⟫ = 0
      := by rw [ite_eq_right this, real_cast_zero]; exact Arta.Almanac.RealOrComplex.zero_mul _
    By zero_smul, terms j = 0
      := by simp only [terms, this]; exact zero_smul _
  By Arta.Almanac.FiniteSums.sum_filter_supported,
      (∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k), terms j) = ∑ j, terms j
    := Arta.Almanac.FiniteSums.sum_filter_supported this
  We claim that ∀ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k),
      (s j ⋅ ⟪v, e j⟫) • f j = terms j
    Let j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k)
    By Arta.Almanac.FiniteSets.member_filter, j.val < k
      := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ) (p := kept) (x := j)).mp ‹j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k)›).2
    Then (s j ⋅ ⟪v, e j⟫) • f j = terms j
      := by simp only [terms, ite_eq_left this]
  By Arta.Almanac.FiniteSums.sum_equal,
      A v = ∑ j, ((if j.val < k then s j else 0) ⋅ ⟪v, e j⟫) • f j, as desired
    := by rw [‹∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k), (s j ⋅ ⟪v, e j⟫) • f j› v, Arta.Almanac.FiniteSums.sum_equal this]; exact ‹(∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k), terms j) = ∑ j, terms j›

Theorem singular_truncated_error
  Let T and A be linear maps from V to W
  Let m, k ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j
  Suppose ∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k),
    (s j ⋅ ⟪v, e j⟫) • f j
  Then ∀ v : V, (T - A) v = ∑ j, ((if j.val < k then 0 else s j) ⋅ ⟪v, e j⟫) • f j
Proof
  Define u = fun j : Fin m ↦ if j.val < k then s j else 0
  Define d = fun j : Fin m ↦ if j.val < k then 0 else s j
  Let v ∈ V
  Define original = fun j ↦ (s j ⋅ ⟪v, e j⟫) • f j
  Define initial = fun j ↦ (u j ⋅ ⟪v, e j⟫) • f j
  By singular_truncated_formula, A v = ∑ j, initial j
    := singular_truncated_formula ‹∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k), (s j ⋅ ⟪v, e j⟫) • f j› v
  By singular_difference_apply, (T - A) v = (∑ j, original j) - ∑ j, initial j
    := by rw [singular_difference_apply, ‹∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j› v, this]
  By Arta.Almanac.FiniteSums.sum_subtract, (T - A) v = ∑ j, (original j - initial j)
    := by rw [this, Arta.Almanac.FiniteSums.sum_subtract Finset.univ original initial]
  We claim that ∀ j ∈ Finset.univ,
      original j - initial j = (d j ⋅ ⟪v, e j⟫) • f j
    Let j ∈ (Finset.univ : Finset (Fin m))
    We claim that s j ⋅ ⟪v, e j⟫ - u j ⋅ ⟪v, e j⟫ = d j ⋅ ⟪v, e j⟫
      We consider the cases j.val < k and ¬ j.val < k
      Case j.val < k
        By real_cast_zero, s j ⋅ ⟪v, e j⟫ - u j ⋅ ⟪v, e j⟫ = d j ⋅ ⟪v, e j⟫
          := by simp only [u, d, ite_eq_left this, real_cast_zero]; ring
      Case ¬ j.val < k
        By real_cast_zero, s j ⋅ ⟪v, e j⟫ - u j ⋅ ⟪v, e j⟫ = d j ⋅ ⟪v, e j⟫
          := by simp only [u, d, ite_eq_right this, real_cast_zero]; ring
    By scalar_sub_smul, original j - initial j = (d j ⋅ ⟪v, e j⟫) • f j
      := by rw [← this]; exact (scalar_sub_smul (s j ⋅ ⟪v, e j⟫) (u j ⋅ ⟪v, e j⟫) (f j)).symm
  By Arta.Almanac.FiniteSums.sum_equal,
      (T - A) v = ∑ j, ((if j.val < k then 0 else s j) ⋅ ⟪v, e j⟫) • f j, as desired
    := by rw [‹(T - A) v = ∑ j, (original j - initial j)›]; exact Arta.Almanac.FiniteSums.sum_equal this

Theorem singular_truncated_error_norm
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T and A be linear maps from V to W
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W
  Suppose ∀ j, 0 < s j
  Suppose ∀ i j, i ≤ j → s j ≤ s i
  Suppose e is orthonormal
  Suppose f is orthonormal
  Suppose ∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j
  Let k ∈ Fin m
  Suppose ∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
    (s j ⋅ ⟪v, e j⟫) • f j
  Then ‖T - A‖ = s k
Proof
  Define d = fun j : Fin m ↦ if j.val < k.val then 0 else s j
  We have ∀ v : V, (T - A) v = ∑ j, (d j ⋅ ⟪v, e j⟫) • f j,
      and call this residual using singular_truncated_error
    := singular_truncated_error ‹∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j› ‹∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val), (s j ⋅ ⟪v, e j⟫) • f j›
  Because ∀ i, 0 < s i, 0 ≤ s k
    := by linarith [‹∀ j, 0 < s j› k]
  We have (0 : ℝ) ≤ 0
    := by norm_num
  We claim that ∀ j, 0 ≤ d j ∧ d j ≤ s k, and call this bounds
    Let j ∈ Fin m
    We consider the cases j.val < k.val and ¬ j.val < k.val
    Case j.val < k.val
      We have d j = 0
        := ite_eq_left this
      Then 0 ≤ d j ∧ d j ≤ s k
        := by rw [this]; exact ⟨‹(0 : ℝ) ≤ 0›, ‹0 ≤ s k›⟩
    Case ¬ j.val < k.val
      We have k ≤ j
        := by omega
      Because ∀ r i, r ≤ i → s i ≤ s r, s j ≤ s k
        := ‹∀ i j, i ≤ j → s j ≤ s i› k j this
      Because ∀ i, 0 < s i, 0 ≤ s j
        := by linarith [‹∀ j, 0 < s j› j]
      We have d j = s j
        := ite_eq_right ‹¬ j.val < k.val›
      Then 0 ≤ d j ∧ d j ≤ s k
        := by rw [this]; exact ⟨‹0 ≤ s j›, ‹s j ≤ s k›⟩
  By residual, bounds and singular_expansion_bound,
      ∀ v : V, ‖(T - A) v‖ ≤ s k ⋅ ‖v‖
    := singular_expansion_bound ‹IsOrthonormal e› ‹IsOrthonormal f› residual bounds ‹0 ≤ s k›
  By 7.88, ‖T - A‖ ≤ s k
    := (norm_linearMap_formulas
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› (T - A)).2.2.2 this
  By residual and singular_decomposition_basis_image, (T - A) (e k) = (d k : F) • f k
    := singular_decomposition_basis_image ‹IsOrthonormal e› residual k
  We have d k = s k
    := ite_eq_right (by omega)
  Hence (T - A) (e k) = (s k : F) • f k
    := by rw [‹(T - A) (e k) = (d k : F) • f k›, this]
  By singular_orthonormal_norm, ‖f k‖ = 1
    := singular_orthonormal_norm k ‹IsOrthonormal f›
  By scalar_norm_real, ‖(s k : F)‖ = s k
    := scalar_norm_real ‹0 ≤ s k›
  By 6.9, ‖(T - A) (e k)‖ = s k ⋅ 1
    := by rw [‹(T - A) (e k) = (s k : F) • f k›, (norm_basic (f k)).2,
      this, ‹‖f k‖ = 1›]
  Hence ‖(T - A) (e k)‖ = s k
    := by linarith
  By singular_orthonormal_norm, ‖e k‖ = 1
    := singular_orthonormal_norm k ‹IsOrthonormal e›
  Hence ‖e k‖ ≤ 1
    := by linarith
  We have IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖(T - A) v‖} ‖T - A‖ using 7.86
    := (linearMapNorm_spec (T - A)).1 ‹IsFiniteDimensional V›
  Hence s k ≤ ‖T - A‖
    := this.2 ⟨e k, ‹‖e k‖ ≤ 1›, ‹‖(T - A) (e k)‖ = s k›.symm⟩
  Thus ‖T - A‖ = s k, as desired
    := by linarith only [‹‖T - A‖ ≤ s k›, ‹s k ≤ ‖T - A‖›]

Theorem 7.92 best_approximation (best approximation by a linear map with smaller range)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Suppose W is finite-dimensional
  Suppose W ≠ {0}
  Let T be a linear map from V to W
  Let m ∈ ℕ and s : Fin m → ℝ
  Suppose s lists the positive singular values of T
  Let k ∈ Fin m
  Suppose 1 ≤ k.val
  Then IsLeast {r : ℝ | ∃ S : LinearMap V W,
    dim (range S) ≤ k.val ∧ r = ‖T - S‖} (s k) ∧
    ∀ e : Fin m → V, ∀ f : Fin m → W,
      e is orthonormal → f is orthonormal →
      (∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j) →
      ∃ Tₖ : LinearMap V W,
        (∀ v : V, Tₖ v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
          (s j ⋅ ⟪v, e j⟫) • f j) ∧
        dim (range Tₖ) = k.val ∧ ‖T - Tₖ‖ = s k
Proof
  We have ∀ i j, i ≤ j → s j ≤ s i, and call this decreasing using singular_positive_values_decreasing
    := singular_positive_values_decreasing ‹IsFiniteDimensional V›
      ‹positiveSingularValues s T›
  We claim that ∀ e : Fin m → V, ∀ f : Fin m → W,
      e is orthonormal → f is orthonormal →
      (∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j) →
      ∃ A : LinearMap V W,
        (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
          (s j ⋅ ⟪v, e j⟫) • f j) ∧
        dim (range A) = k.val ∧ ‖T - A‖ = s k, and call this approximation
    Let e ∈ Fin m → V
    Let f ∈ Fin m → W
    Suppose e is orthonormal
    Suppose f is orthonormal
    Suppose ∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j, and call this decomposition
    We have k.val ≤ m
      := by omega
    Choose A ∈ LinearMap V W such that
        (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
          (s j ⋅ ⟪v, e j⟫) • f j) ∧ dim (range A) = k.val,
        and call this truncated using singular_truncated_map
      := singular_truncated_map ‹positiveSingularValues s T›.1
        ‹IsOrthonormal e› ‹IsOrthonormal f› this
    By decreasing, decomposition, truncated and singular_truncated_error_norm, ‖T - A‖ = s k
      := singular_truncated_error_norm
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}›
        ‹positiveSingularValues s T›.1 decreasing
        ‹IsOrthonormal e› ‹IsOrthonormal f› decomposition truncated.1
    Take A
    By truncated,
        (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
          (s j ⋅ ⟪v, e j⟫) • f j) ∧ dim (range A) = k.val ∧ ‖T - A‖ = s k
      := ⟨truncated.1, truncated.2, this⟩
  Choose e, f such that e is orthonormal ∧ f is orthonormal ∧
      ∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j,
      and call this decomposition using 7.70
    := singular_value_decomposition
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹positiveSingularValues s T›
  Choose A ∈ LinearMap V W such that
      (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
        (s j ⋅ ⟪v, e j⟫) • f j) ∧ dim (range A) = k.val ∧ ‖T - A‖ = s k,
      and call this truncated using approximation and decomposition
    := approximation e f decomposition.1 decomposition.2.1 decomposition.2.2
  By truncated, dim (range A) ≤ k.val
    := by omega
  We have s k ∈ {r : ℝ | ∃ S : LinearMap V W,
      dim (range S) ≤ k.val ∧ r = ‖T - S‖}, and call this attained using truncated
    := ⟨A, this, truncated.2.2.symm⟩
  We claim that ∀ r ∈ {r : ℝ | ∃ S : LinearMap V W,
      dim (range S) ≤ k.val ∧ r = ‖T - S‖}, s k ≤ r
    Let r ∈ {r : ℝ | ∃ S : LinearMap V W,
      dim (range S) ≤ k.val ∧ r = ‖T - S‖}
    Choose S ∈ LinearMap V W such that dim (range S) ≤ k.val ∧ r = ‖T - S‖,
        and call this candidate
      := ‹r ∈ {r : ℝ | ∃ S : LinearMap V W,
        dim (range S) ≤ k.val ∧ r = ‖T - S‖}›
    By decreasing, decomposition, candidate and singular_rank_lower_bound, s k ≤ ‖T - S‖
      := singular_rank_lower_bound
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}›
        ‹positiveSingularValues s T›.1 decreasing decomposition.1 decomposition.2.1
        decomposition.2.2 candidate.1
    By candidate, s k ≤ r, as desired
      := by rw [candidate.2]; exact this
  By attained, IsLeast {r : ℝ | ∃ S : LinearMap V W,
      dim (range S) ≤ k.val ∧ r = ‖T - S‖} (s k)
    := ⟨attained, this⟩
  By approximation,
      IsLeast {r : ℝ | ∃ S : LinearMap V W,
        dim (range S) ≤ k.val ∧ r = ‖T - S‖} (s k) ∧
        ∀ e : Fin m → V, ∀ f : Fin m → W,
          e is orthonormal → f is orthonormal →
          (∀ v : V, T v = ∑ j, (s j ⋅ ⟪v, e j⟫) • f j) →
          ∃ A : LinearMap V W,
            (∀ v : V, A v = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val < k.val),
              (s j ⋅ ⟪v, e j⟫) • f j) ∧
            dim (range A) = k.val ∧ ‖T - A‖ = s k, as desired
    := ⟨this, approximation⟩

Theorem singular_map_basis_formula
  Let T be a linear map from V to V
  Let n ∈ ℕ and s : Fin n → ℝ and e, f : Fin n → V
  Suppose IsOrthonormalBasis V e
  Suppose ∀ k, T (e k) = (s k : F) • f k
  Then ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
Proof
  Let v ∈ V
  By 6.30, v = ∑ k, ⟪v, e k⟫ • e k
    := (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).1
  Define coefficients = fun k ↦ ⟪v, e k⟫
  By linear_map_combination, T v = ∑ k, ⟪v, e k⟫ • T (e k)
    := by rw [congrArg T this]; exact linear_map_combination T e coefficients
  We claim that ∀ k ∈ Finset.univ,
      ⟪v, e k⟫ • T (e k) = (s k ⋅ ⟪v, e k⟫) • f k
    Let k ∈ (Finset.univ : Finset (Fin n))
    Because ∀ j, T (e j) = (s j : F) • f j, ⟪v, e k⟫ • T (e k) = (⟪v, e k⟫ ⋅ s k) • f k
      := by rw [‹∀ k, T (e k) = (s k : F) • f k›, ← VectorSpace.scalar_associativity]
    We have ⟪v, e k⟫ ⋅ s k = s k ⋅ ⟪v, e k⟫
      := by ring
    Thus ⟪v, e k⟫ • T (e k) = (s k ⋅ ⟪v, e k⟫) • f k
      := by rw [‹⟪v, e k⟫ • T (e k) = (⟪v, e k⟫ ⋅ s k) • f k›, this]
  By Arta.Almanac.FiniteSums.sum_equal, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k, as desired
    := by rw [‹T v = ∑ k, ⟪v, e k⟫ • T (e k)›]; exact Arta.Almanac.FiniteSums.sum_equal this

Theorem singular_extend_decomposition
  Suppose V is finite-dimensional
  Let T be a linear map from V to V
  Let m ∈ ℕ and s : Fin m → ℝ and e, f : Fin m → V
  Suppose ∀ k, 0 ≤ s k
  Suppose e is orthonormal
  Suppose f is orthonormal
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  Then ∃ n : ℕ, ∃ t : Fin n → ℝ, ∃ E G : Fin n → V,
    (∀ k, 0 ≤ t k) ∧ IsOrthonormalBasis V E ∧
      IsOrthonormalBasis V G ∧
      ∀ v : V, T v = ∑ k, (t k ⋅ ⟪v, E k⟫) • G k
Proof
  Choose p ∈ ℕ such that ∃ g : Fin p → V,
      IsOrthonormalBasis V (Fin.append e g) using 6.36
    := extend_orthonormal ‹IsFiniteDimensional V› ‹IsOrthonormal e›
  Choose g ∈ Fin p → V such that IsOrthonormalBasis V (Fin.append e g),
      and call this domain_basis
    := ‹∃ g : Fin p → V, IsOrthonormalBasis V (Fin.append e g)›
  Choose q ∈ ℕ such that ∃ h : Fin q → V,
      IsOrthonormalBasis V (Fin.append f h) using 6.36
    := extend_orthonormal ‹IsFiniteDimensional V› ‹IsOrthonormal f›
  Choose h ∈ Fin q → V such that IsOrthonormalBasis V (Fin.append f h),
      and call this codomain_basis
    := ‹∃ h : Fin q → V, IsOrthonormalBasis V (Fin.append f h)›
  By domain_basis, codomain_basis and 2.34, m + p = m + q
    := basis_length_eq ‹IsFiniteDimensional V› domain_basis.2 codomain_basis.2
  Hence q = p
    := by omega
  Substituting p for q
    := this
  Define E = Fin.append e g
  Define G = Fin.append f h
  Define z = fun _ : Fin p ↦ (0 : ℝ)
  Define t = Fin.append s z
  We claim that ∀ k : Fin m, 0 ≤ t (Fin.castAdd p k)
    Let k ∈ Fin m
    By Arta.Almanac.FiniteSets.append_left, 0 ≤ t (Fin.castAdd p k)
      := by simp only [t, Arta.Almanac.FiniteSets.append_left]; exact ‹∀ k, 0 ≤ s k› k
  We claim that ∀ k : Fin p, 0 ≤ t (Fin.natAdd m k)
    Let k ∈ Fin p
    By Arta.Almanac.FiniteSets.append_right, t (Fin.natAdd m k) = 0
      := Arta.Almanac.FiniteSets.append_right s z k
    Then 0 ≤ t (Fin.natAdd m k)
      := by linarith
  We have ∀ k, 0 ≤ t k, and call this extended_nonnegative
    := Fin.addCases ‹∀ k : Fin m, 0 ≤ t (Fin.castAdd p k)› this
  We claim that ∀ v : V, T v = ∑ k, (t k ⋅ ⟪v, E k⟫) • G k, and call this extended_formula
    Let v ∈ V
    Define a = fun k ↦ t k ⋅ ⟪v, E k⟫
    We claim that ∀ k ∈ Finset.univ,
        a (Fin.castAdd p k) • f k = (s k ⋅ ⟪v, e k⟫) • f k
      Let k ∈ (Finset.univ : Finset (Fin m))
      By Arta.Almanac.FiniteSets.append_left,
          a (Fin.castAdd p k) • f k = (s k ⋅ ⟪v, e k⟫) • f k
        := by simp only [a, t, E, Arta.Almanac.FiniteSets.append_left]
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ k, a (Fin.castAdd p k) • f k) = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
      := Arta.Almanac.FiniteSums.sum_equal this
    Then (∑ k, a (Fin.castAdd p k) • f k) = T v
      := by rw [‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› v]; exact this
    We claim that ∀ k ∈ Finset.univ, a (Fin.natAdd m k) • h k = 0
      Let k ∈ (Finset.univ : Finset (Fin p))
      By Arta.Almanac.FiniteSets.append_right, t (Fin.natAdd m k) = 0
        := Arta.Almanac.FiniteSets.append_right s z k
      By real_cast_zero and Arta.Almanac.RealOrComplex.zero_mul, a (Fin.natAdd m k) = 0
        := by simp only [a, this, real_cast_zero]; exact Arta.Almanac.RealOrComplex.zero_mul _
      By zero_smul, a (Fin.natAdd m k) • h k = 0
        := by rw [this]; exact zero_smul _
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero,
        (∑ k, a (Fin.natAdd m k) • h k) = 0
      := by rw [Arta.Almanac.FiniteSums.sum_equal this]; exact Arta.Almanac.FiniteSums.sum_zero Finset.univ
    By Arta.Almanac.FiniteSums.sum_append_smul, (∑ k, a k • G k) = T v
      := by rw [Arta.Almanac.FiniteSums.sum_append_smul,
        ‹(∑ k, a (Fin.castAdd p k) • f k) = T v›, this]; exact VectorSpace.additive_identity _
  Take m + p
  Take t
  Take E
  Take G
  By extended_nonnegative, domain_basis, codomain_basis and extended_formula,
      (∀ k, 0 ≤ t k) ∧ IsOrthonormalBasis V E ∧
        IsOrthonormalBasis V G ∧
        ∀ v : V, T v = ∑ k, (t k ⋅ ⟪v, E k⟫) • G k, as desired
    := ⟨extended_nonnegative, domain_basis, codomain_basis, extended_formula⟩

Theorem singular_nonnegative_diagonal_positive
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let R be a linear map from V to V
  Let n ∈ ℕ and s : Fin n → ℝ and e : Fin n → V
  Suppose IsOrthonormalBasis V e
  Suppose ∀ k, 0 ≤ s k
  Suppose ∀ k, R (e k) = (s k : F) • e k
  Then R is positive
Proof
  Define D = fun j k : Fin n ↦ if j = k then (s k : F) else 0
  We claim that ∀ k, R (e k) = ∑ j, D j k • e j
    Let k ∈ Fin n
    Define indicator = fun j : Fin n ↦ if j = k then (s k : F) • e k else 0
    We claim that ∀ j ∈ Finset.univ, D j k • e j = indicator j
      Let j ∈ (Finset.univ : Finset (Fin n))
      We consider the cases j = k and j ≠ k
      Case j = k
        Then D j k • e j = indicator j
          := by simp only [D, indicator, this, ite_eq_left rfl]
      Case j ≠ k
        By zero_smul, D j k • e j = indicator j
          := by simp only [D, indicator, ite_eq_right this]; exact zero_smul _
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single,
        (∑ j, D j k • e j) = (s k : F) • e k
      := by rw [Arta.Almanac.FiniteSums.sum_equal this]; exact Arta.Almanac.FiniteSums.sum_single k _
    Because ∀ i, R (e i) = (s i : F) • e i, R (e k) = ∑ j, D j k • e j
      := by rw [‹∀ k, R (e k) = (s k : F) • e k› k]; exact this.symm
  By matrixOf_characterization, D = ℳ(R, e), and call this matrix
    := matrixOf_characterization ‹IsOrthonormalBasis V e›.2 ‹IsOrthonormalBasis V e›.2 this
  We claim that (ℳ(R, e)) is diagonal, and call this diagonal
    Let j, k ∈ Fin n
    Suppose j ≠ k
    By matrix, ℳ(R, e) j k = 0
      := by rw [← matrix]; exact ite_eq_right this
  We claim that ∀ k, im (ℳ(R, e) k k) = 0 ∧ 0 ≤ re (ℳ(R, e) k k),
      and call this positive_entries
    Let k ∈ Fin n
    By matrix, ℳ(R, e) k k = s k
      := by rw [← matrix]; exact ite_eq_left rfl
    By real_cast_parts, im (ℳ(R, e) k k) = 0
      := by rw [this]; exact (real_cast_parts (s k)).2
    By real_cast_parts, 0 ≤ re (ℳ(R, e) k k)
      := by rw [‹ℳ(R, e) k k = s k›, (real_cast_parts (s k)).1]; exact ‹∀ k, 0 ≤ s k› k
    Then im (ℳ(R, e) k k) = 0 ∧ 0 ≤ re (ℳ(R, e) k k)
      := ⟨‹RCLike.im (ℳ(R, e) k k) = 0›, this⟩
  We have ∃ n : ℕ, ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧ (ℳ(R, e)) is diagonal ∧
        ∀ k, im (ℳ(R, e) k k) = 0 ∧ 0 ≤ re (ℳ(R, e) k k)
      using diagonal and positive_entries
    := ⟨n, e, ‹IsOrthonormalBasis V e›, diagonal, positive_entries⟩
  By 7.38, R is positive, as desired
    := by rw [(positive_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› R).1, (positive_characterizations ‹IsFiniteDimensional V›
        ‹V ≠ {0}› R).2.1]; exact this

Theorem singular_polar_factor
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Let n ∈ ℕ and s : Fin n → ℝ and e, f : Fin n → V
  Suppose ∀ k, 0 ≤ s k
  Suppose IsOrthonormalBasis V e
  Suppose IsOrthonormalBasis V f
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  Then ∃ S : LinearMap V V, S is unitary ∧
    T = S ⋅ sqrtOp (adjoint T ⋅ T)
Proof
  By 3.4, ∃! S : LinearMap V V, ∀ k, S (e k) = f k
    := linear_map_lemma f ‹IsOrthonormalBasis V e›.2
  Choose S ∈ LinearMap V V such that ∀ k, S (e k) = f k,
      and call this basis_images using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  By basis_images, (fun k ↦ S (e k)) = f, and call this basis_function
    := funext basis_images
  We claim that S is an isometry, and call this isometry
    Let v ∈ V
    Define a = fun k ↦ ⟪v, e k⟫
    By 6.30, v = ∑ k, a k • e k
      := (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).1
    By linear_map_combination, S v = ∑ k, a k • S (e k)
      := by rw [congrArg S this]; exact linear_map_combination S e a
    Define combine = fun b : Fin n → V ↦ ∑ k, a k • b k
    By basis_function, S v = ∑ k, a k • f k
      := by rw [this]; exact congrArg combine basis_function
    By 6.24, ‖S v‖ ^ 2 = ∑ k, ‖a k‖ ^ 2
      := by rw [this]; exact norm_sq_orthonormal_combination ‹IsOrthonormalBasis V f›.1 a
    By 6.30, ‖S v‖ ^ 2 = ‖v‖ ^ 2
      := by rw [this]; exact (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).2.1.symm
    By singular_vector_norm_nonnegative, 0 ≤ ‖S v‖
      := singular_vector_norm_nonnegative (S v)
    By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
      := singular_vector_norm_nonnegative v
    Thus ‖S v‖ = ‖v‖, as desired
      := by nlinarith only [‹‖S v‖ ^ 2 = ‖v‖ ^ 2›, ‹0 ≤ ‖S v‖›, ‹0 ≤ ‖v‖›]
  We claim that ∀ v ∈ null S, v = 0
    Let v ∈ null S
    By 6.9, ‖S v‖ = 0
      := (norm_basic (S v)).1.mpr ‹v ∈ null S›
    By isometry, ‖v‖ = 0
      := by rw [← isometry v]; exact this
    By 6.9, v = 0, as desired
      := (norm_basic v).1.mp this
  By linear_map_zero, 0 ∈ null S
    := linear_map_zero S
  By Arta.Almanac.Sets.equal_singleton, null S = {0}
    := (Arta.Almanac.Sets.equal_singleton (null S) 0).mpr ⟨this, ‹∀ v ∈ null S, v = 0›⟩
  By 3.15, S is injective
    := (injective_iff_null S).mpr this
  By 3.65, S is invertible
    := (invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› rfl S).1.mpr this
  We have S is unitary, and call this unitary using isometry
    := ⟨‹IsInvertible S›, isometry⟩
  By 3.4, ∃! R : LinearMap V V, ∀ k, R (e k) = (s k : F) • e k
    := linear_map_lemma (fun k ↦ (s k : F) • e k) ‹IsOrthonormalBasis V e›.2
  Choose R ∈ LinearMap V V such that ∀ k, R (e k) = (s k : F) • e k,
      and call this diagonal using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  By diagonal and singular_nonnegative_diagonal_positive,
      R is positive, and call this positive_R
    := singular_nonnegative_diagonal_positive
      ‹IsFiniteDimensional V› ‹V ≠ {0}› ‹IsOrthonormalBasis V e› ‹∀ k, 0 ≤ s k› diagonal
  We have ∀ k, T (e k) = (s k : F) • f k, and call this images_T
      using singular_decomposition_basis_image
    := singular_decomposition_basis_image ‹IsOrthonormalBasis V e›.1 ‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  We claim that ∀ k, (S ⋅ R) (e k) = (s k : F) • f k
    Let k ∈ Fin n
    By diagonal, basis_images and operator_composition_apply, (S ⋅ R) (e k) = (s k : F) • f k
      := by rw [operator_composition_apply, diagonal, LinearMap.homogeneity, basis_images]
  Define w = fun k ↦ (s k : F) • f k
  By 3.4, ∃! A : LinearMap V V, ∀ k, A (e k) = w k
    := linear_map_lemma w ‹IsOrthonormalBasis V e›.2
  We have T = S ⋅ R, and call this factorization using images_T and
      Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this images_T ‹∀ k, (S ⋅ R) (e k) = (s k : F) • f k›
  We have adjoint T = adjoint R ⋅ adjoint S using factorization and 7.5
    := by rw [factorization]; exact (adjoint_properties (U := V)
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› R).2.2.2.1 S
  By positive_R, R = adjoint R
    := positive_R.1
  Hence adjoint T = R ⋅ adjoint S, and call this adjoint_factorization
    := by rw [this]; exact ‹adjoint T = adjoint R ⋅ adjoint S›
  By unitary and 7.53, adjoint S ⋅ S = I
    := ((unitary_characterizations ‹IsFiniteDimensional V›
      ‹V ≠ {0}› S ‹IsOrthonormalBasis V e›).1.mp unitary).1
  We claim that ∀ v : V, adjoint S (S v) = v, and call this cancellation
    Let v ∈ V
    By operator_composition_apply and I, adjoint S (S v) = v
      := by rw [← operator_composition_apply (adjoint S) S v, ‹adjoint S ⋅ S = I›, map_id_spec v]
  We have R ^ 2 = R ⋅ R, and call this square
    := rfl
  We claim that ∀ v : V, (R ^ 2) v = (adjoint T ⋅ T) v
    Let v ∈ V
    By factorization and operator_composition_apply, T v = S (R v)
      := by rw [factorization]; exact operator_composition_apply S R v
    By adjoint_factorization, cancellation and operator_composition_apply, (adjoint T ⋅ T) v = R (R v)
      := by rw [operator_composition_apply, this, adjoint_factorization, operator_composition_apply, cancellation]
    By square and operator_composition_apply, (R ^ 2) v = (adjoint T ⋅ T) v
      := by rw [square, operator_composition_apply]; exact this.symm
  We have R is a square root of (adjoint T ⋅ T), and call this square_root using linear_map_ext
    := linear_map_ext this
  We have (adjoint T ⋅ T) is positive, and call this positive_product using singular_adjoint_product_positive
    := singular_adjoint_product_positive ‹IsFiniteDimensional V› T
  We have (sqrtOp (adjoint T ⋅ T)) is positive ∧
      (sqrtOp (adjoint T ⋅ T)) is a square root of (adjoint T ⋅ T)
      using positive_product and 7.40
    := (sqrtOp_spec (adjoint T ⋅ T)).1
      ⟨‹IsFiniteDimensional V›, positive_product⟩
  By positive_product and 7.39,
      ∃! A : LinearMap V V, A is positive ∧ A is a square root of (adjoint T ⋅ T)
    := positive_sqrt_unique ‹IsFiniteDimensional V›
      ‹V ≠ {0}› positive_product
  By positive_R, square_root, this and Arta.Almanac.Logic.unique_equal,
      R = sqrtOp (adjoint T ⋅ T)
    := Arta.Almanac.Logic.unique_equal this ⟨positive_R, square_root⟩
      ‹IsPositive (sqrtOp (adjoint T ⋅ T)) ∧
        IsSquareRoot (sqrtOp (adjoint T ⋅ T)) (adjoint T ⋅ T)›
  By factorization, T = S ⋅ sqrtOp (adjoint T ⋅ T)
    := by rw [← this]; exact factorization
  Take S
  By unitary, S is unitary ∧ T = S ⋅ sqrtOp (adjoint T ⋅ T), as desired
    := ⟨unitary, this⟩

Theorem 7.93 polar_decomposition (polar decomposition)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Then ∃ S : LinearMap V V, S is unitary ∧
    T = S ⋅ sqrtOp (adjoint T ⋅ T)
Proof
  Choose s ∈ Fin (dim (range T)) → ℝ such that s lists the positive singular values of T,
      and call this values using singular_positive_list
    := singular_positive_list
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
  Choose e, f such that e is orthonormal ∧ f is orthonormal ∧
      ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition using values and 7.70
    := singular_value_decomposition
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› values
  We claim that ∀ k, 0 ≤ s k
    Let k ∈ Fin (dim (range T))
    By values, 0 ≤ s k
      := by linarith [values.1 k]
  Choose n, t, E, G such that
      (∀ k : Fin n, 0 ≤ t k) ∧ IsOrthonormalBasis V E ∧
        IsOrthonormalBasis V G ∧
        ∀ v : V, T v = ∑ k, (t k ⋅ ⟪v, E k⟫) • G k,
      and call this extended using decomposition and singular_extend_decomposition
    := singular_extend_decomposition ‹IsFiniteDimensional V› this
      decomposition.1 decomposition.2.1 decomposition.2.2
  By extended and singular_polar_factor,
      ∃ S : LinearMap V V, S is unitary ∧
        T = S ⋅ sqrtOp (adjoint T ⋅ T), as desired
    := singular_polar_factor
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      extended.1 extended.2.1 extended.2.2.1 extended.2.2.2

Definition 7.95 ball (ball)
  Define ball = {v : V | ‖v‖ < 1}

Definition 7.96 ellipsoid (ellipsoid with specified principal axes)
  Let n ∈ ℕ and s : Fin n → ℝ and f : Fin n → V
  Define ellipsoid s f =
    if IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) then
      {v : V | ∑ k, ‖⟪v, f k⟫‖ ^ 2 / (s k) ^ 2 < 1}
    else ∅

Definition 7.96(b) IsEllipsoid (ellipsoid)
  Let E ⊆ V
  E is an ellipsoid iff ∃ n : ℕ, ∃ s : Fin n → ℝ, ∃ f : Fin n → V,
    IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧
      E = ellipsoid s f

Definition 7.96(c) principalAxes (principal axes)
  Let n ∈ ℕ and s : Fin n → ℝ and f : Fin n → V
  Define principalAxes s f = fun k ↦ (s k : F) • f k

Definition 7.98 imageSet (image of a set)
  Let X be a set
  Let Y be a set
  Let T : X → Y and Ω ⊆ X
  Define imageSet T Ω = {T v | v ∈ Ω}

Theorem singular_invertible_decomposition
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is invertible
  Then ∃ n : ℕ, ∃ s : Fin n → ℝ, ∃ e f : Fin n → V,
    (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
      IsOrthonormalBasis V f ∧
      ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
Proof
  By 3.63, T is surjective
    := ((invertible_iff T).mp ‹IsInvertible T›).2
  By Arta.Almanac.Sets.eq_univ_of_forall, range T = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Hence dim (range T) = dim V, and call this full_dimension
    := congrArg dim this
  Choose s ∈ Fin (dim (range T)) → ℝ such that s lists the positive singular values of T,
      and call this values using singular_positive_list
    := singular_positive_list
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T
  Choose e ∈ Fin (dim (range T)) → V such that
      ∃ f : Fin (dim (range T)) → V,
        e is orthonormal ∧ f is orthonormal ∧
          ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k using values and 7.70
    := singular_value_decomposition
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› values
  Choose f ∈ Fin (dim (range T)) → V such that
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition
    := ‹∃ f : Fin (dim (range T)) → V,
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  By decomposition, full_dimension and 6.28, IsOrthonormalBasis V e
    := orthonormal_length_dim ‹IsFiniteDimensional V› decomposition.1 full_dimension
  By decomposition, full_dimension and 6.28, IsOrthonormalBasis V f
    := orthonormal_length_dim ‹IsFiniteDimensional V› decomposition.2.1 full_dimension
  Take dim (range T)
  Take s
  Take e
  Take f
  By values and decomposition,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k, as desired
    := ⟨values.1, ‹IsOrthonormalBasis V e›,
      ‹IsOrthonormalBasis V f›, decomposition.2.2⟩

Theorem singular_ball_image
  Let T be a linear map from V to V
  Let n ∈ ℕ and s : Fin n → ℝ and e, f : Fin n → V
  Suppose ∀ k, 0 < s k
  Suppose IsOrthonormalBasis V e
  Suppose IsOrthonormalBasis V f
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  Then T '' ball = ellipsoid s f
Proof
  We have ellipsoid s f = {w : V | ∑ k, ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2 < 1},
      and call this ellipsoid_membership
    := ite_eq_left ⟨‹IsOrthonormalBasis V f›, ‹∀ k, 0 < s k›⟩
  We claim that T '' ball ⊆ ellipsoid s f
    Let w ∈ T '' ball
    Choose v ∈ ball (V := V) such that T v = w, and call this witness
      := ‹w ∈ T '' ball›
    We claim that ∀ k ∈ Finset.univ,
        ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2 = ‖⟪v, e k⟫‖ ^ 2
      Let k ∈ (Finset.univ : Finset (Fin n))
      Because ∀ j, 0 < s j, 0 < s k
        := ‹∀ k, 0 < s k› k
      By singular_orthonormal_coordinate,
          ⟪T v, f k⟫ = s k ⋅ ⟪v, e k⟫
        := by rw [‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› v]; exact singular_orthonormal_coordinate _ k ‹IsOrthonormalBasis V f›.1
      By scaled_norm_square_divide, ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2 = ‖⟪v, e k⟫‖ ^ 2
        := by rw [this]; exact scaled_norm_square_divide ‹0 < s k› _
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ k, ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2) = ∑ k, ‖⟪v, e k⟫‖ ^ 2
      := Arta.Almanac.FiniteSums.sum_equal this
    By 6.30, (∑ k, ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2) = ‖v‖ ^ 2
      := by rw [this]; exact (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).2.1.symm
    By singular_vector_norm_nonnegative, 0 ≤ ‖v‖
      := singular_vector_norm_nonnegative v
    By witness, ‖v‖ < 1
      := witness.1
    Hence ‖v‖ ^ 2 < 1
      := by nlinarith
    Hence (∑ k, ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2) < 1
      := by rw [‹(∑ k, ‖⟪T v, f k⟫‖ ^ 2 / (s k) ^ 2) = ‖v‖ ^ 2›]; exact this
    By witness and ellipsoid_membership, w ∈ ellipsoid s f
      := by rw [ellipsoid_membership, ← witness.2]; exact this
  We claim that ellipsoid s f ⊆ T '' ball
    Let w ∈ ellipsoid s f
    Define a = fun k ↦ ⟪w, f k⟫ / s k
    Define v = ∑ k, a k • e k
    We claim that ∀ k ∈ Finset.univ,
        ‖a k‖ ^ 2 = ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2
      Let k ∈ (Finset.univ : Finset (Fin n))
      Because ∀ j, 0 < s j, 0 < s k
        := ‹∀ k, 0 < s k› k
      By this and norm_divide_real_squared,
          ‖a k‖ ^ 2 = ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2
        := norm_divide_real_squared this _
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ k, ‖a k‖ ^ 2) = ∑ k, ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2
      := Arta.Almanac.FiniteSums.sum_equal this
    By 6.24, ‖v‖ ^ 2 = ∑ k, ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2
      := by rw [← this]; exact norm_sq_orthonormal_combination ‹IsOrthonormalBasis V e›.1 a
    By ellipsoid_membership, (∑ k, ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2) < 1
      := by rw [ellipsoid_membership] at ‹w ∈ ellipsoid s f›; exact ‹(∑ k, ‖⟪w, f k⟫‖ ^ 2 / (s k) ^ 2) < 1›
    Hence ‖v‖ < 1
      := by nlinarith
    We claim that ∀ k ∈ Finset.univ,
        (s k ⋅ ⟪v, e k⟫) • f k = ⟪w, f k⟫ • f k
      Let k ∈ (Finset.univ : Finset (Fin n))
      By singular_orthonormal_coordinate, ⟪v, e k⟫ = a k
        := singular_orthonormal_coordinate a k ‹IsOrthonormalBasis V e›.1
      By indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
        := indexed_positive_real_cast_ne_zero ‹∀ k, 0 < s k› k
      By quotient_multiply_cancel, a k ⋅ s k = ⟪w, f k⟫
        := quotient_multiply_cancel _ this
      We have s k ⋅ a k = a k ⋅ s k
        := by ring
      Hence s k ⋅ ⟪v, e k⟫ = ⟪w, f k⟫
        := by rw [‹⟪v, e k⟫ = a k›, this]; exact ‹a k ⋅ s k = ⟪w, f k⟫›
      Thus (s k ⋅ ⟪v, e k⟫) • f k = ⟪w, f k⟫ • f k
        := congrArg (fun c : F ↦ c • f k) this
    By Arta.Almanac.FiniteSums.sum_equal, T v = ∑ k, ⟪w, f k⟫ • f k
      := by rw [‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› v]; exact Arta.Almanac.FiniteSums.sum_equal this
    By 6.30, T v = w
      := by rw [this]; exact (orthonormal_expansion w w ‹IsOrthonormalBasis V f›).1.symm
    Thus w ∈ T '' ball, as desired
      := ⟨v, ‹‖v‖ < 1›, this⟩
  By Arta.Almanac.Sets.subset_antisymm, T '' ball = ellipsoid s f, as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹T '' ball ⊆ ellipsoid s f› this

Theorem 7.99 ball_image_ellipsoid (invertible operator takes ball to ellipsoid)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is invertible
  Then (T '' ball) is an ellipsoid
Proof
  Choose n ∈ ℕ such that ∃ s : Fin n → ℝ, ∃ e f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k using singular_invertible_decomposition
    := singular_invertible_decomposition
      ‹IsFiniteDimensional V› ‹V ≠ {0}› ‹IsInvertible T›
  Choose s ∈ Fin n → ℝ such that ∃ e f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
    := ‹∃ s : Fin n → ℝ, ∃ e f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  Choose e ∈ Fin n → V such that ∃ f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
    := ‹∃ e f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  Choose f ∈ Fin n → V such that
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition
    := ‹∃ f : Fin n → V,
      (∀ k, 0 < s k) ∧ IsOrthonormalBasis V e ∧
        IsOrthonormalBasis V f ∧
        ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  By decomposition and singular_ball_image, T '' ball = ellipsoid s f
    := singular_ball_image decomposition.1 decomposition.2.1 decomposition.2.2.1 decomposition.2.2.2
  Take n
  Take s
  Take f
  By decomposition, IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧
      T '' ball = ellipsoid s f, as desired
    := ⟨decomposition.2.2.1, decomposition.1, this⟩

Theorem singular_positive_diagonal_map
  Suppose V is finite-dimensional
  Let n ∈ ℕ and s : Fin n → ℝ and f : Fin n → V
  Suppose ∀ k, 0 < s k
  Suppose IsOrthonormalBasis V f
  Then ∃ S : LinearMap V V, S is invertible ∧
    ∀ v : V, S v = ∑ k, (s k ⋅ ⟪v, f k⟫) • f k
Proof
  By 3.4, ∃! S : LinearMap V V, ∀ k, S (f k) = (s k : F) • f k
    := linear_map_lemma (fun k ↦ (s k : F) • f k) ‹IsOrthonormalBasis V f›.2
  Choose S ∈ LinearMap V V such that ∀ k, S (f k) = (s k : F) • f k,
      and call this images using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  We claim that S is surjective, and call this onto
    Let w ∈ V
    Define a = fun k ↦ ⟪w, f k⟫ / s k
    We claim that ∀ k ∈ Finset.univ, a k • S (f k) = ⟪w, f k⟫ • f k
      Let k ∈ (Finset.univ : Finset (Fin n))
      By indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
        := indexed_positive_real_cast_ne_zero ‹∀ k, 0 < s k› k
      By quotient_multiply_cancel, a k ⋅ s k = ⟪w, f k⟫
        := quotient_multiply_cancel _ this
      By images, a k • S (f k) = ⟪w, f k⟫ • f k
        := by rw [images, ← VectorSpace.scalar_associativity, this]
    By linear_map_combination and Arta.Almanac.FiniteSums.sum_equal,
        S (∑ k, a k • f k) = ∑ k, ⟪w, f k⟫ • f k
      := by rw [linear_map_combination S f a]; exact Arta.Almanac.FiniteSums.sum_equal this
    By 6.30, S (∑ k, a k • f k) = w
      := by rw [this]; exact (orthonormal_expansion w w ‹IsOrthonormalBasis V f›).1.symm
    Take ∑ k, a k • f k
    Then S (∑ k, a k • f k) = w, as desired
      := this
  By onto and 3.65, S is invertible
    := by rw [(invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› rfl S).1,
        (invertible_injective_surjective
          ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› rfl S).2.1]; exact onto
  By images and singular_map_basis_formula,
      ∀ v : V, S v = ∑ k, (s k ⋅ ⟪v, f k⟫) • f k
    := singular_map_basis_formula ‹IsOrthonormalBasis V f› images
  Take S
  Then S is invertible ∧ ∀ v : V, S v = ∑ k, (s k ⋅ ⟪v, f k⟫) • f k, as desired
    := ⟨‹IsInvertible S›, this⟩

Theorem 7.101 ellipsoid_image_ellipsoid (invertible operator takes ellipsoids to ellipsoids)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is invertible
  Let E ⊆ V
  Suppose E is an ellipsoid
  Then (T '' E) is an ellipsoid
Proof
  Choose n ∈ ℕ such that ∃ s : Fin n → ℝ, ∃ f : Fin n → V,
      IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧ E = ellipsoid s f
    := ‹IsEllipsoid E›
  Choose s ∈ Fin n → ℝ such that ∃ f : Fin n → V,
      IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧ E = ellipsoid s f
    := ‹∃ s : Fin n → ℝ, ∃ f : Fin n → V,
      IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧ E = ellipsoid s f›
  Choose f ∈ Fin n → V such that
      IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧ E = ellipsoid s f,
      and call this axes
    := ‹∃ f : Fin n → V,
      IsOrthonormalBasis V f ∧ (∀ k, 0 < s k) ∧ E = ellipsoid s f›
  Choose S ∈ LinearMap V V such that S is invertible ∧
      ∀ v : V, S v = ∑ k, (s k ⋅ ⟪v, f k⟫) • f k,
      and call this diagonal using axes and singular_positive_diagonal_map
    := singular_positive_diagonal_map ‹IsFiniteDimensional V› axes.2.1 axes.1
  By axes, diagonal and singular_ball_image, S '' ball = ellipsoid s f
    := singular_ball_image axes.2.1 axes.1 axes.1 diagonal.2
  By axes, S '' ball = E, and call this image_ball
    := this.trans axes.2.2.symm
  We have T is surjective, and call this onto_T using 3.63
    := ((invertible_iff T).mp ‹IsInvertible T›).2
  We have S is surjective, and call this onto_S using diagonal and 3.63
    := ((invertible_iff S).mp diagonal.1).2
  We claim that (T ⋅ S) is surjective, and call this onto
    Let w ∈ V
    Choose u ∈ V such that T u = w using onto_T
      := onto_T w
    Choose v ∈ V such that S v = u using onto_S
      := onto_S u
    By operator_composition_apply, (T ⋅ S) v = w
      := by rw [operator_composition_apply, this]; exact ‹T u = w›
    Take v
    Then (T ⋅ S) v = w, as desired
      := this
  By onto and 3.65, (T ⋅ S) is invertible
    := by rw [(invertible_injective_surjective
      ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› rfl (T ⋅ S)).1,
        (invertible_injective_surjective
          ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› rfl (T ⋅ S)).2.1]; exact onto
  By 7.99, ((T ⋅ S) '' ball) is an ellipsoid
    := ball_image_ellipsoid ‹IsFiniteDimensional V› ‹V ≠ {0}› this
  We claim that T '' E = (T ⋅ S) '' ball
    We claim that T '' E ⊆ (T ⋅ S) '' ball
      Let w ∈ T '' E
      Choose u ∈ E such that T u = w, and call this witness
        := ‹w ∈ T '' E›
      By image_ball and witness, u ∈ S '' ball
        := by rw [image_ball]; exact witness.1
      Choose v ∈ ball (V := V) such that S v = u, and call this preimage
        := this
      By preimage, witness and operator_composition_apply, (T ⋅ S) v = w
        := by rw [operator_composition_apply, preimage.2]; exact witness.2
      Thus w ∈ (T ⋅ S) '' ball, as desired
        := ⟨v, preimage.1, this⟩
    We claim that (T ⋅ S) '' ball ⊆ T '' E
      Let w ∈ (T ⋅ S) '' ball
      Choose v ∈ ball (V := V) such that (T ⋅ S) v = w, and call this witness
        := ‹w ∈ (T ⋅ S) '' ball›
      By image_ball and witness, S v ∈ E
        := by rw [← image_ball]; exact ⟨v, witness.1, rfl⟩
      By witness and operator_composition_apply, T (S v) = w
        := by rw [← operator_composition_apply T S v]; exact witness.2
      Thus w ∈ T '' E, as desired
        := ⟨S v, ‹S v ∈ E›, this⟩
    Thus T '' E = (T ⋅ S) '' ball using Arta.Almanac.Sets.subset_antisymm
      := Arta.Almanac.Sets.subset_antisymm
        ‹T '' E ⊆ (T ⋅ S) '' ball› this
  Thus (T '' E) is an ellipsoid, as desired
    := by rw [this]; exact ‹IsEllipsoid ((T ⋅ S) '' ball)›

Definition 7.102 openParallelepiped (parallelepiped with specified edges)
  Let n ∈ ℕ and v : Fin n → V
  Define openParallelepiped v = {w : V | ∃ a : Fin n → ℝ,
    (∀ k, 0 < a k ∧ a k < 1) ∧ w = ∑ k, (a k : F) • v k}

Definition 7.102(b) IsParallelepiped (parallelepiped)
  Let P ⊆ V
  P is a parallelepiped iff ∃ n : ℕ, ∃ u : V, ∃ v : Fin n → V,
    v is a basis of V ∧ P = translate u (openParallelepiped v)

Definition 7.102(c) edges (edges of a parallelepiped)
  Let n ∈ ℕ and v : Fin n → V and P ⊆ V
  v is an edge list of P iff v is a basis of V ∧
    ∃ u : V, P = translate u (openParallelepiped v)

Theorem singular_parallelepiped_linear_image
  Let u ∈ V and n ∈ ℕ and v : Fin n → V
  Let T be a linear map from V to V
  Then T '' translate u (openParallelepiped v) =
    translate (T u) (openParallelepiped (fun k ↦ T (v k)))
Proof
  Define w = fun k : Fin n ↦ T (v k)
  We claim that T '' translate u (openParallelepiped v) ⊆
      translate (T u) (openParallelepiped w)
    Let y ∈ T '' translate u (openParallelepiped v)
    Choose x ∈ translate u (openParallelepiped v) such that T x = y, and call this hx
      := ‹y ∈ T '' translate u (openParallelepiped v)›
    Choose z ∈ openParallelepiped v such that x = u + z, and call this hz using hx
      := hx.1
    Choose a ∈ Fin n → ℝ such that (∀ k, 0 < a k ∧ a k < 1) ∧
        z = ∑ k, (a k : F) • v k, and call this ha using hz
      := hz.1
    We have y = T u + ∑ k, (a k : F) • w k using hx, hz, ha and linear_map_combination
      := by rw [← hx.2, hz.2, LinearMap.additivity, ha.2, linear_map_combination]
    Then y ∈ translate (T u) (openParallelepiped w) using ha
      := ⟨_, ⟨a, ha.1, rfl⟩, this⟩
  We claim that translate (T u) (openParallelepiped w) ⊆
      T '' translate u (openParallelepiped v)
    Let y ∈ translate (T u) (openParallelepiped w)
    Choose z ∈ openParallelepiped w such that y = T u + z, and call this hz
      := ‹y ∈ translate (T u) (openParallelepiped w)›
    Choose a ∈ Fin n → ℝ such that (∀ k, 0 < a k ∧ a k < 1) ∧
        z = ∑ k, (a k : F) • w k, and call this ha using hz
      := hz.1
    We have T (u + ∑ k, (a k : F) • v k) = y using hz, ha and linear_map_combination
      := by rw [LinearMap.additivity, linear_map_combination, ← ha.2, hz.2]
    Then y ∈ T '' translate u (openParallelepiped v) using ha
      := ⟨_, ⟨_, ⟨a, ha.1, rfl⟩, rfl⟩, this⟩
  Thus T '' translate u (openParallelepiped v) =
      translate (T u) (openParallelepiped w), as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹T '' translate u (openParallelepiped v) ⊆
        translate (T u) (openParallelepiped w)› this

Theorem 7.104 parallelepiped_image (invertible operator takes parallelepipeds to parallelepipeds)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let u ∈ V and n ∈ ℕ and v : Fin n → V
  Suppose v is a basis of V
  Let T be a linear map from V to V
  Suppose T is invertible
  Then (fun k ↦ T (v k)) is a basis of V ∧
    T '' translate u (openParallelepiped v) =
      translate (T u) (openParallelepiped (fun k ↦ T (v k)))
Proof
  By 3.63, T is injective ∧ T is surjective, and call this both
    := (invertible_iff T).mp ‹IsInvertible T›
  We claim that ∀ z : V, z ∈ {y : V | ∃ x ∈ (Set.univ : Set V), y = T x}
    Let z ∈ V
    Choose x ∈ V such that T x = z using both
      := both.2 z
    Take x
    Then x ∈ (Set.univ : Set V) ∧ z = T x
      := ⟨True.intro, this.symm⟩
  By Arta.Almanac.Sets.eq_univ_of_forall, {y : V | ∃ x ∈ (Set.univ : Set V), y = T x} = Set.univ,
      and call this everything
    := Arta.Almanac.Sets.eq_univ_of_forall this
  By basis_image_injective and both,
      (fun k ↦ T (v k)) is a basis of {y : V | ∃ x ∈ (Set.univ : Set V), y = T x}
    := basis_image_injective ‹IsBasis v Set.univ› both.1
  By everything, (fun k ↦ T (v k)) is a basis of V
    := by rw [← everything]; exact this
  By singular_parallelepiped_linear_image,
      (fun k ↦ T (v k)) is a basis of V ∧
        T '' translate u (openParallelepiped v) =
          translate (T u) (openParallelepiped (fun k ↦ T (v k))), as desired
    := ⟨this, singular_parallelepiped_linear_image u v T⟩

Definition 7.105 IsBox (box)
  Let B ⊆ V
  B is a box iff ∃ n : ℕ, ∃ u : V, ∃ r : Fin n → ℝ, ∃ e : Fin n → V,
    (∀ k, 0 < r k) ∧ IsOrthonormalBasis V e ∧
      B = translate u (openParallelepiped (fun k ↦ (r k : F) • e k))

Theorem 7.107 box_image_box (every invertible operator takes some boxes to boxes)
  Suppose V is finite-dimensional
  Suppose V ≠ {0}
  Let T be a linear map from V to V
  Suppose T is invertible
  Let n ∈ ℕ and s : Fin n → ℝ and e, f : Fin n → V
  Suppose List.ofFn s = List.ofFn (singularValues T)
  Suppose IsOrthonormalBasis V e
  Suppose IsOrthonormalBasis V f
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
  Then ∀ r : Fin n → ℝ, (∀ k, 0 < r k) → ∀ u : V,
    (∀ k, 0 < r k ⋅ s k) ∧
      T '' translate u (openParallelepiped (fun k ↦ (r k : F) • e k)) =
        translate (T u) (openParallelepiped (fun k ↦ ((r k ⋅ s k : ℝ) : F) • f k))
Proof
  Let r ∈ Fin n → ℝ
  Suppose ∀ k, 0 < r k
  Let u ∈ V
  By 3.63, T is injective ∧ T is surjective
    := (invertible_iff T).mp ‹IsInvertible T›
  By 7.68, ∀ k, singularValues T k ≠ 0, and call this nonzero
    := (positive_singularValues ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional V› ‹V ≠ {0}› T).1.mp this.1
  By 7.65, ∀ k, 0 ≤ singularValues T k, and call this nonnegative
    := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).1
  We claim that ∀ k, 0 < s k, and call this positive_values
    Let k ∈ Fin n
    We have s k ∈ List.ofFn (singularValues T)
      := by rw [← ‹List.ofFn s = List.ofFn (singularValues T)›]; exact List.mem_ofFn.mpr ⟨k, rfl⟩
    Choose j ∈ Fin (dim V) such that singularValues T j = s k
      := List.mem_ofFn.mp this
    By nonnegative, 0 ≤ s k
      := by rw [← this]; exact nonnegative j
    Suppose for a contradiction that ¬ 0 < s k
    We have s k = 0
      := by linarith only [‹0 ≤ s k›, ‹¬ 0 < s k›]
    By nonzero, s k ≠ 0, a contradiction
      := by rw [← ‹singularValues T j = s k›]; exact nonzero j
  We claim that ∀ k, 0 < r k ⋅ s k, and call this positive
    Let k ∈ Fin n
    We have 0 < r k
      := ‹∀ k, 0 < r k› k
    We have 0 < s k using positive_values
      := positive_values k
    Then 0 < r k ⋅ s k, as desired
      := by positivity
  We have T '' translate u (openParallelepiped (fun k ↦ (r k : F) • e k)) =
      translate (T u) (openParallelepiped (fun k ↦ T ((r k : F) • e k)))
      using singular_parallelepiped_linear_image
    := singular_parallelepiped_linear_image u (fun k ↦ (r k : F) • e k) T
  We claim that (fun k ↦ T ((r k : F) • e k)) =
      fun k ↦ ((r k ⋅ s k : ℝ) : F) • f k
    It suffices to show that ∀ k, T ((r k : F) • e k) = ((r k ⋅ s k : ℝ) : F) • f k
      := funext
    Let k ∈ Fin n
    We have T (e k) = (s k : F) • f k using singular_decomposition_basis_image
      := singular_decomposition_basis_image
        ‹IsOrthonormalBasis V e›.1
        ‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› k
    Hence T ((r k : F) • e k) = (r k : F) • ((s k : F) • f k)
      := by rw [LinearMap.homogeneity, this]
    By real_cast_product, T ((r k : F) • e k) = ((r k ⋅ s k : ℝ) : F) • f k, as desired
      := by rw [this, ← VectorSpace.scalar_associativity, ← real_cast_product]
  Then T '' translate u (openParallelepiped (fun k ↦ (r k : F) • e k)) =
      translate (T u) (openParallelepiped (fun k ↦ ((r k ⋅ s k : ℝ) : F) • f k))
    := by rw [← this]; exact ‹T '' translate u (openParallelepiped (fun k ↦ (r k : F) • e k)) =
      translate (T u) (openParallelepiped (fun k ↦ T ((r k : F) • e k)))›
  Thus (∀ k, 0 < r k ⋅ s k) ∧
      T '' translate u (openParallelepiped (fun k ↦ (r k : F) • e k)) =
        translate (T u) (openParallelepiped (fun k ↦ ((r k ⋅ s k : ℝ) : F) • f k)), as desired
      using positive
    := ⟨positive, this⟩

end Operators

-- The book's volume (7.109, p. 292) is approximately a sum over finitely many disjoint boxes. Here it is
-- the infimum over countable covers by open boxes, which is Lebesgue outer measure. The book's equation
-- for a box, 7.108, is then the theorem `volume_box`.
Definition 7.108 boxVolume (volume of a box)
  Let n ∈ ℕ and r : Fin n → ℝ
  Define boxVolume r = ENNReal.ofReal (∏ k, r k)

Definition 7.109 volume (volume)
  Let U be an inner product space over ℝ
  Let Ω ⊆ U
  Define volume Ω = sInf {a : ℝ≥0∞ |
    ∃ e : Fin (dim U) → U,
    ∃ I : Set ℕ, ∃ u : ℕ → U,
    ∃ r : ℕ → Fin (dim U) → ℝ,
      IsOrthonormalBasis (F := ℝ) U e ∧
      (∀ i ∈ I, ∀ k, 0 < r i k) ∧
      Ω ⊆ ⋃ i ∈ I,
        translate (u i) (openParallelepiped (F := ℝ) (fun k ↦ r i k • e k)) ∧
      a = ∑' i, if i ∈ I then boxVolume (r i) else 0}

Theorem volume_coordinate_equivalence
  Let U be an inner product space over ℝ
  Let n ∈ ℕ and b : Fin n → U
  Suppose IsOrthonormalBasis (F := ℝ) U b
  Then ∃ c : U ≃ (Fin n → ℝ), ∀ v k, c v k = ⟪v, b k⟫
Proof
  Define coordinates = fun v : U ↦ fun k ↦ ⟪v, b k⟫
  Define combine = fun a : Fin n → ℝ ↦ ∑ k, a k • b k
  We claim that ∀ v, combine (coordinates v) = v
    Let v ∈ U
    By 6.30, combine (coordinates v) = v, as desired
      := (orthonormal_expansion v v ‹IsOrthonormalBasis (F := ℝ) U b›).1.symm
  We claim that ∀ a, coordinates (combine a) = a
    Let a ∈ Fin n → ℝ
    It suffices to show that ∀ k, coordinates (combine a) k = a k
      := funext
    Let k ∈ Fin n
    By singular_orthonormal_coordinate, coordinates (combine a) k = a k, as desired
      := singular_orthonormal_coordinate a k ‹IsOrthonormalBasis (F := ℝ) U b›.1
  Choose c ∈ U ≃ (Fin n → ℝ) such that ∀ v, c v = coordinates v, and call this choice
    := ⟨⟨coordinates, combine, ‹∀ v, combine (coordinates v) = v›, this⟩, fun v ↦ rfl⟩
  Take c
  Let v ∈ U
  Let k ∈ Fin n
  Then c v k = ⟪v, b k⟫, as desired using choice
    := by rw [choice v]

Theorem volume_coordinate_frame
  Let U be an inner product space over ℝ
  Let n ∈ ℕ and b, e : Fin n → U and c : U ≃ (Fin n → ℝ)
  Suppose ∀ v k, c v k = ⟪v, b k⟫
  Let u ∈ U and r : Fin n → ℝ
  Then c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) =
    Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪e i, b k⟫)
Proof
  Define frame = fun i k ↦ ⟪e i, b k⟫
  Define parametrization = fun a : Fin n → ℝ ↦ u + ∑ i, a i • (r i • e i)
  Define image = fun a : Fin n → ℝ ↦ fun k ↦ c u k + ∑ i, (r i ⋅ a i) ⋅ frame i k
  We claim that ∀ a, c (parametrization a) = image a, and call this formula
    Let a ∈ Fin n → ℝ
    It suffices to show that ∀ k, c (parametrization a) k = image a k
      := funext
    Let k ∈ Fin n
    We have ⟪u + ∑ i, a i • (r i • e i), b k⟫ =
        ⟪u, b k⟫ + ⟪∑ i, a i • (r i • e i), b k⟫
      := InnerProductSpace.inner_product_laws.2.2.1 _ _ _
    By singular_inner_combination,
        c (parametrization a) k = c u k + ∑ i, a i ⋅ ⟪r i • e i, b k⟫
      := by
        rw [‹∀ v k, c v k = ⟪v, b k⟫›]
        rw (transparency := .default)
          [this, singular_inner_combination (F := ℝ), ← ‹∀ v k, c v k = ⟪v, b k⟫› u k]
        exact rfl
    We claim that ∀ i ∈ Finset.univ,
        a i ⋅ ⟪r i • e i, b k⟫ = (r i ⋅ a i) ⋅ frame i k
      Let i ∈ (Finset.univ : Finset (Fin n))
      We have ⟪r i • e i, b k⟫ = r i ⋅ frame i k
        := InnerProductSpace.inner_product_laws.2.2.2.1 _ _ _
      Thus a i ⋅ ⟪r i • e i, b k⟫ = (r i ⋅ a i) ⋅ frame i k, as desired
        := by rw [this]; ring
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ i, a i ⋅ ⟪r i • e i, b k⟫) = ∑ i, (r i ⋅ a i) ⋅ frame i k
      := Arta.Almanac.FiniteSums.sum_equal this
    Thus c (parametrization a) k = image a k, as desired
      := by rw [‹c (parametrization a) k = c u k +
        ∑ i, a i ⋅ ⟪r i • e i, b k⟫›, this]
  We claim that (c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) ⊆
      Arta.Almanac.Volume.frameBox (c u) r frame)
    Let y ∈ c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))
    Choose x ∈ translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) such that c x = y,
        and call this preimage
      := ‹y ∈ c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))›
    Choose z ∈ openParallelepiped (F := ℝ) (fun k ↦ r k • e k) such that x = u + z,
        and call this translated using preimage
      := preimage.1
    Choose a ∈ Fin n → ℝ such that (∀ k, 0 < a k ∧ a k < 1) ∧
        z = ∑ k, a k • (r k • e k), and call this parameters using translated
      := translated.1
    By Arta.Almanac.Volume.unit_rectangle_membership, a ∈ Arta.Almanac.Volume.rectangle 0 (fun _ ↦ 1)
        using parameters
      := (Arta.Almanac.Volume.unit_rectangle_membership a).mpr parameters.1
    We have image a = y using formula, preimage, translated and parameters
      := by rw [← formula, ← preimage.2, translated.2, parameters.2]
    Then y ∈ Arta.Almanac.Volume.frameBox (c u) r frame, as desired
      := ⟨a, ‹a ∈ Arta.Almanac.Volume.rectangle 0 (fun _ ↦ 1)›, this⟩
  We claim that (Arta.Almanac.Volume.frameBox (c u) r frame ⊆
      c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)))
    Let y ∈ Arta.Almanac.Volume.frameBox (c u) r frame
    Choose a ∈ Arta.Almanac.Volume.rectangle (0 : Fin n → ℝ) (fun _ ↦ 1) such that image a = y,
        and call this parameters
      := ‹y ∈ Arta.Almanac.Volume.frameBox (c u) r frame›
    By Arta.Almanac.Volume.unit_rectangle_membership, ∀ k, 0 < a k ∧ a k < 1 using parameters
      := (Arta.Almanac.Volume.unit_rectangle_membership a).mp parameters.1
    We have parametrization a ∈ translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))
      := ⟨_, ⟨a, this, rfl⟩, rfl⟩
    We have c (parametrization a) = y using formula and parameters
      := by rw [formula a]; exact parameters.2
    Then y ∈ c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)), as desired
      := ⟨parametrization a,
        ‹parametrization a ∈ translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))›, this⟩
  By Arta.Almanac.Sets.subset_antisymm,
      c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) =
        Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪e i, b k⟫), as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) ⊆
        Arta.Almanac.Volume.frameBox (c u) r frame› this

Theorem volume_orthogonal_frame
  Let U be an inner product space over ℝ
  Let n ∈ ℕ and b, e : Fin n → U
  Suppose IsOrthonormalBasis (F := ℝ) U b
  Suppose e is orthonormal
  Then ∀ i j, (∑ k : Fin n, ⟪e i, b k⟫ ⋅ ⟪e j, b k⟫) =
    if i = j then 1 else 0
Proof
  Let i ∈ Fin n
  Let j ∈ Fin n
  By 6.30, ⟪e i, e j⟫ =
      ∑ k : Fin n, ⟪e i, b k⟫ ⋅ star ⟪e j, b k⟫
    := (orthonormal_expansion (e i) (e j) ‹IsOrthonormalBasis (F := ℝ) U b›).2.2
  We have (∑ k : Fin n, ⟪e i, b k⟫ ⋅ ⟪e j, b k⟫) =
      ⟪e i, e j⟫
    := this.symm
  Thus (∑ k : Fin n, ⟪e i, b k⟫ ⋅ ⟪e j, b k⟫) =
      if i = j then 1 else 0, as desired
    := by rw [this]; exact ‹IsOrthonormal (F := ℝ) e› i j

Theorem volume_frame_identity
  Let U be an inner product space over ℝ
  Let n ∈ ℕ and b : Fin n → U
  Suppose b is orthonormal
  Then (fun i k ↦ ⟪b i, b k⟫) = fun i k ↦ if i = k then 1 else 0
Proof
  It suffices to show that ∀ i,
      (fun k ↦ ⟪b i, b k⟫) = fun k ↦ if i = k then 1 else 0
    := funext
  Let i ∈ Fin n
  It suffices to show that ∀ k, ⟪b i, b k⟫ = if i = k then 1 else 0
    := funext
  Let k ∈ Fin n
  Because b is orthonormal, ⟪b i, b k⟫ = if i = k then 1 else 0, as desired
    := ‹IsOrthonormal (F := ℝ) b› i k

Theorem volume_in_coordinates
  Let U be an inner product space over ℝ
  Let b : Fin (dim U) → U
  Let c : U ≃ (Fin (dim U) → ℝ)
  Suppose IsOrthonormalBasis (F := ℝ) U b
  Suppose ∀ v k, c v k = ⟪v, b k⟫
  Let Ω ⊆ U
  Then volume Ω = MeasureTheory.volume (c '' Ω)
Proof
  Define good = fun e : Fin (dim U) → U ↦
    IsOrthonormalBasis (F := ℝ) U e
  Define box = fun e : Fin (dim U) → U ↦
    fun u : U ↦ fun r : Fin (dim U) → ℝ ↦
      translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))
  We claim that ∀ e, good e → ∀ u r, (∀ k, 0 < r k) →
      MeasureTheory.volume (c '' box e u r) = ENNReal.ofReal (∏ k, r k)
    Let e ∈ Fin (dim U) → U
    Suppose good e
    Let u ∈ U
    Let r ∈ Fin (dim U) → ℝ
    Suppose ∀ k, 0 < r k
    By volume_coordinate_frame, c '' box e u r =
        Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪e i, b k⟫),
        and call this frame_image
      := volume_coordinate_frame e ‹∀ v k, c v k = ⟪v, b k⟫› u r
    By volume_orthogonal_frame, ∀ i j,
        (∑ k : Fin (dim U),
          ⟪e i, b k⟫ ⋅ ⟪e j, b k⟫) =
          if i = j then 1 else 0
      := volume_orthogonal_frame ‹IsOrthonormalBasis (F := ℝ) U b› ‹good e›.1
    By Arta.Almanac.Volume.frameBox_measure, MeasureTheory.volume (c '' box e u r) =
        ENNReal.ofReal (∏ k, r k), as desired using frame_image
      := by rw [frame_image]; exact Arta.Almanac.Volume.frameBox_measure (c u) ‹∀ k, 0 < r k› this
  We claim that ∀ u r, (∀ k, 0 < r k) → c '' box b u r = Arta.Almanac.Volume.rectangle (c u) r
    Let u ∈ U
    Let r ∈ Fin (dim U) → ℝ
    Suppose ∀ k, 0 < r k
    By volume_coordinate_frame, c '' box b u r =
        Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪b i, b k⟫)
      := volume_coordinate_frame b ‹∀ v k, c v k = ⟪v, b k⟫› u r
    We have c '' box b u r = Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ if i = k then 1 else 0)
        using volume_frame_identity
      := by rw [this, volume_frame_identity ‹IsOrthonormalBasis (F := ℝ) U b›.1]
    By Arta.Almanac.Volume.diagonal_frameBox, c '' box b u r = Arta.Almanac.Volume.rectangle (c u) r,
        as desired
      := by rw [this]; exact Arta.Almanac.Volume.diagonal_frameBox (c u) ‹∀ k, 0 < r k›
  By Arta.Almanac.Volume.coverInfimum_coordinates, volume Ω = MeasureTheory.volume (c '' Ω),
      as desired
    := Arta.Almanac.Volume.coverInfimum_coordinates Ω ‹IsOrthonormalBasis (F := ℝ) U b›
      ‹∀ e, good e → ∀ u r, (∀ k, 0 < r k) →
        MeasureTheory.volume (c '' box e u r) = ENNReal.ofReal (∏ k, r k)› this

Theorem volume_box (7.108 volume of a box)
  Let U be an inner product space over ℝ
  Suppose U is finite-dimensional
  Suppose U ≠ {0}
  Let n ∈ ℕ and u ∈ U and r : Fin n → ℝ and e : Fin n → U
  Suppose ∀ k, 0 < r k
  Suppose IsOrthonormalBasis (F := ℝ) U e
  Then volume (translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))) =
    ENNReal.ofReal (∏ k, r k)
Proof
  We have IsOrthonormalBasis (F := ℝ) U e, and call this basis
    := ‹IsOrthonormalBasis (F := ℝ) U e›
  By dim_eq_length, n = dim U using basis
    := (dim_eq_length basis.2).symm
  Substituting dim U for n
    := this
  Choose c ∈ U ≃ (Fin (dim U) → ℝ) such that
      ∀ v k, c v k = ⟪v, e k⟫, and call this coordinates
      using volume_coordinate_equivalence and basis
    := volume_coordinate_equivalence basis
  By volume_in_coordinates, volume (translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))) =
      MeasureTheory.volume (c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))),
      and call this in_coordinates using basis and coordinates
    := volume_in_coordinates basis coordinates _
  By volume_coordinate_frame, c '' translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k)) =
      Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪e i, e k⟫),
      and call this frame_image using coordinates
    := volume_coordinate_frame e coordinates u r
  By volume_orthogonal_frame, ∀ i j,
      (∑ k : Fin (dim U),
        ⟪e i, e k⟫ ⋅ ⟪e j, e k⟫) =
        if i = j then 1 else 0 using basis
    := volume_orthogonal_frame basis basis.1
  By Arta.Almanac.Volume.frameBox_measure,
      MeasureTheory.volume (Arta.Almanac.Volume.frameBox (c u) r
        (fun i k ↦ ⟪e i, e k⟫)) = ENNReal.ofReal (∏ k, r k)
    := Arta.Almanac.Volume.frameBox_measure (c u) ‹∀ k, 0 < r k› this
  Thus volume (translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))) =
      ENNReal.ofReal (∏ k, r k), as desired using in_coordinates and frame_image
    := by rw [in_coordinates, frame_image, this]

Theorem volume_basis_infimum
  Let U be an inner product space over ℝ
  Let b : Fin (dim U) → U and Ω ⊆ U
  Suppose IsOrthonormalBasis (F := ℝ) U b
  Then volume Ω = Arta.Almanac.Volume.boxInfimum
    (fun u r ↦ translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • b k))) Ω
Proof
  Define box = fun u : U ↦ fun r : Fin (dim U) → ℝ ↦
    translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • b k))
  Choose c ∈ U ≃ (Fin (dim U) → ℝ) such that
      ∀ v k, c v k = ⟪v, b k⟫, and call this coordinates
      using volume_coordinate_equivalence
    := volume_coordinate_equivalence ‹IsOrthonormalBasis (F := ℝ) U b›
  We claim that ∀ u r, (∀ k, 0 < r k) → c '' box u r = Arta.Almanac.Volume.rectangle (c u) r
    Let u ∈ U
    Let r ∈ Fin (dim U) → ℝ
    Suppose ∀ k, 0 < r k
    By volume_coordinate_frame, c '' box u r =
        Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ ⟪b i, b k⟫)
        using coordinates
      := volume_coordinate_frame b coordinates u r
    We have c '' box u r = Arta.Almanac.Volume.frameBox (c u) r (fun i k ↦ if i = k then 1 else 0)
        using volume_frame_identity
      := by rw [this, volume_frame_identity ‹IsOrthonormalBasis (F := ℝ) U b›.1]
    By Arta.Almanac.Volume.diagonal_frameBox, c '' box u r = Arta.Almanac.Volume.rectangle (c u) r,
        as desired
      := by rw [this]; exact Arta.Almanac.Volume.diagonal_frameBox (c u) ‹∀ k, 0 < r k›
  By Arta.Almanac.Volume.boxInfimum_coordinates, Arta.Almanac.Volume.boxInfimum box Ω =
      MeasureTheory.volume (c '' Ω)
    := Arta.Almanac.Volume.boxInfimum_coordinates Ω this
  By volume_in_coordinates, volume Ω = MeasureTheory.volume (c '' Ω) using coordinates
    := volume_in_coordinates ‹IsOrthonormalBasis (F := ℝ) U b› coordinates Ω
  Thus volume Ω = Arta.Almanac.Volume.boxInfimum
      (fun u r ↦ translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • b k))) Ω, as desired
    := this.trans ‹Arta.Almanac.Volume.boxInfimum box Ω = MeasureTheory.volume (c '' Ω)›.symm

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem volume_singular_bases
  Let U be an inner product space over ℝ
  Suppose U is finite-dimensional
  Suppose U ≠ {0}
  Let T be a linear map from U to U
  Suppose T is invertible
  Then (∀ k, 0 < singularValues T k) ∧
    ∃ e f : Fin (dim U) → U,
      IsOrthonormalBasis (F := ℝ) U e ∧
      IsOrthonormalBasis (F := ℝ) U f ∧
      ∀ v, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k
Proof
  By 3.63, T is injective
    := ((invertible_iff T).mp ‹IsInvertible T›).1
  By 7.68, ∀ k, singularValues T k ≠ 0, and call this nonzero_values
    := (positive_singularValues
      ‹IsFiniteDimensional U› ‹U ≠ {0}›
      ‹IsFiniteDimensional U› ‹U ≠ {0}› T).1.mp this
  We claim that ∀ k, 0 < singularValues T k, and call this positive
    Let k ∈ Fin (dim U)
    By 7.65, ∀ j, 0 ≤ singularValues T j
      := ((singularValues_spec T).1 ‹IsFiniteDimensional U›).1
    Hence 0 ≤ singularValues T k
      := this k
    Suppose for a contradiction that ¬ 0 < singularValues T k
    We have singularValues T k = 0
      := by linarith only [‹0 ≤ singularValues T k›, ‹¬ 0 < singularValues T k›]
    By nonzero_values, singularValues T k ≠ 0, a contradiction
      := nonzero_values k
  Define accepted = fun a : ℝ ↦ decide (0 < a)
  We claim that ∀ k, accepted (singularValues T k) = true
    Let k ∈ Fin (dim U)
    By positive, 0 < singularValues T k
      := positive k
    Then accepted (singularValues T k) = true, as desired
      := decide_eq_true this
  By Arta.Almanac.FiniteSets.filtered_tuple_all,
      (List.ofFn (singularValues T)).filter accepted = List.ofFn (singularValues T)
    := Arta.Almanac.FiniteSets.filtered_tuple_all this
  We have (singularValues T) lists the positive singular values of T, and call this values using positive
    := ⟨positive, this.symm⟩
  Choose e, f such that e is orthonormal ∧ f is orthonormal ∧
      ∀ v : U, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition using 7.70 and values
    := singular_value_decomposition
      ‹IsFiniteDimensional U› ‹U ≠ {0}›
      ‹IsFiniteDimensional U› ‹U ≠ {0}› values
  By 6.28, IsOrthonormalBasis (F := ℝ) U e using decomposition
    := orthonormal_length_dim ‹IsFiniteDimensional U› decomposition.1 rfl
  By 6.28, IsOrthonormalBasis (F := ℝ) U f using decomposition
    := orthonormal_length_dim ‹IsFiniteDimensional U› decomposition.2.1 rfl
  Thus (∀ k, 0 < singularValues T k) ∧
      ∃ e f : Fin (dim U) → U,
        IsOrthonormalBasis (F := ℝ) U e ∧
        IsOrthonormalBasis (F := ℝ) U f ∧
        ∀ v, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k,
      as desired using positive and decomposition
    := ⟨positive, e, f, ‹IsOrthonormalBasis (F := ℝ) U e›, this, decomposition.2.2⟩

end

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem 7.111 volume_image (volume changes by the product of singular values)
  Let U be an inner product space over ℝ
  Suppose U is finite-dimensional
  Suppose U ≠ {0}
  Let T be a linear map from U to U
  Suppose T is invertible
  Let Ω ⊆ U
  Then volume (T '' Ω) = ENNReal.ofReal (∏ k, singularValues T k) ⋅ volume Ω
Proof
  By volume_singular_bases, (∀ k, 0 < singularValues T k) ∧
      ∃ e f : Fin (dim U) → U,
        IsOrthonormalBasis (F := ℝ) U e ∧
        IsOrthonormalBasis (F := ℝ) U f ∧
        ∀ v, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k
    := volume_singular_bases ‹IsFiniteDimensional U›
      ‹U ≠ {0}› ‹IsInvertible T›
  We have ∀ k, 0 < singularValues T k, and call this positive
    := this.1
  Choose e, f such that IsOrthonormalBasis (F := ℝ) U e ∧
      IsOrthonormalBasis (F := ℝ) U f ∧
      ∀ v, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition
    := ‹(∀ k, 0 < singularValues T k) ∧
      ∃ e f : Fin (dim U) → U,
        IsOrthonormalBasis (F := ℝ) U e ∧
        IsOrthonormalBasis (F := ℝ) U f ∧
        ∀ v, T v = ∑ k, (singularValues T k ⋅ ⟪v, e k⟫) • f k›.2
  Define domain_boxes = fun u : U ↦ fun r : Fin (dim U) → ℝ ↦
    translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • e k))
  Define image_boxes = fun u : U ↦ fun r : Fin (dim U) → ℝ ↦
    translate u (openParallelepiped (F := ℝ) (fun k ↦ r k • f k))
  We claim that ∀ u r, (∀ k, 0 < r k) →
      T '' domain_boxes u r = image_boxes (T u) (fun k ↦ r k ⋅ singularValues T k)
    Let u ∈ U
    Let r ∈ Fin (dim U) → ℝ
    Suppose ∀ k, 0 < r k
    By 7.107, T '' domain_boxes u r = image_boxes (T u) (fun k ↦ r k ⋅ singularValues T k),
        as desired using decomposition
      := (box_image_box ‹IsFiniteDimensional U› ‹U ≠ {0}›
        ‹IsInvertible T› rfl decomposition.1 decomposition.2.1 decomposition.2.2 r ‹∀ k, 0 < r k› u).2
  By 3.63, T is a bijection
    := (invertible_iff T).mp ‹IsInvertible T›
  By Arta.Almanac.Volume.boxInfimum_image, Arta.Almanac.Volume.boxInfimum image_boxes (T '' Ω) =
      ENNReal.ofReal (∏ k, singularValues T k) ⋅ Arta.Almanac.Volume.boxInfimum domain_boxes Ω
      using positive
    := Arta.Almanac.Volume.boxInfimum_image Ω this positive
      ‹∀ u r, (∀ k, 0 < r k) →
        T '' domain_boxes u r = image_boxes (T u) (fun k ↦ r k ⋅ singularValues T k)›
  By volume_basis_infimum, volume Ω = Arta.Almanac.Volume.boxInfimum domain_boxes Ω using decomposition
    := volume_basis_infimum Ω decomposition.1
  By volume_basis_infimum, volume (T '' Ω) = Arta.Almanac.Volume.boxInfimum image_boxes (T '' Ω)
      using decomposition
    := volume_basis_infimum (T '' Ω) decomposition.2.1
  Thus volume (T '' Ω) = ENNReal.ofReal (∏ k, singularValues T k) ⋅ volume Ω, as desired
    := by rw [this, ‹volume Ω = Arta.Almanac.Volume.boxInfimum domain_boxes Ω›];
          exact ‹Arta.Almanac.Volume.boxInfimum image_boxes (T '' Ω) =
            ENNReal.ofReal (∏ k, singularValues T k) ⋅ Arta.Almanac.Volume.boxInfimum domain_boxes Ω›

end

end Corpus.Axler
