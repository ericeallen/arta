import Corpus.Axler.Ch8C
import Corpus.Axler.Ch6B

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open Arta.Almanac.PolynomialFunctions (linear_factors_coefficients)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.

Definition 8.47 matrixTrace (trace of a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Define matrixTrace A = ∑ k, A k k.

Theorem 8.49 matrixTrace_mul_comm (trace of AB equals trace of BA)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and B : Fin n → Fin m → F.
  Then matrixTrace (matrix_product A B) = matrixTrace (matrix_product B A).
Proof
  We claim that ∀ j : Fin m, (matrix_product A B) j j = ∑ k, A j k ⋅ B k j
    Let j ∈ Fin m
    Then (matrix_product A B) j j = ∑ k, A j k ⋅ B k j
      := rfl
  Thus matrixTrace (matrix_product A B) = ∑ j, ∑ k, A j k ⋅ B k j
    := Arta.Almanac.FiniteSums.sum_equal (fun j _ ↦ this j)
  We claim that ∀ k : Fin n, ∀ j : Fin m, A j k ⋅ B k j = B k j ⋅ A j k
    Let k ∈ Fin n
    Let j ∈ Fin m
    Then A j k ⋅ B k j = B k j ⋅ A j k
      := ScalarField.multiplicative_commutativity _ _
  By Arta.Almanac.FiniteSums.sum_interchange, matrixTrace (matrix_product A B) = ∑ k, ∑ j, A j k ⋅ B k j
    := by
      rw [‹matrixTrace (matrix_product A B) = ∑ j, ∑ k, A j k ⋅ B k j›]
      exact Arta.Almanac.FiniteSums.sum_interchange _ _ _
  Then matrixTrace (matrix_product A B) = ∑ k, ∑ j, B k j ⋅ A j k
    := by
      rw [this]
      exact Arta.Almanac.FiniteSums.sum_equal (fun k _ ↦
        Arta.Almanac.FiniteSums.sum_equal (fun j _ ↦
          ‹∀ k : Fin n, ∀ j : Fin m, A j k ⋅ B k j = B k j ⋅ A j k› k j))
  Thus matrixTrace (matrix_product A B) = matrixTrace (matrix_product B A), as desired
    := this

section OperatorTraces

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.50 trace_matrix_basis_independent (trace of matrix of operator does not depend on basis)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and u, v : Fin n → V.
  Suppose u is a basis of V.
  Suppose v is a basis of V.
  Then matrixTrace ℳ(T, u) = matrixTrace ℳ(T, v).
Proof
  Define A = ℳ(T, u)
  Define B = ℳ(T, v)
  Define C = matrixOf I u v
  Define D = matrixOf I v u
  By 3.82, matrixInverse C = D
    := (matrixOf_id_inverse
      ‹IsBasis u Set.univ› ‹IsBasis v Set.univ›).2.2.1
  By 3.84, A = matrix_product (matrix_product D B) C
    := by rw [← this]; exact change_of_basis T ‹IsBasis u Set.univ› ‹IsBasis v Set.univ›
  By 3.81, matrix_product D B = matrixOf T v u
    := (matrixOf_comp_bases T I
      ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis u Set.univ›).symm
  By 3.81, matrix_product C (matrixOf T v u) = B
    := (matrixOf_comp_bases T I
      ‹IsBasis v Set.univ› ‹IsBasis u Set.univ› ‹IsBasis v Set.univ›).symm
  Then matrixTrace A = matrixTrace (matrix_product (matrix_product D B) C)
    := congrArg matrixTrace ‹A = matrix_product (matrix_product D B) C›
  By 8.49, matrixTrace A = matrixTrace (matrix_product C (matrix_product D B))
    := by rw [this]; exact matrixTrace_mul_comm (matrix_product D B) C
  Thus matrixTrace A = matrixTrace B, as desired
    := by rw [‹matrix_product D B = matrixOf T v u›,
      ‹matrix_product C (matrixOf T v u) = B›] at this; exact this

end OperatorTraces

section TraceDefinition

Throughout, let V be a vector space over F.

Theorem matrixTrace_zero_space
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Suppose V = {0}.
  Then matrixTrace ℳ(T, v) = 0.
Proof
  By dim_eq_length, dim V = n
    := dim_eq_length ‹IsBasis v Set.univ›
  By dimension_zero, n = 0
    := by rw [‹V = {0}›, dimension_zero] at this; exact this.symm
  By sum_fin_empty, matrixTrace ℳ(T, v) = 0
    := sum_fin_empty _ this

Definition 8.51 trace (trace of an operator)
  Let T be a linear map from V to V.
  Define trace T to be the unique t ∈ F such that
    ((V is finite-dimensional) → ∀ n : ℕ, ∀ v : Fin n → V,
      (v is a basis of V) → t = matrixTrace ℳ(T, v)) ∧
    (¬ (V is finite-dimensional) → t = 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
      := exists_basis ‹IsFiniteDimensional V›
    Choose v ∈ Fin n → V such that v is a basis of V
      := ‹∃ v : Fin n → V, IsBasis v Set.univ›
    We claim that ∀ m : ℕ, ∀ w : Fin m → V,
        (w is a basis of V) → matrixTrace ℳ(T, v) = matrixTrace ℳ(T, w)
      Let m ∈ ℕ
      Let w ∈ Fin m → V
      Suppose w is a basis of V
      By 2.34, m = n
        := basis_length_eq ‹IsFiniteDimensional V›
          ‹IsBasis w Set.univ› ‹IsBasis v Set.univ›
      Substituting n for m
        := this
      We consider the cases of V = {0}
      Case V = {0}
        By matrixTrace_zero_space, matrixTrace ℳ(T, v) = 0
          := matrixTrace_zero_space T ‹IsBasis v Set.univ› ‹V = {0}›
        By matrixTrace_zero_space, matrixTrace ℳ(T, w) = 0
          := matrixTrace_zero_space T ‹IsBasis w Set.univ› ‹V = {0}›
        Thus matrixTrace ℳ(T, v) = matrixTrace ℳ(T, w), as desired
          := ‹matrixTrace ℳ(T, v) = 0›.trans this.symm
      Case V ≠ {0}
        By 8.50, matrixTrace ℳ(T, v) = matrixTrace ℳ(T, w), as desired
          := trace_matrix_basis_independent ‹IsFiniteDimensional V›
            ‹V ≠ {0}› T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›
    We claim that ¬ (V is finite-dimensional) → matrixTrace ℳ(T, v) = 0
      Suppose ¬ (V is finite-dimensional)
      Then matrixTrace ℳ(T, v) = 0
        := (this ‹IsFiniteDimensional V›).elim
    Take matrixTrace ℳ(T, v)
    Then (((V is finite-dimensional) → ∀ m : ℕ, ∀ w : Fin m → V,
        (w is a basis of V) → matrixTrace ℳ(T, v) = matrixTrace ℳ(T, w)) ∧
        (¬ (V is finite-dimensional) → matrixTrace ℳ(T, v) = 0)), as desired
      := ⟨fun _ ↦ ‹∀ m : ℕ, ∀ w : Fin m → V,
        IsBasis w Set.univ → matrixTrace ℳ(T, v) = matrixTrace ℳ(T, w)›, this⟩
    Let t ∈ F
      Suppose (((V is finite-dimensional) → ∀ m : ℕ, ∀ w : Fin m → V,
          (w is a basis of V) → t = matrixTrace ℳ(T, w)) ∧
          (¬ (V is finite-dimensional) → t = 0))
      Thus t = matrixTrace ℳ(T, v), as desired
        := this.1 ‹IsFiniteDimensional V› n v ‹IsBasis v Set.univ›
  Case ¬ (V is finite-dimensional)
    We claim that (V is finite-dimensional) → ∀ n : ℕ, ∀ v : Fin n → V,
        (v is a basis of V) → 0 = matrixTrace ℳ(T, v)
      Suppose V is finite-dimensional
      Then ∀ n : ℕ, ∀ v : Fin n → V,
          (v is a basis of V) → 0 = matrixTrace ℳ(T, v)
        := (‹¬ IsFiniteDimensional V› this).elim
    Take 0
    Then (((V is finite-dimensional) → ∀ n : ℕ, ∀ v : Fin n → V,
        (v is a basis of V) → 0 = matrixTrace ℳ(T, v)) ∧
        (¬ (V is finite-dimensional) → (0 : F) = 0)), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let t ∈ F
      Suppose (((V is finite-dimensional) → ∀ n : ℕ, ∀ v : Fin n → V,
          (v is a basis of V) → t = matrixTrace ℳ(T, v)) ∧
          (¬ (V is finite-dimensional) → t = 0))
      Thus t = 0, as desired
        := this.2 ‹¬ IsFiniteDimensional V›

Theorem trace_matrix
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then trace T = matrixTrace ℳ(T, v).
Proof
  Then V is finite-dimensional
    := ⟨n, v, ‹IsBasis v Set.univ›.2⟩
  By 8.51, trace T = matrixTrace ℳ(T, v)
    := (trace_spec T).1 this n v ‹IsBasis v Set.univ›

end TraceDefinition

Theorem matrixTrace_diagonal_blocks
  Let n, m ∈ ℕ and A : Fin n → Fin n → F and d : Fin m → ℕ.
  Let B : (k : Fin m) → Fin (d k) → Fin (d k) → F.
  Suppose A has diagonal blocks B of sizes d.
  Then matrixTrace A = ∑ k, ∑ r, B k r r.
Proof
  We claim that ∀ k : Fin m, ∀ r : Fin (d k), ∀ s : Fin (d k),
      (∑ i : Fin n, if i.val = blockOffset d k + r.val ∧
        i.val = blockOffset d k + s.val then B k r s else 0) =
          if s = r then B k r s else 0, and call this diagonal_entries
    Let k ∈ Fin m
    Let r, s ∈ Fin (d k)
    By sum_prefix_bound, blockOffset d k + r.val < ∑ j, d j
      := sum_prefix_bound (r := r.val) r.isLt
    Then blockOffset d k + r.val < n
      := by rw [‹HasDiagonalBlocks A B›.1]; exact this
    By sum_equal_coordinates,
        (∑ i : Fin n, if i.val = blockOffset d k + r.val ∧
          i.val = blockOffset d k + s.val then B k r s else 0) =
            if s = r then B k r s else 0
      := by rw [sum_equal_coordinates (a := blockOffset d k + r.val)
          (b := blockOffset d k + s.val) (B k r s) this]; simp only [Nat.add_left_cancel_iff, Fin.val_inj, eq_comm]
  We claim that ∀ k : Fin m, ∀ r : Fin (d k),
      (∑ i : Fin n, ∑ s : Fin (d k), if i.val = blockOffset d k + r.val ∧
        i.val = blockOffset d k + s.val then B k r s else 0) = B k r r, and call this row_sums
    Let k ∈ Fin m
    Let r ∈ Fin (d k)
    By sum_interchange,
        (∑ i : Fin n, ∑ s : Fin (d k), if i.val = blockOffset d k + r.val ∧
          i.val = blockOffset d k + s.val then B k r s else 0) =
        ∑ s : Fin (d k), ∑ i : Fin n, if i.val = blockOffset d k + r.val ∧
          i.val = blockOffset d k + s.val then B k r s else 0
      := sum_interchange _ _ _
    By diagonal_entries, (∑ i : Fin n, ∑ s : Fin (d k), if i.val = blockOffset d k + r.val ∧
        i.val = blockOffset d k + s.val then B k r s else 0) =
          ∑ s : Fin (d k), if s = r then B k r s else 0
      := by rw [this]; exact sum_equal (fun s _ ↦ diagonal_entries k r s)
    Then (∑ i : Fin n, ∑ s : Fin (d k), if i.val = blockOffset d k + r.val ∧
        i.val = blockOffset d k + s.val then B k r s else 0) = B k r r
      := by rw [this]; exact sum_select r (fun s ↦ B k r s)
  We claim that ∀ k : Fin m,
      (∑ i : Fin n, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
        then B k r s else 0) = ∑ r, B k r r, and call this block_sums
    Let k ∈ Fin m
    By sum_interchange,
        (∑ i : Fin n, ∑ r : Fin (d k), ∑ s : Fin (d k),
          if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
          then B k r s else 0) =
        ∑ r : Fin (d k), ∑ i : Fin n, ∑ s : Fin (d k),
          if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
          then B k r s else 0
      := sum_interchange _ _ _
    By row_sums, (∑ i : Fin n, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
        then B k r s else 0) = ∑ r, B k r r
      := by rw [this]; exact sum_equal (fun r _ ↦ row_sums k r)
  By sum_equal, matrixTrace A =
      ∑ i : Fin n, ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
        then B k r s else 0
    := sum_equal (fun i _ ↦ ‹HasDiagonalBlocks A B›.2.2 i i)
  By sum_interchange, matrixTrace A =
      ∑ k, ∑ i : Fin n, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i.val = blockOffset d k + r.val ∧ i.val = blockOffset d k + s.val
        then B k r s else 0
    := by rw [this]; exact sum_interchange _ _ _
  By block_sums and sum_equal, matrixTrace A = ∑ k, ∑ r, B k r r
    := by rw [this]; exact sum_equal (fun k _ ↦ block_sums k)

section ComplexTraces

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.52 trace_sum_eigenvalues (on complex vector spaces, trace equals sum of eigenvalues)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Then trace T = ∑ k, eigenvalueMultiplicity T (μ k) ⋅ μ k.
Proof
  Define d = fun k : Fin m ↦ eigenvalueMultiplicity T (μ k)
  By 8.37, choose n ∈ ℕ and v : Fin n → W and
      B : (k : Fin m) → Fin (d k) → Fin (d k) → ℂ such that
      v is a basis of W ∧ (ℳ(T, v)) has diagonal blocks B of sizes d ∧
      ∀ k, (B k) is upper triangular ∧ ∀ j, B k j j = μ k
    := upper_triangular_blocks ‹IsFiniteDimensional W›
      ‹W ≠ {0}›
      ‹μ lists the distinct eigenvalues of T› (fun _ ↦ rfl)
  By trace_matrix, trace T = matrixTrace ℳ(T, v)
    := trace_matrix T ‹IsBasis v Set.univ ∧ HasDiagonalBlocks ℳ(T, v) B ∧
      ∀ k, upper_triangular_matrix (B k) ∧ ∀ j, B k j j = μ k›.1
  By matrixTrace_diagonal_blocks, trace T = ∑ k, ∑ r, B k r r
    := by
      rw [this]
      exact matrixTrace_diagonal_blocks (A := ℳ(T, v))
        ‹IsBasis v Set.univ ∧ HasDiagonalBlocks ℳ(T, v) B ∧
          ∀ k, upper_triangular_matrix (B k) ∧ ∀ j, B k j j = μ k›.2.1
  We claim that ∀ k : Fin m, (∑ r, B k r r) = d k ⋅ μ k
    Let k ∈ Fin m
    By sum_equal, (∑ r, B k r r) = ∑ _r : Fin (d k), μ k
      := sum_equal (fun r _ ↦
        (‹IsBasis v Set.univ ∧ HasDiagonalBlocks ℳ(T, v) B ∧
          ∀ k, upper_triangular_matrix (B k) ∧ ∀ j, B k j j = μ k›.2.2 k).2 r)
    By sum_constant, (∑ r, B k r r) = d k ⋅ μ k
      := by rw [this, sum_constant, Arta.Almanac.FiniteSets.card_univ,
        Arta.Almanac.FiniteSets.card_fin]
  By sum_equal, trace T = ∑ k, eigenvalueMultiplicity T (μ k) ⋅ μ k
    := by rw [‹trace T = ∑ k, ∑ r, B k r r›]; exact sum_equal (fun k _ ↦ this k)

end ComplexTraces

Definition polynomialCoefficient (coefficient of a polynomial)
  Let p : F → F and k ∈ ℕ.
  Define polynomialCoefficient p k = Arta.Almanac.PolynomialFunctions.polynomialCoefficient p k.

Theorem polynomialCoefficient_spec
  Let p : F → F and k ∈ ℕ.
  Then ((p is a polynomial) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
      (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
      polynomialCoefficient p k = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) ∧
    (¬ (p is a polynomial) → polynomialCoefficient p k = 0).
Proof
  The desired result follows from Arta.Almanac.PolynomialFunctions.polynomialCoefficient_spec
    := Arta.Almanac.PolynomialFunctions.polynomialCoefficient_spec p k

section ComplexCoefficients

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.54 trace_characteristicPolynomial (trace and characteristic polynomial)
  Let T be a linear map from W to W.
  Then ∀ n : ℕ, dim W = n + 1 →
    trace T = -polynomialCoefficient (characteristicPolynomial T) n.
Proof
  Let n ∈ ℕ
  Suppose dim W = n + 1
  By exists_eigenvalue_list, choose m ∈ ℕ and μ : Fin m → ℂ such that
      μ lists the distinct eigenvalues of T
    := exists_eigenvalue_list ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T
  Define d = fun k : Fin m ↦ eigenvalueMultiplicity T (μ k)
  By 8.25, (∑ k, d k) = dim W
    := sum_multiplicities ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹μ lists the distinct eigenvalues of T›
  Then (∑ k, d k) = n + 1
    := this.trans ‹dim W = n + 1›
  Define e = finCongr this
  Define ν = fun i : Fin (n + 1) ↦ concat (fun k (_j : Fin (d k)) ↦ μ k) (e.symm i)
  By sum_reindex, (∑ i, ν i) = ∑ i, concat (fun k (_j : Fin (d k)) ↦ μ k) i
    := sum_reindex e.symm (concat (fun k (_j : Fin (d k)) ↦ μ k))
  By sum_concat, (∑ i, ν i) = ∑ k, ∑ _j : Fin (d k), μ k
    := by rw [this]; exact sum_concat _
  We claim that ∀ k : Fin m, (∑ _j : Fin (d k), μ k) = d k ⋅ μ k
    Let k ∈ Fin m
    By sum_constant, (∑ _j : Fin (d k), μ k) = d k ⋅ μ k
      := by rw [sum_constant, Arta.Almanac.FiniteSets.card_univ, Arta.Almanac.FiniteSets.card_fin]
  By sum_equal, (∑ i, ν i) = ∑ k, d k ⋅ μ k
    := by rw [‹(∑ i, ν i) = ∑ k, ∑ _j : Fin (d k), μ k›]; exact sum_equal (fun k _ ↦ this k)
  By 8.52, trace T = ∑ i, ν i
    := by
      rw [this]
      exact trace_sum_eigenvalues ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹μ lists the distinct eigenvalues of T›
  We claim that ∀ z : ℂ, characteristicPolynomial T z = ∏ i, (z - ν i)
    Let z ∈ ℂ
    Define f = fun i : Fin (∑ k, d k) ↦ z - concat (fun k (_j : Fin (d k)) ↦ μ k) i
    Define g = fun k (_j : Fin (d k)) ↦ z - μ k
    By product_reindex, (∏ i, (z - ν i)) = ∏ i, f i
      := product_reindex e.symm f
    By product_concat, (∏ i, (z - ν i)) = ∏ k, ∏ _j : Fin (d k), (z - μ k)
      := by rw [this]; exact product_concat g
    We claim that ∀ k : Fin m, (∏ _j : Fin (d k), (z - μ k)) = (z - μ k) ^ d k
      Let k ∈ Fin m
      By product_constant, (∏ _j : Fin (d k), (z - μ k)) = (z - μ k) ^ d k
        := product_constant (d k) (z - μ k)
    By product_equal, (∏ i, (z - ν i)) = ∏ k, (z - μ k) ^ d k
      := by
        rw [‹(∏ i, (z - ν i)) = ∏ k, ∏ _j : Fin (d k), (z - μ k)›]
        exact product_equal (fun k _ ↦ this k)
    By 8.26, characteristicPolynomial T z = ∏ i, (z - ν i)
      := by
        rw [this]
        exact (characteristicPolynomial_spec T).1
          ‹IsFiniteDimensional W› m μ
          ‹μ lists the distinct eigenvalues of T› z
  By linear_factors_coefficients, choose a : Fin (n + 1 + 1) → ℂ such that
      (∀ z : ℂ, (∏ i, (z - ν i)) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1 + 1), j.val + 1 = n + 1 → a j = -(∑ i, ν i)
    := linear_factors_coefficients ν
  We claim that ∀ z : ℂ, characteristicPolynomial T z = ∑ j, a j ⋅ z ^ j.val
    Let z ∈ ℂ
    Then characteristicPolynomial T z = ∑ j, a j ⋅ z ^ j.val
      := by
        rw [‹∀ z : ℂ, characteristicPolynomial T z = ∏ i, (z - ν i)› z]
        exact ‹(∀ z : ℂ, (∏ i, (z - ν i)) = ∑ j, a j ⋅ z ^ j.val) ∧
          a (Fin.last (n + 1)) = 1 ∧
          ∀ j : Fin (n + 1 + 1), j.val + 1 = n + 1 → a j = -(∑ i, ν i)›.1 z
  Then (characteristicPolynomial T) is a polynomial
    := ⟨n + 1, a, this⟩
  By polynomialCoefficient, polynomialCoefficient (characteristicPolynomial T) n =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = n), a j
    := (polynomialCoefficient_spec _ _).1 this (n + 1) a
      ‹∀ z : ℂ, characteristicPolynomial T z = ∑ j, a j ⋅ z ^ j.val›
  Choose j ∈ Fin (n + 1 + 1) such that j.val = n
    := ⟨⟨n, by omega⟩, rfl⟩
  By sum_filter_index, (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = j.val), a i) = a j
    := sum_filter_index a j
  Then (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = n), a i) = a j
    := by rw [‹j.val = n›] at this; exact this
  Then polynomialCoefficient (characteristicPolynomial T) n = a j
    := ‹polynomialCoefficient (characteristicPolynomial T) n =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = n), a j›.trans this
  We have j.val + 1 = n + 1
    := congrArg (fun k : ℕ ↦ k + 1) ‹j.val = n›
  Then a j = -(∑ i, ν i)
    := ‹(∀ z : ℂ, (∏ i, (z - ν i)) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1 + 1), j.val + 1 = n + 1 → a j = -(∑ i, ν i)›.2.2 j this
  Thus trace T = -polynomialCoefficient (characteristicPolynomial T) n
    := by rw [‹trace T = ∑ i, ν i›,
      ‹polynomialCoefficient (characteristicPolynomial T) n = a j›, this]; ring

end ComplexCoefficients

section InnerProductTraces

Throughout, let V be an inner product space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.55 trace_inner (trace on an inner product space)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis V e.
  Then trace T = ∑ k, ⟪T (e k), e k⟫.
Proof
  We have e is a basis of V
    := ‹IsOrthonormalBasis Set.univ e›.2
  Define A = fun j k : Fin n ↦ ⟪T (e k), e j⟫
  We claim that ∀ k : Fin n, T (e k) = ∑ j, ⟪T (e k), e j⟫ • e j
    Let k ∈ Fin n
    By 6.30, T (e k) = ∑ j, ⟪T (e k), e j⟫ • e j
      := (orthonormal_expansion 0 (T (e k))
        ‹IsOrthonormalBasis Set.univ e›).1
  By matrixOf_characterization, A = ℳ(T, e)
    := matrixOf_characterization ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› this
  By trace_matrix, trace T = matrixTrace ℳ(T, e)
    := trace_matrix T ‹IsBasis e Set.univ›
  Thus trace T = ∑ k, ⟪T (e k), e k⟫, as desired
    := by rw [this, ← ‹A = ℳ(T, e)›]; exact rfl

end InnerProductTraces

section TraceAlgebra

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.56 trace_linear (trace is linear)
  the following hold:
    (linearity) (∀ S T : LinearMap V V, trace (S + T) = trace S + trace T) ∧
      ∀ a : F, ∀ T : LinearMap V V, trace (a • T) = a ⋅ trace T;
    (cyclicity) ∀ S T : LinearMap V V,
      trace (S ⋅ T) = trace (T ⋅ S).
Proof of (linearity)
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v Set.univ›
  We claim that ∀ a : F, ∀ T : LinearMap V V, trace (a • T) = a ⋅ trace T
    Let a ∈ F
    Let T ∈ LinearMap V V
    By trace_matrix, trace (a • T) = matrixTrace ℳ(a • T, v)
      := trace_matrix (a • T) ‹IsBasis v Set.univ›
    By 3.38, matrixOf (a • T) v v = a • matrixOf T v v
      := matrixOf_smul a T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›
    Then trace (a • T) = ∑ k, a ⋅ ℳ(T, v) k k
      := by rw [‹trace (a • T) = matrixTrace ℳ(a • T, v)›]; simp only [operator_matrix]; rw [this]; exact rfl
    By Arta.Almanac.FiniteSums.mul_sum, trace (a • T) = a ⋅ matrixTrace ℳ(T, v)
      := by rw [this]; exact (Arta.Almanac.FiniteSums.mul_sum _ _ _).symm
    By trace_matrix, trace (a • T) = a ⋅ trace T
      := by rw [trace_matrix T ‹IsBasis v Set.univ›]; exact this
  We claim that ∀ S T : LinearMap V V, trace (S + T) = trace S + trace T
    Let S, T ∈ LinearMap V V
    By trace_matrix, trace (S + T) = matrixTrace ℳ(S + T, v)
      := trace_matrix (S + T) ‹IsBasis v Set.univ›
    By 3.35, matrixOf (S + T) v v = matrixOf S v v + matrixOf T v v
      := matrixOf_add S T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›
    Then trace (S + T) = ∑ k, (ℳ(S, v) k k + ℳ(T, v) k k)
      := by rw [‹trace (S + T) = matrixTrace ℳ(S + T, v)›]; simp only [operator_matrix]; rw [this]; exact rfl
    By Arta.Almanac.FiniteSums.sum_add_distrib,
        trace (S + T) = matrixTrace ℳ(S, v) + matrixTrace ℳ(T, v)
      := by rw [this]; exact Arta.Almanac.FiniteSums.sum_add_distrib _ _ _
    By trace_matrix, trace (S + T) = trace S + trace T
      := by rw [trace_matrix S ‹IsBasis v Set.univ›, trace_matrix T ‹IsBasis v Set.univ›]; exact this
  Then (∀ S T : LinearMap V V, trace (S + T) = trace S + trace T) ∧
      ∀ a : F, ∀ T : LinearMap V V, trace (a • T) = a ⋅ trace T
    := ⟨‹∀ S T : LinearMap V V, trace (S + T) = trace S + trace T›,
      ‹∀ a : F, ∀ T : LinearMap V V, trace (a • T) = a ⋅ trace T›⟩
Proof of (cyclicity)
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v Set.univ›
  Let S, T ∈ LinearMap V V
  By trace_matrix, trace (S ⋅ T) = matrixTrace ℳ(S ⋅ T, v)
    := trace_matrix (S ⋅ T) ‹IsBasis v Set.univ›
  By 3.43, matrixOf (S ⋅ T) v v = matrix_product (matrixOf S v v) (matrixOf T v v)
    := matrixOf_comp T S ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›
  Then trace (S ⋅ T) = matrixTrace (matrix_product ℳ(S, v) ℳ(T, v))
    := by rw [‹trace (S ⋅ T) = matrixTrace ℳ(S ⋅ T, v)›]; simp only [operator_matrix]; rw [this]
  By 8.49, trace (S ⋅ T) = matrixTrace (matrix_product ℳ(T, v) ℳ(S, v))
    := by rw [this]; exact matrixTrace_mul_comm ℳ(S, v) ℳ(T, v)
  By 3.43, matrixOf (T ⋅ S) v v = matrix_product (matrixOf T v v) (matrixOf S v v)
    := matrixOf_comp S T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›
  Then trace (S ⋅ T) = matrixTrace ℳ(T ⋅ S, v)
    := by rw [operator_matrix, this]; exact ‹trace (S ⋅ T) = matrixTrace (matrix_product ℳ(T, v) ℳ(S, v))›
  By trace_matrix, trace (S ⋅ T) = trace (T ⋅ S)
    := by rw [this]; exact (trace_matrix (T ⋅ S) ‹IsBasis v Set.univ›).symm

Theorem 8.57 no_commutator_eq_one (identity operator is not the difference of ST and TS)
  ¬ ∃ S T : LinearMap V V, S ⋅ T - T ⋅ S = I.
Proof
  Suppose for a contradiction that ∃ S T : LinearMap V V,
    S ⋅ T - T ⋅ S = I
  Choose S ∈ LinearMap V V such that
      ∃ T : LinearMap V V, S ⋅ T - T ⋅ S = I
    := this
  Choose T ∈ LinearMap V V such that S ⋅ T - T ⋅ S = I
    := ‹∃ T : LinearMap V V, S ⋅ T - T ⋅ S = I›
  By 1.32, S ⋅ T - T ⋅ S = S ⋅ T + (-1 : F) • (T ⋅ S)
    := by rw [neg_one_smul]; exact rfl
  By 8.56, trace (S ⋅ T - T ⋅ S) = trace (S ⋅ T) - trace (T ⋅ S)
    := by rw [this,
      (trace_linear ‹IsFiniteDimensional V› ‹V ≠ {0}›).1.1,
      (trace_linear ‹IsFiniteDimensional V› ‹V ≠ {0}›).1.2]; ring
  By 8.56, trace (S ⋅ T) = trace (T ⋅ S)
    := (trace_linear ‹IsFiniteDimensional V› ‹V ≠ {0}›).2 S T
  Hence trace (S ⋅ T - T ⋅ S) = 0
    := by rw [‹trace (S ⋅ T - T ⋅ S) = trace (S ⋅ T) - trace (T ⋅ S)›,
      this]; ring
  Hence trace (I (V := V)) = 0
    := by rw [← ‹S ⋅ T - T ⋅ S = I›]; exact this
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using 2.31
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v Set.univ›
  We claim that ∀ k : Fin n, I (v k) =
      ∑ j, identity_matrix n j k • v j
    Let k ∈ Fin n
    By combination_coordinate, I (v k) =
        ∑ j, identity_matrix n j k • v j
      := by rw [map_id_spec]; exact (combination_coordinate v k).symm
  By matrixOf_characterization, identity_matrix n = ℳ(I, v)
    := matrixOf_characterization (T := I) ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› this
  By trace_matrix, trace (I (V := V)) = matrixTrace (identity_matrix n)
    := by rw [this]; exact trace_matrix I ‹IsBasis v Set.univ›
  We claim that (∀ k : Fin n, identity_matrix (F := F) n k k = 1)
    Let k ∈ Fin n
    Then identity_matrix (F := F) n k k = 1
      := ite_eq_left rfl
  Then matrixTrace (identity_matrix (F := F) n) = ∑ k : Fin n, 1
    := Arta.Almanac.FiniteSums.sum_equal (fun k _ ↦ this k)
  Then (∑ k : Fin n, 1) = (n : F) using Arta.Almanac.FiniteSums.sum_constant,
      Arta.Almanac.FiniteSets.card_univ and Arta.Almanac.FiniteSets.card_fin
    := by rw [Arta.Almanac.FiniteSums.sum_constant, Arta.Almanac.FiniteSets.card_univ,
      Arta.Almanac.FiniteSets.card_fin]; ring
  Hence trace (I (V := V)) = n
    := by
      rw [‹trace I = matrixTrace (identity_matrix n)›,
        ‹matrixTrace (identity_matrix n) = ∑ k : Fin n, 1›]
      exact this
  By dim_eq_length, dim V = n
    := dim_eq_length ‹IsBasis v Set.univ›
  We claim that n ≠ 0
    Suppose n = 0
    Then dim V = 0
      := by rw [‹dim V = n›]; exact this
    By finite_dimension_zero, V = {0}
      := finite_dimension_zero ‹IsFiniteDimensional V› this
    This is a contradiction
  Then (n : F) ≠ 0 using natural_cast_ne_zero
    := natural_cast_ne_zero this
  Thus (n : F) = 0, a contradiction
    := ‹trace I = n›.symm.trans
      ‹trace I = 0›

end TraceAlgebra

end Corpus.Axler
