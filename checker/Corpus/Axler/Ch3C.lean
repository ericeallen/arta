import Corpus.Axler.Ch3B


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets
open Arta.Almanac.Order
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.

Definition 3.29 Matrix (matrix)
  Let m, n ∈ ℕ.
  Define Matrix m n = Fin m → Fin n → F.

Definition 3.31 matrixOf (matrix of a linear map)
  Let V be a vector space over F.
  Let W be a vector space over F.
  Let m, n ∈ ℕ.
  Let T be a linear map from V to W.
  Let v : Fin n → V and w : Fin m → W.
  Define matrixOf T v w to be the unique A ∈ (Fin m → Fin n → F) such that
    (((v is a basis of V) ∧ (w is a basis of W)) →
      ∀ k, T (v k) = ∑ j, A j k • w j) ∧
    (¬ ((v is a basis of V) ∧ (w is a basis of W)) → A = 0).
Proof of existence and uniqueness
  We consider the cases of (v is a basis of V) ∧ (w is a basis of W)
  Case (v is a basis of V) ∧ (w is a basis of W)
    We claim that (∀ k : Fin n, ∃ a : Fin m → F, T (v k) = ∑ j, a j • w j)
      Let k ∈ Fin n
      By 2.28, ∃! a : Fin m → F, T (v k) = ∑ j, a j • w j
        := (isBasis_iff_unique w).mp ‹IsBasis v Set.univ ∧ IsBasis w Set.univ›.2 (T (v k))
      Then ∃ a : Fin m → F, T (v k) = ∑ j, a j • w j
        := Arta.Almanac.Logic.unique_exists this
    Choose b ∈ Fin n → Fin m → F such that ∀ k, T (v k) = ∑ j, b k j • w j
      := Classical.axiomOfChoice this
    Define A = fun j : Fin m ↦ fun k : Fin n ↦ b k j
    We claim that (¬ ((v is a basis of V) ∧
        (w is a basis of W)) → A = 0)
      Suppose ¬ ((v is a basis of V) ∧ (w is a basis of W))
      Then A = 0
        := (this ‹IsBasis v Set.univ ∧ IsBasis w Set.univ›).elim
    Take A
    Then (((v is a basis of V) ∧ (w is a basis of W)) →
        ∀ k, T (v k) = ∑ j, A j k • w j) ∧
        (¬ ((v is a basis of V) ∧ (w is a basis of W)) → A = 0), as desired
      := ⟨fun _ ↦ ‹∀ k, T (v k) = ∑ j, b k j • w j›, this⟩
    Let B ∈ Fin m → Fin n → F
      Suppose (((v is a basis of V) ∧ (w is a basis of W)) →
          ∀ k, T (v k) = ∑ j, B j k • w j) ∧
          (¬ ((v is a basis of V) ∧ (w is a basis of W)) → B = 0), and call this hB
      We claim that (∀ k, (fun j ↦ B j k) = b k)
        Let k ∈ Fin n
        By hB, T (v k) = ∑ j, B j k • w j
          := hB.1 ‹IsBasis v Set.univ ∧ IsBasis w Set.univ› k
        By 2.28, ∃! a : Fin m → F, T (v k) = ∑ j, a j • w j
          := (isBasis_iff_unique w).mp ‹IsBasis v Set.univ ∧ IsBasis w Set.univ›.2 (T (v k))
        We have T (v k) = ∑ j, b k j • w j
          := ‹∀ k, T (v k) = ∑ j, b k j • w j› k
        Hence (fun j ↦ B j k) = b k using Arta.Almanac.Logic.unique_equal
          := Arta.Almanac.Logic.unique_equal ‹∃! a : Fin m → F, T (v k) = ∑ j, a j • w j›
            ‹T (v k) = ∑ j, B j k • w j› this
      We claim that (∀ j k, B j k = A j k)
        Let j ∈ Fin m
        Let k ∈ Fin n
        We have (fun j ↦ B j k) = b k
          := ‹∀ k, (fun j ↦ B j k) = b k› k
        Then B j k = A j k
          := congrFun this j
      Thus B = A, as desired
        := Arta.Almanac.Functions.equal_two_variables this
  Case ¬ ((v is a basis of V) ∧ (w is a basis of W))
    We claim that (((v is a basis of V) ∧ (w is a basis of W)) →
        ∀ k, T (v k) = ∑ j, (0 : Fin m → Fin n → F) j k • w j)
      Suppose (v is a basis of V) ∧ (w is a basis of W)
      Then ∀ k, T (v k) = ∑ j, (0 : Fin m → Fin n → F) j k • w j
        := (‹¬ (IsBasis v Set.univ ∧ IsBasis w Set.univ)› this).elim
    Take 0
    Then (((v is a basis of V) ∧ (w is a basis of W)) →
        ∀ k, T (v k) = ∑ j, (0 : Fin m → Fin n → F) j k • w j) ∧
        (¬ ((v is a basis of V) ∧ (w is a basis of W)) → (0 : Fin m → Fin n → F) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let B ∈ Fin m → Fin n → F
      Suppose (((v is a basis of V) ∧ (w is a basis of W)) →
          ∀ k, T (v k) = ∑ j, B j k • w j) ∧
          (¬ ((v is a basis of V) ∧ (w is a basis of W)) → B = 0)
      Thus B = 0, as desired
        := this.2 ‹¬ (IsBasis v Set.univ ∧ IsBasis w Set.univ)›

Theorem matrixOf_equation
  Let V and W be vector spaces over F.
  Let m, n ∈ ℕ and T : LinearMap V W and v : Fin n → V and w : Fin m → W.
  Suppose v is a basis of V and w is a basis of W.
  Then ∀ k, T (v k) = ∑ j, matrixOf T v w j k • w j.
Proof
  Then ∀ k, T (v k) = ∑ j, matrixOf T v w j k • w j
    := (matrixOf_spec T v w).1 ⟨‹IsBasis v Set.univ›, ‹IsBasis w Set.univ›⟩

Theorem matrixOf_characterization
  Let V and W be vector spaces over F.
  Let m, n ∈ ℕ and T : LinearMap V W and v : Fin n → V and w : Fin m → W.
  Suppose v is a basis of V and w is a basis of W.
  Let A ∈ Fin m → Fin n → F.
  Suppose ∀ k, T (v k) = ∑ j, A j k • w j.
  Then A = matrixOf T v w.
Proof
  We claim that (¬ ((v is a basis of V) ∧
      (w is a basis of W)) → A = 0)
    Suppose ¬ ((v is a basis of V) ∧ (w is a basis of W))
    Then A = 0
      := (this ⟨‹IsBasis v Set.univ›, ‹IsBasis w Set.univ›⟩).elim
  By 3.31, A = matrixOf T v w
    := matrixOf_unique T v w A ⟨fun _ ↦ ‹∀ k, T (v k) = ∑ j, A j k • w j›, this⟩

Theorem 3.34 matrix_add_apply (matrix addition)
  Let m, n ∈ ℕ and A, C : Fin m → Fin n → F.
  Then ∀ j k, (A + C) j k = A j k + C j k.
Proof
  Then ∀ j k, (A + C) j k = A j k + C j k, as desired
    := fun _ _ ↦ rfl

Theorem 3.35 matrixOf_add (matrix of the sum of linear maps)
  Let V be a vector space over F.
  Let W be a vector space over F.
  Let m, n ∈ ℕ.
  Let S and T be linear maps from V to W.
  Let v : Fin n → V and w : Fin m → W.
  Suppose v is a basis of V and w is a basis of W.
  Then matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w.
Proof
  We claim that (∀ k, (S + T) (v k) = ∑ j, (matrixOf S v w + matrixOf T v w) j k • w j)
    Let k ∈ Fin n
    We have S (v k) = ∑ j, matrixOf S v w j k • w j using matrixOf_equation
      := matrixOf_equation S ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k
    We have T (v k) = ∑ j, matrixOf T v w j k • w j using matrixOf_equation
      := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k
    We have (S + T) (v k) = (∑ j, matrixOf S v w j k • w j) + ∑ j, matrixOf T v w j k • w j
      := by rw [map_add_apply, ‹S (v k) = ∑ j, matrixOf S v w j k • w j›, this]
    Then (S + T) (v k) = ∑ j, (matrixOf S v w + matrixOf T v w) j k • w j using combination_add
      := by rw [this]; exact (combination_add w (fun j ↦ matrixOf S v w j k) (fun j ↦ matrixOf T v w j k)).symm
  By matrixOf_characterization, matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w, as desired
    := (matrixOf_characterization (T := S + T) ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› this).symm

Theorem 3.36 matrix_smul_apply (scalar multiplication of a matrix)
  Let m, n ∈ ℕ and a ∈ F and A : Fin m → Fin n → F.
  Then ∀ j k, (a • A) j k = a ⋅ A j k.
Proof
  Then ∀ j k, (a • A) j k = a ⋅ A j k, as desired
    := fun _ _ ↦ rfl

Theorem 3.38 matrixOf_smul (the matrix of a scalar times a linear map)
  Let V be a vector space over F.
  Let W be a vector space over F.
  Let m, n ∈ ℕ and a ∈ F.
  Let T be a linear map from V to W.
  Let v : Fin n → V and w : Fin m → W.
  Suppose v is a basis of V and w is a basis of W.
  Then matrixOf (a • T) v w = a • matrixOf T v w.
Proof
  We claim that (∀ k, (a • T) (v k) = ∑ j, (a • matrixOf T v w) j k • w j)
    Let k ∈ Fin n
    We have T (v k) = ∑ j, matrixOf T v w j k • w j using matrixOf_equation
      := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k
    We have (a • T) (v k) = a • ∑ j, matrixOf T v w j k • w j
      := by rw [map_smul_apply, this]
    Then (a • T) (v k) = ∑ j, (a • matrixOf T v w) j k • w j using combination_smul
      := by rw [this]; exact (combination_smul w (fun j ↦ matrixOf T v w j k) a).symm
  By matrixOf_characterization, matrixOf (a • T) v w = a • matrixOf T v w, as desired
    := (matrixOf_characterization (T := a • T) ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› this).symm

Definition 3.39 matrices (𝐅ᵐ˒ⁿ)
  Let m, n ∈ ℕ.
  Define matrices m n = (Set.univ : Set (Fin m → Fin n → F)).

Theorem 3.40 dim_matrix (dim 𝐅ᵐ˒ⁿ = mn)
  Let m, n ∈ ℕ.
  Suppose 0 < m and 0 < n.
  Then the following hold:
    (vector space) (Fin m → Fin n → F), with the additive identity, addition and scalar multiplication,
      is a vector space over F;
    (finite-dimensional) (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional;
    (dim) dim (Set.univ : Set (Fin m → Fin n → F)) = m ⋅ n.
Proof
  Define e = (finProdFinEquiv : Fin m × Fin n ≃ Fin (m ⋅ n))
  Define E = fun i : Fin (m ⋅ n) ↦ fun j : Fin m ↦ fun k : Fin n ↦ if e (j, k) = i then (1 : F) else 0
  We claim that (∀ a : Fin (m ⋅ n) → F, ∀ j k, (∑ i, a i • E i) j k = a (e (j, k)))
    Let a ∈ Fin (m ⋅ n) → F
    Let j ∈ Fin m
    Let k ∈ Fin n
    Define rowTerms = fun i : Fin (m ⋅ n) ↦ (a i • E i) j
    We have (∑ i, a i • E i) j k = ∑ i, a i ⋅ (if e (j, k) = i then 1 else 0)
        using sum_function_apply
      := by rw [sum_function_apply Finset.univ (fun i ↦ a i • E i) j]; exact sum_function_apply Finset.univ rowTerms k
    Then (∑ i, a i • E i) j k = a (e (j, k)) using sum_coordinate_entry
      := by rw [this]; exact sum_coordinate_entry a (e (j, k))
  We claim that (E is a basis of (Set.univ : Set (Fin m → Fin n → F)))
    By 2.28, it suffices to show that ∀ A : Fin m → Fin n → F,
        ∃! a : Fin (m ⋅ n) → F, A = ∑ i, a i • E i
      := (isBasis_iff_unique E).mpr
    Let A ∈ Fin m → Fin n → F
    Define a = fun i : Fin (m ⋅ n) ↦ A (e.symm i).1 (e.symm i).2
    Take a
    We claim that (∀ j k, A j k = (∑ i, a i • E i) j k)
      Let j ∈ Fin m
      Let k ∈ Fin n
      We have (∑ i, a i • E i) j k = a (e (j, k))
        := ‹∀ a : Fin (m ⋅ n) → F, ∀ j k, (∑ i, a i • E i) j k = a (e (j, k))› a j k
      Then A j k = (∑ i, a i • E i) j k using inverse_apply
        := by rw [this]; simp only [a, inverse_apply]
    Then A = ∑ i, a i • E i, as desired
      := Arta.Almanac.Functions.equal_two_variables this
    Let b ∈ Fin (m ⋅ n) → F
      Suppose A = ∑ i, b i • E i
      We claim that (∀ i, b i = a i)
        Let i ∈ Fin (m ⋅ n)
        We have A (e.symm i).1 (e.symm i).2 = (∑ q, b q • E q) (e.symm i).1 (e.symm i).2
          := by rw [‹A = ∑ i, b i • E i›]
        We have A (e.symm i).1 (e.symm i).2 = b (e ((e.symm i).1, (e.symm i).2))
          := by rw [this, ‹∀ a : Fin (m ⋅ n) → F, ∀ j k, (∑ i, a i • E i) j k = a (e (j, k))› b _ _]
        Then b i = a i using apply_inverse
          := by rw [apply_inverse] at this; exact this.symm
      Then b = a, as desired
        := funext this
  We have (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional
    := ⟨m ⋅ n, E, this.2⟩
  We have dim (Set.univ : Set (Fin m → Fin n → F)) = m ⋅ n using dim_eq_length
    := dim_eq_length ‹IsBasis E Set.univ›
  We have ∀ M N : Fin m → Fin n → F, M + N = N + M
    := VectorSpace.commutativity (F := F) (V := Fin m → Fin n → F)
  We have ∀ L M N : Fin m → Fin n → F, (L + M) + N = L + (M + N)
    := VectorSpace.associativity (F := F) (V := Fin m → Fin n → F)
  We have ∀ a b : F, ∀ M : Fin m → Fin n → F, (a ⋅ b) • M = a • (b • M)
    := VectorSpace.scalar_associativity (V := Fin m → Fin n → F)
  We have ∀ M : Fin m → Fin n → F, M + 0 = M
    := VectorSpace.additive_identity (F := F) (V := Fin m → Fin n → F)
  We have ∀ M : Fin m → Fin n → F, ∃ N : Fin m → Fin n → F, M + N = 0
    := VectorSpace.additive_inverse (F := F) (V := Fin m → Fin n → F)
  We have ∀ M : Fin m → Fin n → F, 1 • M = M
    := VectorSpace.multiplicative_identity (V := Fin m → Fin n → F)
  We have ∀ a : F, ∀ M N : Fin m → Fin n → F, a • (M + N) = a • M + a • N
    := VectorSpace.distributivity_over_vectors (V := Fin m → Fin n → F)
  We have ∀ a b : F, ∀ M : Fin m → Fin n → F, (a + b) • M = a • M + b • M
    := VectorSpace.distributivity_over_scalars (V := Fin m → Fin n → F)
  Hence (Fin m → Fin n → F), with the additive identity, addition and scalar multiplication,
      is a vector space over F, as desired
    := ⟨‹∀ M N : Fin m → Fin n → F, M + N = N + M›,
      ‹∀ L M N : Fin m → Fin n → F, (L + M) + N = L + (M + N)›,
      ‹∀ a b : F, ∀ M : Fin m → Fin n → F, (a ⋅ b) • M = a • (b • M)›,
      ‹∀ M : Fin m → Fin n → F, M + 0 = M›,
      ‹∀ M : Fin m → Fin n → F, ∃ N : Fin m → Fin n → F, M + N = 0›,
      ‹∀ M : Fin m → Fin n → F, 1 • M = M›,
      ‹∀ a : F, ∀ M N : Fin m → Fin n → F, a • (M + N) = a • M + a • N›,
      ‹∀ a b : F, ∀ M : Fin m → Fin n → F, (a + b) • M = a • M + b • M›⟩

Definition 3.41 matrix_product (matrix multiplication)
  Let m, n, p ∈ ℕ and A : Fin m → Fin n → F and B : Fin n → Fin p → F.
  Define matrix_product A B = fun j k ↦ ∑ r, A j r ⋅ B r k.

Theorem scalar_sum_smul
  Let V be a vector space over F.
  Let n ∈ ℕ and a : Fin n → F and w ∈ V.
  Then (∑ r, a r) • w = ∑ r, a r • w.
Proof
  By 1.30, 0 • w = 0
    := zero_smul w
  Then (∑ r, a r) • w = ∑ r, a r • w
    := sum_map Finset.univ (f := fun b : F ↦ b • w) a this
      (fun b c ↦ VectorSpace.distributivity_over_scalars b c w)

Theorem combination_of_combinations
  Let W be a vector space over F.
  Let m, n ∈ ℕ and w : Fin m → W and a : Fin m → Fin n → F and b : Fin n → F.
  Then (∑ r, b r • ∑ j, a j r • w j) = ∑ j, (∑ r, a j r ⋅ b r) • w j.
Proof
  We claim that (∀ r, b r • ∑ j, a j r • w j = ∑ j, (a j r ⋅ b r) • w j)
    Let r ∈ Fin n
    We have b r • ∑ j, a j r • w j = ∑ j, (b r ⋅ a j r) • w j using combination_smul
      := (combination_smul w (fun j ↦ a j r) (b r)).symm
    We claim that (∀ j, (b r ⋅ a j r) • w j = (a j r ⋅ b r) • w j)
      Let j ∈ Fin m
      Then (b r ⋅ a j r) • w j = (a j r ⋅ b r) • w j
        := by rw [ScalarField.multiplicative_commutativity]
    Then b r • ∑ j, a j r • w j = ∑ j, (a j r ⋅ b r) • w j using sum_equal
      := by rw [‹b r • ∑ j, a j r • w j = ∑ j, (b r ⋅ a j r) • w j›,
        sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
  We have (∑ r, b r • ∑ j, a j r • w j) = ∑ r, ∑ j, (a j r ⋅ b r) • w j using sum_equal
    := sum_equal (S := Finset.univ) (fun r _ ↦ this r)
  We have (∑ r, b r • ∑ j, a j r • w j) = ∑ j, ∑ r, (a j r ⋅ b r) • w j using sum_interchange
    := by rw [this]; exact sum_interchange Finset.univ Finset.univ _
  We claim that (∀ j, (∑ r, (a j r ⋅ b r) • w j) = (∑ r, a j r ⋅ b r) • w j)
    Let j ∈ Fin m
    Then (∑ r, (a j r ⋅ b r) • w j) = (∑ r, a j r ⋅ b r) • w j using scalar_sum_smul
      := (scalar_sum_smul (fun r ↦ a j r ⋅ b r) (w j)).symm
  Then (∑ r, b r • ∑ j, a j r • w j) = ∑ j, (∑ r, a j r ⋅ b r) • w j using sum_equal
    := by rw [‹(∑ r, b r • ∑ j, a j r • w j) = ∑ j, ∑ r, (a j r ⋅ b r) • w j›,
      sum_equal (S := Finset.univ) (fun j _ ↦ this j)]

Theorem 3.43 matrixOf_comp (matrix of product of linear maps)
  Let U be a vector space over F.
  Let V be a vector space over F.
  Let W be a vector space over F.
  Let m, n, p ∈ ℕ.
  Let T be a linear map from U to V.
  Let S be a linear map from V to W.
  Let u : Fin p → U and v : Fin n → V and w : Fin m → W.
  Suppose u is a basis of U, v is a basis of V,
    and w is a basis of W.
  Then matrixOf (S ⋅ T) u w = matrix_product (matrixOf S v w) (matrixOf T u v).
Proof
  We claim that (∀ k, (S ⋅ T) (u k) =
      ∑ j, matrix_product (matrixOf S v w) (matrixOf T u v) j k • w j)
    Let k ∈ Fin p
    We have T (u k) = ∑ r, matrixOf T u v r k • v r using matrixOf_equation
      := matrixOf_equation T ‹IsBasis u Set.univ› ‹IsBasis v Set.univ› k
    We have (S ⋅ T) (u k) = ∑ r, matrixOf T u v r k • S (v r) using linear_map_combination
      := by rw [map_comp_spec S T (u k), this,
        linear_map_combination S v (fun r ↦ matrixOf T u v r k)]
    We claim that (∀ r, matrixOf T u v r k • S (v r) =
        matrixOf T u v r k • ∑ j, matrixOf S v w j r • w j)
      Let r ∈ Fin n
      By matrixOf_equation, matrixOf T u v r k • S (v r) =
          matrixOf T u v r k • ∑ j, matrixOf S v w j r • w j
        := by rw [matrixOf_equation S ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› r]
    We have (S ⋅ T) (u k) = ∑ r, matrixOf T u v r k • ∑ j, matrixOf S v w j r • w j
        using sum_equal
      := by rw [‹(S ⋅ T) (u k) = ∑ r, matrixOf T u v r k • S (v r)›,
        sum_equal (S := Finset.univ) (fun r _ ↦ this r)]
    Then (S ⋅ T) (u k) = ∑ j, matrix_product (matrixOf S v w) (matrixOf T u v) j k • w j
        using combination_of_combinations
      := by rw [this]; exact combination_of_combinations w (matrixOf S v w) (fun r ↦ matrixOf T u v r k)
  By matrixOf_characterization, matrixOf (S ⋅ T) u w =
      matrix_product (matrixOf S v w) (matrixOf T u v), as desired
    := (matrixOf_characterization (T := S ⋅ T) ‹IsBasis u Set.univ› ‹IsBasis w Set.univ› this).symm

Definition 3.44 row (row of a matrix)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and j ∈ Fin m.
  Define row A j = fun k ↦ A j k.

Definition 3.44(b) col (column of a matrix)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and k ∈ Fin n.
  Define col A k = fun j ↦ A j k.

Definition row_column (3.41 product of a row and a column)
  Let n ∈ ℕ and a, b : Fin n → F.
  Define row_column a b = ∑ r, a r ⋅ b r.

Definition matrix_vec (3.41 product of a matrix and a column)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and b : Fin n → F.
  Define matrix_vec A b = fun j ↦ ∑ k, A j k ⋅ b k.

Theorem 3.46 mul_apply_eq_row_col (entry of matrix product equals row times column)
  Let m, n, p ∈ ℕ and A : Fin m → Fin n → F and B : Fin n → Fin p → F.
  Let j ∈ Fin m and k ∈ Fin p.
  Then matrix_product A B j k = row_column (row A j) (col B k).
Proof
  Then matrix_product A B j k = row_column (row A j) (col B k), as desired
    := rfl

Theorem 3.48 col_mul (column of matrix product equals matrix times column)
  Let m, n, p ∈ ℕ and A : Fin m → Fin n → F and B : Fin n → Fin p → F.
  Let k ∈ Fin p.
  Then col (matrix_product A B) k = matrix_vec A (col B k).
Proof
  Then col (matrix_product A B) k = matrix_vec A (col B k), as desired
    := rfl

Theorem 3.50 mulVec_eq_sum_col (linear combination of columns)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F and b : Fin n → F.
  Then matrix_vec A b = ∑ k, b k • col A k.
Proof
  We claim that (∀ j : Fin m, matrix_vec A b j = (∑ k, b k • col A k) j)
    Let j ∈ Fin m
    We claim that (∀ k : Fin n, A j k ⋅ b k = b k ⋅ A j k)
      Let k ∈ Fin n
      Then A j k ⋅ b k = b k ⋅ A j k
        := ScalarField.multiplicative_commutativity (A j k) (b k)
    Then matrix_vec A b j = (∑ k, b k • col A k) j using sum_equal and sum_function_apply
      := by rw [sum_function_apply Finset.univ (fun k ↦ b k • col A k) j]; exact sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  Then matrix_vec A b = ∑ k, b k • col A k, as desired
    := funext this

Theorem 3.51 mul_eq_combinations (matrix multiplication as linear combinations of columns or rows)
  Let m, c, n ∈ ℕ and C : Fin m → Fin c → F and R : Fin c → Fin n → F.
  Then the following hold:
    (a) ∀ k, col (matrix_product C R) k = ∑ r, R r k • col C r;
    (b) ∀ j, row (matrix_product C R) j = ∑ r, C j r • row R r.
Proof
  We claim that (∀ k, col (matrix_product C R) k = ∑ r, R r k • col C r)
    Let k ∈ Fin n
    By 3.48, col (matrix_product C R) k = matrix_vec C (col R k)
      := col_mul C R k
    By 3.50, col (matrix_product C R) k = ∑ r, R r k • col C r
      := by rw [this]; exact mulVec_eq_sum_col C (col R k)
  It suffices to show ∀ j, row (matrix_product C R) j = ∑ r, C j r • row R r
    := fun h ↦ ⟨‹∀ k, col (matrix_product C R) k = ∑ r, R r k • col C r›, h⟩
  Let j ∈ Fin m
  We claim that (∀ k : Fin n, row (matrix_product C R) j k = (∑ r, C j r • row R r) k)
    Let k ∈ Fin n
    Then row (matrix_product C R) j k = (∑ r, C j r • row R r) k using sum_function_apply
      := (sum_function_apply Finset.univ (fun r ↦ C j r • row R r) k).symm
  Then row (matrix_product C R) j = ∑ r, C j r • row R r, as desired
    := funext this

Definition 3.52 colRank (column rank)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Define colRank A = dim (span (col A)).

Definition 3.52(b) rowRank (row rank)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Define rowRank A = dim (span (row A)).

Definition 3.54 transpose (transpose)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Define transpose A = fun k j ↦ A j k.

Theorem basis_at_dimension
  Let V be a vector space over F.
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Then ∃ v : Fin (dim U) → V, v is a basis of U.
Proof
  We have ((U is finite-dimensional) ∧ ∃ v : Fin (dim U) → V, v is a basis of U) ∨
      (¬ (U is finite-dimensional) ∧ dim U = 0) using 2.35
    := dim_spec U
  Thus ∃ v : Fin (dim U) → V, v is a basis of U
    := by inspection

Theorem finite_dimension_zero
  Let V be a vector space over F.
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Suppose dim U = 0.
  Then U = {0}.
Proof
  By basis_at_dimension, ∃ v : Fin (dim U) → V, v is a basis of U
    := basis_at_dimension ‹IsFiniteDimensional U›
  We have ∃ v : Fin 0 → V, v is a basis of U
    := by rw [‹dim U = 0›] at this; exact this
  Choose v ∈ Fin 0 → V such that v is a basis of U
    := this
  We claim that (∀ x ∈ U, x = 0)
    Let x ∈ U
    We have x ∈ span v
      := by rw [‹IsBasis v U›.2]; exact ‹x ∈ U›
    Choose a ∈ Fin 0 → F such that x = ∑ k, a k • v k
      := this
    Then x = 0 using sum_fin_zero
      := by rw [‹x = ∑ k, a k • v k›]; exact sum_fin_zero _
  We have 0 ∈ span v using 2.6
    := (span_smallest v).1.2.2.1
  We have 0 ∈ U
    := by rw [← ‹IsBasis v U›.2]; exact this
  By Arta.Almanac.Sets.equal_singleton, U = {0}
    := (Arta.Almanac.Sets.equal_singleton U 0).mpr ⟨this, ‹∀ x ∈ U, x = 0›⟩

Theorem 3.56 column_row_factorization (column–row factorization)
  Let m, n, c ∈ ℕ and A : Fin m → Fin n → F.
  Suppose colRank A = c and 1 ≤ c.
  Then ∃ C : Fin m → Fin c → F, ∃ R : Fin c → Fin n → F, A = matrix_product C R.
Proof
  Choose r ∈ ℕ such that ∃ e : Fin r → Fin n, e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧
      (col A ∘ e) is a basis of (span (col A)) using reduce_to_basis_in
    := reduce_to_basis_in (U := span (col A)) (v := col A) rfl
  Choose e ∈ Fin r → Fin n such that e is strictly increasing ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧
      (col A ∘ e) is a basis of (span (col A))
    := ‹∃ e : Fin r → Fin n, StrictMono e ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧ IsBasis (col A ∘ e) (span (col A))›
  We have dim (span (col A)) = r using dim_eq_length
    := dim_eq_length ‹StrictMono e ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧ IsBasis (col A ∘ e) (span (col A))›.2.2
  We have r = c
    := this.symm.trans ‹colRank A = c›
  We have ∃ q : Fin r → Fin n, q is strictly increasing ∧ (col A ∘ q) is a basis of (span (col A))
    := ⟨e, ‹StrictMono e ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧ IsBasis (col A ∘ e) (span (col A))›.1,
      ‹StrictMono e ∧
      (∀ j, j ∈ Set.range e ↔ col A j ∉ span (before (col A) j)) ∧ IsBasis (col A ∘ e) (span (col A))›.2.2⟩
  We have ∃ q : Fin c → Fin n, q is strictly increasing ∧ (col A ∘ q) is a basis of (span (col A))
    := by rw [‹r = c›] at this; exact this
  Choose q ∈ Fin c → Fin n such that q is strictly increasing ∧ (col A ∘ q) is a basis of (span (col A))
    := this
  Define v = col A ∘ q
  We have v is a basis of (span (col A))
    := ‹StrictMono q ∧ IsBasis (col A ∘ q) (span (col A))›.2
  Define C = fun j : Fin m ↦ fun r : Fin c ↦ v r j
  We claim that (∀ k, col A k ∈ span v)
    Let k ∈ Fin n
    By 2.6, col A k ∈ span (col A)
      := (span_smallest (col A)).2.1 k
    Hence col A k ∈ span v
      := by rw [‹IsBasis v (span (col A))›.2]; exact this
  We claim that (∀ k, ∃ b : Fin c → F, col A k = ∑ r, b r • v r)
    Let k ∈ Fin n
    Then ∃ b : Fin c → F, col A k = ∑ r, b r • v r
      := ‹∀ k, col A k ∈ span v› k
  Choose b ∈ Fin n → Fin c → F such that ∀ k, col A k = ∑ r, b k r • v r
    := Classical.axiomOfChoice this
  Define R = fun r : Fin c ↦ fun k : Fin n ↦ b k r
  Take C, R
  We claim that (∀ k, col A k = col (matrix_product C R) k)
    Let k ∈ Fin n
    By 3.51, col (matrix_product C R) k = ∑ r, R r k • col C r
      := (mul_eq_combinations C R).1 k
    Then col A k = col (matrix_product C R) k
      := by rw [‹∀ k, col A k = ∑ r, b k r • v r› k]; exact this.symm
  We claim that (∀ j k, A j k = matrix_product C R j k)
    Let j ∈ Fin m
    Let k ∈ Fin n
    We have col A k = col (matrix_product C R) k
      := ‹∀ k, col A k = col (matrix_product C R) k› k
    Then A j k = matrix_product C R j k
      := congrFun this j
  Then A = matrix_product C R, as desired
    := Arta.Almanac.Functions.equal_two_variables this

Theorem rowRank_le_colRank
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Then rowRank A ≤ colRank A.
Proof
  We consider the cases of colRank A = 0
  Case colRank A = 0
    We have (span (col A)) is finite-dimensional
      := ⟨n, col A, rfl⟩
    By finite_dimension_zero, span (col A) = {0}
      := finite_dimension_zero this ‹colRank A = 0›
    We claim that (∀ k, col A k = 0)
      Let k ∈ Fin n
      By 2.6, col A k ∈ span (col A)
        := (span_smallest (col A)).2.1 k
      Then col A k = 0
        := by rw [‹span (col A) = {0}›] at this; exact this
    We claim that (∀ j, row A j = 0)
      Let j ∈ Fin m
      We claim that (∀ k : Fin n, row A j k = 0)
        Let k ∈ Fin n
        We have col A k = 0
          := ‹∀ k, col A k = 0› k
        Then row A j k = 0
          := congrFun this j
      Then row A j = 0
        := funext this
    We claim that (∀ x ∈ span (row A), x = 0)
      Let x ∈ span (row A)
      Choose a ∈ Fin m → F such that x = ∑ j, a j • row A j
        := ‹x ∈ span (row A)›
      We claim that (∀ j : Fin m, a j • row A j = 0)
        Let j ∈ Fin m
        Then a j • row A j = 0
          := by rw [‹∀ j, row A j = 0› j, smul_zero]
      Then x = 0 using sum_equal and sum_zero
        := by rw [‹x = ∑ j, a j • row A j›, sum_equal (S := Finset.univ) (fun j _ ↦ this j),
          sum_zero Finset.univ]
    We have 0 ∈ span (row A) using 2.6
      := (span_smallest (row A)).1.2.2.1
    We have span (row A) = {0} using Arta.Almanac.Sets.equal_singleton
      := (Arta.Almanac.Sets.equal_singleton (span (row A)) 0).mpr ⟨this, ‹∀ x ∈ span (row A), x = 0›⟩
    We have rowRank A = 0 using dimension_zero
      := by rw [rowRank, this]; exact dimension_zero
    Thus rowRank A ≤ colRank A
      := by omega
  Case colRank A ≠ 0
    We have 1 ≤ colRank A
      := by omega
    Choose C ∈ Fin m → Fin (colRank A) → F such that
        ∃ R : Fin (colRank A) → Fin n → F, A = matrix_product C R using 3.56
      := column_row_factorization rfl this
    Choose R ∈ Fin (colRank A) → Fin n → F such that A = matrix_product C R
      := ‹∃ R : Fin (colRank A) → Fin n → F, A = matrix_product C R›
    We claim that (∀ j, row A j ∈ span (row R))
      Let j ∈ Fin m
      By 3.51, row A j = ∑ r, C j r • row R r
        := by rw [← (mul_eq_combinations C R).2 j]; exact congrArg (fun B : Fin m → Fin n → F ↦ row B j) ‹A = matrix_product C R›
      Then row A j ∈ span (row R)
        := ⟨C j, this⟩
    By 2.6, (span (row R)) is a subspace of (Fin n → F)
      := (span_smallest (row R)).1
    By 2.6, span (row A) ⊆ span (row R)
      := (span_smallest (row A)).2.2 (span (row R)) this
        ‹∀ j, row A j ∈ span (row R)›
    We have (span (row A)) is finite-dimensional
      := ⟨m, row A, rfl⟩
    Choose u ∈ Fin (rowRank A) → (Fin n → F) such that u is a basis of (span (row A))
        using basis_at_dimension
      := basis_at_dimension this
    We claim that (∀ i, u i ∈ span (row R))
      Let i ∈ Fin (rowRank A)
      By basis_vectors_mem, u i ∈ span (row A)
        := basis_vectors_mem ‹IsBasis u (span (row A))› i
      Then u i ∈ span (row R)
        := ‹span (row A) ⊆ span (row R)› this
    By independent_length_le_span, rowRank A ≤ colRank A
      := independent_length_le_span ‹IsBasis u (span (row A))›.1 this

Theorem 3.57 colRank_eq_rowRank (column rank equals row rank)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Suppose 0 < m and 0 < n.
  Then colRank A = rowRank A.
Proof
  We have rowRank A ≤ colRank A using rowRank_le_colRank
    := rowRank_le_colRank A
  We have rowRank (transpose A) ≤ colRank (transpose A) using rowRank_le_colRank
    := rowRank_le_colRank (transpose A)
  We have colRank A ≤ rowRank A
    := this
  Thus colRank A = rowRank A, as desired
    := by omega

Definition 3.58 rank (rank)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Define rank A = colRank A.

end Corpus.Axler
