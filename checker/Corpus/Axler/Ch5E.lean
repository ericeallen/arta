import Corpus.Axler.Ch5D

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.

section CommutingOperators

Throughout, let V be a vector space over F.

Definition 5.71 Commutes (commuting operators)
  Let S and T be linear maps from V to V.
  S commutes with T iff S ⋅ T = T ⋅ S.

end CommutingOperators

Definition 5.71(b) MatricesCommute (commuting matrices)
  Let n ∈ ℕ and A, B : Fin n → Fin n → F.
  Define MatricesCommute A B = matrix_product A B = matrix_product B A.

section MatrixCriteria

Throughout, let V be a vector space over F.

Theorem 5.74 commutes_iff_matrices (commuting operators correspond to commuting matrices)
  Let S and T be linear maps from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then S commutes with T ↔ MatricesCommute ℳ(S, v) ℳ(T, v).
Proof
  First suppose S commutes with T
    By 3.43, matrixOf (S ⋅ T) v v = matrix_product ℳ(S, v) ℳ(T, v)
      := matrixOf_comp (S := S) (T := T) ‹IsBasis v V›
        ‹IsBasis v V› ‹IsBasis v V›
    By 3.43, matrixOf (T ⋅ S) v v = matrix_product ℳ(T, v) ℳ(S, v)
      := matrixOf_comp (S := T) (T := S) ‹IsBasis v V›
        ‹IsBasis v V› ‹IsBasis v V›
    Then matrix_product ℳ(S, v) ℳ(T, v) = matrixOf (S ⋅ T) v v
                                            := ‹matrixOf (S ⋅ T) v v = matrix_product ℳ(S, v) ℳ(T, v)›.symm
                                        = matrixOf (T ⋅ S) v v
                                          := congrArg (fun R ↦ matrixOf R v v) ‹Commutes S T›
                                        = matrix_product ℳ(T, v) ℳ(S, v), as desired
                                          := this
  Conversely, suppose MatricesCommute ℳ(S, v) ℳ(T, v)
    By 3.43, matrixOf (S ⋅ T) v v = matrix_product ℳ(S, v) ℳ(T, v)
                                    := matrixOf_comp (S := S) (T := T) ‹IsBasis v V›
                                      ‹IsBasis v V› ‹IsBasis v V›
                                  = matrix_product ℳ(T, v) ℳ(S, v)
                                    := ‹MatricesCommute ℳ(S, v) ℳ(T, v)›
                                  = matrixOf (T ⋅ S) v v
                                    := (matrixOf_comp (S := T) (T := S) ‹IsBasis v V›
                                      ‹IsBasis v V› ‹IsBasis v V›).symm
    By matrix_map, matrix_map v v (S ⋅ T) = matrix_map v v (T ⋅ S)
      := by rw [matrix_map_spec v v (S ⋅ T), matrix_map_spec v v (T ⋅ S)]; exact this
    By 3.71, (matrix_map v v) is an isomorphism
      := matrix_isomorphism ‹IsBasis v V› ‹IsBasis v V›
    By this and 3.63,
        (matrix_map v v : LinearMap V V → (Fin n → Fin n → F)) is injective
      := ((invertible_iff (matrix_map v v)).mp this).1
    Hence S commutes with T, as desired
      := this _ _ ‹matrix_map v v (S ⋅ T) = matrix_map v v (T ⋅ S)›

Theorem 5.75 eigenspace_invariant (eigenspace is invariant under commuting operator)
  Let S and T be linear maps from V to V.
  Let μ ∈ F.
  Suppose S commutes with T.
  Then E(μ, S) is invariant under T.
Proof
  We claim that ∀ v ∈ E(μ, S), T v ∈ E(μ, S)
    Let v ∈ E(μ, S)
    We have S (T v) = (S ⋅ T) v
                         := (operator_composition_apply S T v).symm
                    = (T ⋅ S) v
                         := congrArg (fun R : LinearMap V V ↦ R v) ‹Commutes S T›
                    = T (S v)
                         := operator_composition_apply T S v
                    = T (μ • v)
                         := congrArg T ‹v ∈ E(μ, S)›
                    = μ • T v
                         := T.homogeneity μ v
    Hence T v ∈ E(μ, S), as desired
      := this
  By eigenspace_subspace, E(μ, S) is invariant under T, as desired
    := ⟨eigenspace_subspace μ S, this⟩


Theorem commuting_eigenspace_basis
  Let S and T be linear maps from V to V.
  Let μ ∈ F.
  Suppose T is diagonalizable.
  Suppose S commutes with T.
  Then ∃ r : ℕ, ∃ b : Fin r → V,
    b is a basis of E(μ, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j.
Proof
  We have E(μ, S) is a subspace of V
    := eigenspace_subspace μ S
  By 5.75, (E(μ, S)) is invariant under T
    := eigenspace_invariant μ ‹Commutes S T›
  By 5.65, (T|_E(μ, S)) is diagonalizable
    := diagonalizable_restrict ‹Diagonalizable T› ‹Subspace E(μ, S)› this
  Choose r ∈ ℕ such that ∃ c : Fin r → (E(μ, S)),
      c is a basis of E(μ, S) ∧ (ℳ((T|_E(μ, S)), c)) is diagonal
    := this
  Choose c : Fin r → (E(μ, S)) such that
      c is a basis of E(μ, S) ∧ (ℳ((T|_E(μ, S)), c)) is diagonal
    := ‹∃ c : Fin r → (E(μ, S)),
      IsBasis c E(μ, S) ∧ diagonal_matrix ℳ((T|_E(μ, S)), c)›
  We have c is a basis of E(μ, S) ∧ (ℳ((T|_E(μ, S)), c)) is diagonal,
      and call this hc
    := ‹IsBasis c E(μ, S) ∧ diagonal_matrix ℳ((T|_E(μ, S)), c)›
  Define b = fun j ↦ (c j : V)
  By carrier_basis_in_subspace and hc, b is a basis of E(μ, S)
    := carrier_basis_in_subspace E(μ, S) ‹Subspace E(μ, S)› hc.1
  We have b is a basis of E(μ, S), and call this hb
    := this
  Define a = fun j ↦ ℳ((T|_E(μ, S)), c) j j
  By diagonal_matrix_criterion and hc, ∀ j, (T|_E(μ, S)) (c j) = a j • c j
    := (diagonal_matrix_criterion (T|_E(μ, S)) a hc.1).mp ⟨hc.2, fun _ ↦ rfl⟩
  We claim that ∀ j, ∃ a : F, T (b j) = a • b j
    Let j ∈ Fin r
    We have (T|_E(μ, S)) (c j) = a j • c j
      := ‹∀ j, (T|_E(μ, S)) (c j) = a j • c j› j
    We have T (b j) = (T|_E(μ, S)) (c j)
                      := (restrictOp_spec T E(μ, S) ‹Subspace E(μ, S)›
                        ‹invariant_subspace E(μ, S) T› (c j)).symm
                    = a j • b j
                      := congrArg (fun x : (E(μ, S)) ↦ (x : V)) this
    Then ∃ a : F, T (b j) = a • b j, as desired
      := ⟨a j, this⟩
  By hb, ∃ r : ℕ, ∃ b : Fin r → V,
      b is a basis of E(μ, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j, as desired
    := ⟨r, b, hb, this⟩

section
open Arta.Almanac.Functions
open Corpus.Axler hiding Injective
Theorem 5.76 simultaneously_diagonalizable_iff (simultaneous diagonalizability iff commutativity)
  Let S and T be linear maps from V to V.
  Suppose S is diagonalizable.
  Suppose T is diagonalizable.
  Then (∃ n : ℕ, ∃ v : Fin n → V,
    v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal) ↔
      S commutes with T.
Proof
  First suppose ∃ n : ℕ, ∃ v : Fin n → V,
      v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal
    Choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal
      := this
    Choose v : Fin n → V such that
        v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal
      := ‹∃ v : Fin n → V, IsBasis v Set.univ ∧ diagonal_matrix ℳ(S, v) ∧ diagonal_matrix ℳ(T, v)›
    We have v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal,
        and call this hv
      := ‹IsBasis v Set.univ ∧ diagonal_matrix ℳ(S, v) ∧ diagonal_matrix ℳ(T, v)›
    Define A = ℳ(S, v)
    Define B = ℳ(T, v)
    By hv, A is diagonal ∧ B is diagonal, and call this hdiag
      := hv.2
    We claim that ∀ j k r, A j r ⋅ B r k = B j r ⋅ A r k
      Let j, k, r ∈ Fin n
      We consider the cases of j = r
      Case j = r
        We consider the cases of r = k
        Case r = k
          Then A j r ⋅ B r k = B j r ⋅ A r k, as desired
            := by rw [‹j = r›, ‹r = k›]; ring
        Case r ≠ k
          By hdiag, A j r ⋅ B r k = B j r ⋅ A r k, as desired
            := by rw [hdiag.2 r k this, hdiag.1 r k this]; ring
      Case j ≠ r
        By hdiag, A j r ⋅ B r k = B j r ⋅ A r k, as desired
          := by rw [hdiag.1 j r this, hdiag.2 j r this]; ring
    We claim that ∀ j k, matrix_product A B j k = matrix_product B A j k
      Let j, k ∈ Fin n
      Then matrix_product A B j k = matrix_product B A j k, as desired
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ ‹∀ j k r, A j r ⋅ B r k = B j r ⋅ A r k› j k r)
    We claim that ∀ j, matrix_product A B j = matrix_product B A j
      Let j ∈ Fin n
      Then matrix_product A B j = matrix_product B A j, as desired
        := funext (fun k ↦ ‹∀ j k, matrix_product A B j k = matrix_product B A j k› j k)
    Then MatricesCommute ℳ(S, v) ℳ(T, v)
      := funext this
    By 5.74 and hv, S commutes with T, as desired
      := (commutes_iff_matrices S T hv.1).mpr this
  Conversely, suppose S commutes with T
    By 5.50, choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(S, v)) is diagonal
      := by rw [Diagonalizable] at ‹Diagonalizable S›; exact ‹Diagonalizable S›
    Choose v : Fin n → V such that v is a basis of V ∧ (ℳ(S, v)) is diagonal
      := ‹∃ v : Fin n → V, IsBasis v Set.univ ∧ diagonal_matrix ℳ(S, v)›
    We have v is a basis of V ∧ (ℳ(S, v)) is diagonal, and call this hv
      := ‹IsBasis v Set.univ ∧ diagonal_matrix ℳ(S, v)›
    We have V is finite-dimensional, and call this hfinite
      := ⟨n, v, hv.1.2⟩
    We claim that (ℳ(S, v)) is upper triangular
      Let j, k ∈ Fin n
      Suppose k < j
      Then j ≠ k
        := by omega
      By hv, ℳ(S, v) j k = 0, as desired
        := hv.2 j k this
    By 5.41 and hv, ∀ a : F, a is an eigenvalue of S ↔ ∃ k, ℳ(S, v) k k = a
      := eigenvalues_upper_triangular hv.1 this
    Define d = fun k ↦ ℳ(S, v) k k
    Choose m ∈ ℕ such that ∃ μ : Fin m → F,
        μ is injective ∧ ∀ a, (∃ i, d i = a) ↔ ∃ k, μ k = a
      := Arta.Almanac.FiniteSets.enumerate_values d
    Choose μ : Fin m → F such that
        μ is injective ∧ ∀ a, (∃ i, d i = a) ↔ ∃ k, μ k = a
      := ‹∃ μ : Fin m → F, Function.Injective μ ∧ ∀ a, (∃ i, d i = a) ↔ ∃ k, μ k = a›
    We have μ is injective ∧ ∀ a, (∃ i, d i = a) ↔ ∃ k, μ k = a, and call this hvalues
      := ‹Function.Injective μ ∧ ∀ a, (∃ i, d i = a) ↔ ∃ k, μ k = a›
    We claim that ∀ a : F, a is an eigenvalue of S ↔ ∃ k, μ k = a
      Let a ∈ F
      Then a is an eigenvalue of S ↔ ∃ k, μ k = a, as desired
        := by rw [‹∀ a : F, eigenvalue a S ↔ ∃ k, ℳ(S, v) k k = a› a]; exact hvalues.2 a
    By hvalues, μ lists the distinct eigenvalues of S
      := ⟨hvalues.1, this⟩
    We have μ lists the distinct eigenvalues of S, and call this hμ
      := this
    We claim that ∀ k, E(μ k, S) is a subspace of V
      Let k ∈ Fin m
      Then E(μ k, S) is a subspace of V, as desired
        := eigenspace_subspace (μ k) S
    We have ∀ k, E(μ k, S) is a subspace of V, and call this hspaces
      := this
    By 5.55, hfinite and hμ, ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧
        ∀ i, (v i) is an eigenvector of S
      := (diagonalizable_conditions hfinite hμ).1.mp ‹Diagonalizable S›
    (5.77) By this, 5.55, hfinite and hμ,
        sum_space (fun k ↦ E(μ k, S)) = Set.univ ∧ (fun k ↦ E(μ k, S)) is a direct sum
      := (diagonalizable_conditions hfinite hμ).2.1.mp this
    We claim that ∀ k, ∃ r : ℕ, ∃ b : Fin r → V,
        b is a basis of E(μ k, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j
      Let k ∈ Fin m
      Then ∃ r : ℕ, ∃ b : Fin r → V,
          b is a basis of E(μ k, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j, as desired
        := commuting_eigenspace_basis (μ k) ‹Diagonalizable T› ‹Commutes S T›
    Choose r : Fin m → ℕ such that ∀ k, ∃ b : Fin (r k) → V,
        b is a basis of E(μ k, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j
      := Classical.axiomOfChoice this
    Choose b : (k : Fin m) → Fin (r k) → V such that ∀ k,
        (b k) is a basis of E(μ k, S) ∧ ∀ j, ∃ a : F, T (b k j) = a • b k j
      := Classical.axiomOfChoice ‹∀ k, ∃ b : Fin (r k) → V,
        IsBasis b E(μ k, S) ∧ ∀ j, ∃ a : F, T (b j) = a • b j›
    We have ∀ k, (b k) is a basis of E(μ k, S) ∧ ∀ j, ∃ a : F, T (b k j) = a • b k j,
        and call this hb
      := ‹∀ k, IsBasis (b k) E(μ k, S) ∧ ∀ j, ∃ a : F, T (b k j) = a • b k j›
    Define N = ∑ k, r k
    Define w = Arta.Almanac.FiniteSums.concat b
    We claim that w is linearly independent
      Let a : Fin (∑ k, r k) → F
      Suppose (∑ i, a i • w i) = 0
      Define u = fun k : Fin m ↦ ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j
      By Arta.Almanac.FiniteSums.sum_concat_smul, (∑ k, u k) = 0
        := by rw [← this]; exact (Arta.Almanac.FiniteSums.sum_concat_smul b a).symm
      We claim that ∀ k, u k ∈ E(μ k, S)
        Let k ∈ Fin m
        We claim that ∀ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ E(μ k, S)
          Let j ∈ Fin (r k)
          By hb, (b k) is a basis of E(μ k, S)
            := (hb k).1
          Then b k j ∈ E(μ k, S)
            := basis_vectors_mem this j
          Then a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ E(μ k, S), as desired
            := eigenspace_scalar (μ := μ k) (a := a (finSigmaFinEquiv ⟨k, j⟩)) (T := S) this
        Then u k ∈ E(μ k, S), as desired
          := eigenspace_sum (μ := μ k) (T := S) (fun j _ ↦ this j)
      By 1.45, 5.77 and hspaces, ∀ k, u k = 0
        := (direct_sum_iff hspaces).mp «5.77».2 u this ‹(∑ k, u k) = 0›
      Let i ∈ Fin (∑ k, r k)
      We have u (finSigmaFinEquiv.symm i).1 = 0
        := ‹∀ k, u k = 0› (finSigmaFinEquiv.symm i).1
      By hb, (b (finSigmaFinEquiv.symm i).1) is a basis of E(μ (finSigmaFinEquiv.symm i).1, S)
        := (hb (finSigmaFinEquiv.symm i).1).1
      Then a (finSigmaFinEquiv (finSigmaFinEquiv.symm i)) = 0
        := this.1 _ ‹u (finSigmaFinEquiv.symm i).1 = 0› (finSigmaFinEquiv.symm i).2
      Then a i = 0, as desired
        := by rw [← Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv i]; exact this
    We have w is linearly independent, and call this hind
      := this
    By 3.94 and 5.77, dim (sum_space (fun k ↦ E(μ k, S))) = ∑ k, dim E(μ k, S)
      := (direct_sum_iff_dim hfinite hspaces).mp «5.77».2
    By 5.77, dim V = ∑ k, dim E(μ k, S)
      := by rw [«5.77».1] at this; exact this
    We claim that ∀ k, dim E(μ k, S) = r k
      Let k ∈ Fin m
      By hb, (b k) is a basis of E(μ k, S)
        := (hb k).1
      Then dim E(μ k, S) = r k, as desired
        := dim_eq_length this
    We have (∑ k, dim E(μ k, S)) = ∑ k, r k
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    Then (∑ k, r k) = dim V
      := (‹dim V = ∑ k, dim E(μ k, S)›.trans this).symm
    By 2.38, hfinite and hind, w is a basis of V
      := isBasis_of_linIndep hfinite this hind
    We have w is a basis of V, and call this hw
      := this
    Define a = fun i : Fin (∑ k, r k) ↦ μ (finSigmaFinEquiv.symm i).1
    We claim that ∀ i, S (w i) = a i • w i
      Let i ∈ Fin (∑ k, r k)
      By hb, (b (finSigmaFinEquiv.symm i).1) is a basis of E(μ (finSigmaFinEquiv.symm i).1, S)
        := (hb (finSigmaFinEquiv.symm i).1).1
      Then w i ∈ E(a i, S)
        := basis_vectors_mem this (finSigmaFinEquiv.symm i).2
      Then S (w i) = a i • w i, as desired
        := (eigenspace_membership (a i) S (w i)).mp this
    By diagonal_matrix_criterion and hw, (ℳ(S, w)) is diagonal
      := ((diagonal_matrix_criterion S a hw).mpr this).1
    We claim that ∀ i, ∃ c : F, T (w i) = c • w i
      Let i ∈ Fin (∑ k, r k)
      By hb, ∃ c : F, T (w i) = c • w i, as desired
        := (hb (finSigmaFinEquiv.symm i).1).2 (finSigmaFinEquiv.symm i).2
    Choose c : Fin (∑ k, r k) → F such that ∀ i, T (w i) = c i • w i
      := Classical.axiomOfChoice this
    By diagonal_matrix_criterion and hw, (ℳ(T, w)) is diagonal
      := ((diagonal_matrix_criterion T c hw).mpr ‹∀ i, T (w i) = c i • w i›).1
    By hw, ∃ n : ℕ, ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(S, v)) is diagonal ∧ (ℳ(T, v)) is diagonal, as desired
      := ⟨N, w, hw, ‹diagonal_matrix ℳ(S, w)›, this⟩

end

end MatrixCriteria

Theorem 5.78 common_eigenvector (common eigenvector for commuting operators)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let S and T be linear maps from W to W.
  Suppose S commutes with T.
  Then ∃ v : W, (∃ a : ℂ, v is an eigenvector of S with eigenvalue a) ∧
    ∃ b : ℂ, v is an eigenvector of T with eigenvalue b.
Proof
  By 5.19, choose a ∈ ℂ such that a is an eigenvalue of S
    := exists_eigenvalue ‹IsFiniteDimensional W› ‹W ≠ {0}› S
  Choose w ∈ W such that w ≠ 0 ∧ S w = a • w
    := ‹eigenvalue a S›
  By eigenspace_subspace, (E(a, S)) is a subspace of W
    := eigenspace_subspace a S
  By 5.75, (E(a, S)) is invariant under T
    := eigenspace_invariant a ‹Commutes S T›
  By 2.25, (E(a, S)) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional W› ‹Subspace E(a, S)›
  By finite_subspace_carrier, (Set.univ : Set (E(a, S))) is finite-dimensional
    := finite_subspace_carrier ‹Subspace E(a, S)› this
  Choose u : (E(a, S)) such that u = w
    := ⟨⟨w, ‹w ≠ 0 ∧ S w = a • w›.2⟩, rfl⟩
  We claim that (Set.univ : Set (E(a, S))) ≠ {0}
    Suppose (Set.univ : Set (E(a, S))) = {0}
    Then u ∈ ({0} : Set (E(a, S)))
      := by rw [← this]; exact True.intro
    Then u = 0
      := this
    Then (u : W) = 0
      := congrArg (fun y : (E(a, S)) ↦ (y : W)) (show u = 0 from this)
    Then w = 0
      := ‹u = w›.symm.trans this
    This is a contradiction
  By 5.19, choose b ∈ ℂ such that eigenvalue (F := ℂ) b (T|_E(a, S))
    := exists_eigenvalue ‹IsFiniteDimensional (Set.univ : Set (E(a, S)))› this
      (T|_E(a, S))
  Choose v : (E(a, S)) such that v ≠ 0 ∧ (T|_E(a, S)) v = b • v
    := ‹eigenvalue (F := ℂ) b (T|_E(a, S))›
  We claim that (v : W) ≠ 0
    Suppose (v : W) = 0
    Then v = 0
      := Subtype.ext this
    This is a contradiction
  We have S v = a • v
    := v.property
  We have T v = (T|_E(a, S)) v
                := (restrictOp_spec T E(a, S) ‹Subspace E(a, S)› ‹invariant_subspace E(a, S) T› v).symm
              = b • v
                := congrArg (fun y : (E(a, S)) ↦ (y : W))
                  ‹v ≠ 0 ∧ (T|_E(a, S)) v = b • v›.2
  Then ∃ v : W, (∃ a : ℂ, v is an eigenvector of S with eigenvalue a) ∧
      ∃ b : ℂ, v is an eigenvector of T with eigenvalue b, as desired
    := ⟨(v : W), ⟨a, ‹(v : W) ≠ 0›, ‹S v = a • (v : W)›⟩,
      ⟨b, ‹(v : W) ≠ 0›, this⟩⟩

section SimultaneousTriangularSupport

Throughout, let V be a vector space over F.

Theorem direct_sum_projection (projection onto a direct complement)
  Let U, W ⊆ V.
  Suppose U is a subspace of V.
  Suppose W is a subspace of V.
  Suppose sum_space ![U, W] = Set.univ.
  Suppose (![U, W]) is a direct sum.
  Then ∃ P : LinearMap V W,
    ∀ u ∈ U, ∀ w ∈ W, P (u + w) = w.
Proof
  Define spaces = (![U, W] : Fin 2 → Set V)
  By Arta.Almanac.FiniteSets.forall_two, ∀ k, (spaces k) is a subspace of V, and call this hspaces
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹U is a subspace of V›, ‹W is a subspace of V›⟩
  We claim that ∀ x : V, x ∈ sum_space spaces
    Let x ∈ V
    Because sum_space ![U, W] = Set.univ, x ∈ sum_space ![U, W], as desired
      := by rw [‹sum_space ![U, W] = Set.univ›]; exact True.intro
  We claim that ∀ x : V, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k
    Let x ∈ V
    We have x ∈ sum_space spaces
      := ‹∀ x : V, x ∈ sum_space spaces› x
    Because (![U, W]) is a direct sum, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k, as desired
      := ‹(![U, W]) is a direct sum› x this
  We have ∀ x : V, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k, and call this hunique
    := this
  We claim that ∀ x : V, ∃ w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k
    Let x ∈ V
    By hunique, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k
      := hunique x
    Then ∃ w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x = ∑ k, w k, as desired
      := Arta.Almanac.Logic.unique_exists this
  Choose components : V → Fin 2 → V such that ∀ x,
      (∀ k, components x k ∈ spaces k) ∧ x = ∑ k, components x k
    := Classical.axiomOfChoice this
  We have ∀ x, (∀ k, components x k ∈ spaces k) ∧ x = ∑ k, components x k, and call this hcomponents
    := ‹∀ x, (∀ k, components x k ∈ spaces k) ∧ x = ∑ k, components x k›
  We claim that ∀ x y : V, components (x + y) = fun k ↦ components x k + components y k
    Let x, y ∈ V
    We claim that ∀ k, components x k + components y k ∈ spaces k
      Let k ∈ Fin 2
      By hcomponents, components x k ∈ spaces k
        := (hcomponents x).1 k
      By hcomponents, components y k ∈ spaces k
        := (hcomponents y).1 k
      By hspaces, (spaces k) is a subspace of V
        := hspaces k
      Then components x k + components y k ∈ spaces k, as desired
        := this.1 _ ‹components x k ∈ spaces k› _ ‹components y k ∈ spaces k›
    By Arta.Almanac.FiniteSums.sum_add_distrib and hcomponents,
        x + y = ∑ k, (components x k + components y k)
      := by rw [Arta.Almanac.FiniteSums.sum_add_distrib, ← (hcomponents x).2, ← (hcomponents y).2]
    By hunique, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x + y = ∑ k, w k
      := hunique (x + y)
    By hcomponents, (∀ k, components (x + y) k ∈ spaces k) ∧ x + y = ∑ k, components (x + y) k
      := hcomponents (x + y)
    Then components (x + y) = fun k ↦ components x k + components y k, as desired
      := Arta.Almanac.Logic.unique_equal
        ‹∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ x + y = ∑ k, w k› this
        ⟨‹∀ k, components x k + components y k ∈ spaces k›,
          ‹x + y = ∑ k, (components x k + components y k)›⟩
  We have ∀ x y : V, components (x + y) = fun k ↦ components x k + components y k, and call this hadd
    := this
  We claim that ∀ a : F, ∀ x : V, components (a • x) = fun k ↦ a • components x k
    Let a ∈ F
    Let x ∈ V
    We claim that ∀ k, a • components x k ∈ spaces k
      Let k ∈ Fin 2
      By hcomponents, components x k ∈ spaces k
        := (hcomponents x).1 k
      By hspaces, (spaces k) is a subspace of V
        := hspaces k
      Then a • components x k ∈ spaces k, as desired
        := this.2.1 a _ ‹components x k ∈ spaces k›
    By 1.31, a • (0 : V) = 0
      := smul_zero a
    By Arta.Almanac.FiniteSums.sum_map and this,
        a • (∑ k, components x k) = ∑ k, a • components x k
      := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun z : V ↦ a • z) _
          this (fun y z ↦ VectorSpace.distributivity_over_vectors a y z)
    By hcomponents, x = ∑ k, components x k
      := (hcomponents x).2
    Then a • x = ∑ k, a • components x k
      := by
        rw [← ‹a • (∑ k, components x k) = ∑ k, a • components x k›]
        exact congrArg (fun z : V ↦ a • z) this
    By hunique, ∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ a • x = ∑ k, w k
      := hunique (a • x)
    By hcomponents, (∀ k, components (a • x) k ∈ spaces k) ∧ a • x = ∑ k, components (a • x) k
      := hcomponents (a • x)
    Then components (a • x) = fun k ↦ a • components x k, as desired
      := Arta.Almanac.Logic.unique_equal
        ‹∃! w : Fin 2 → V, (∀ k, w k ∈ spaces k) ∧ a • x = ∑ k, w k› this
        ⟨‹∀ k, a • components x k ∈ spaces k›, ‹a • x = ∑ k, a • components x k›⟩
  Define Q = fun x : V ↦ (⟨components x 1, (hcomponents x).1 1⟩ : W)
  We claim that ∀ x y : V, Q (x + y) = Q x + Q y
    Let x, y ∈ V
    By hadd, components (x + y) 1 = components x 1 + components y 1
      := by rw [hadd x y]
    Then Q (x + y) = Q x + Q y, as desired
      := Subtype.ext this
  We claim that ∀ a : F, ∀ x : V, Q (a • x) = a • Q x
    Let a ∈ F
    Let x ∈ V
    We have components (a • x) 1 = a • components x 1
      := by rw [‹∀ a : F, ∀ x : V, components (a • x) = fun k ↦ a • components x k› a x]
    Then Q (a • x) = a • Q x, as desired
      := Subtype.ext this
  Choose P : LinearMap V W such that
      ∀ x : V, P x = components x 1
    := ⟨⟨Q, ‹∀ x y : V, Q (x + y) = Q x + Q y›, this⟩, fun _ ↦ rfl⟩
  Take P
  Let u ∈ U
  Let w ∈ W
  By Arta.Almanac.FiniteSets.forall_two, ∀ k, (![u, w] : Fin 2 → V) k ∈ spaces k
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹u ∈ U›, ‹w ∈ W›⟩
  By Arta.Almanac.FiniteSums.sum_two, u + w = ∑ k, (![u, w] : Fin 2 → V) k
    := (Arta.Almanac.FiniteSums.sum_two (![u, w])).symm
  By hunique, ∃! z : Fin 2 → V, (∀ k, z k ∈ spaces k) ∧ u + w = ∑ k, z k
    := hunique (u + w)
  By hcomponents, (∀ k, components (u + w) k ∈ spaces k) ∧ u + w = ∑ k, components (u + w) k
    := hcomponents (u + w)
  Then components (u + w) = ![u, w]
    := Arta.Almanac.Logic.unique_equal
      ‹∃! z : Fin 2 → V, (∀ k, z k ∈ spaces k) ∧ u + w = ∑ k, z k› this
      ⟨‹∀ k, (![u, w]) k ∈ spaces k›, ‹u + w = ∑ k, (![u, w] : Fin 2 → V) k›⟩
  Then P (u + w) = components (u + w) 1
                  := ‹∀ x : V, P x = components x 1› (u + w)
                 = w, as desired
                   := congrFun this 1

Theorem projected_decomposition (decomposition into a vector and its projection)
  Let U, W ⊆ V.
  Suppose W is a subspace of V.
  Suppose sum_space ![U, W] = Set.univ.
  Let P be a linear map from V to W.
  Suppose ∀ u ∈ U, ∀ w ∈ W, P (u + w) = w.
  Then ∀ x : V, ∃ u ∈ U, x = u + P x.
Proof
  Let x ∈ V
  By direct_sum_decomposition, choose u ∈ U such that ∃ w ∈ W, x = u + w
    := direct_sum_decomposition ‹sum_space ![U, W] = Set.univ› x
  Choose w ∈ W such that x = u + w
    := ‹u ∈ U ∧ ∃ w ∈ W, x = u + w›.2
  Because (∀ r ∈ U, ∀ s ∈ W, P (r + s) = s), P (u + w) = w
    := ‹∀ u ∈ U, ∀ w ∈ W, P (u + w) = w› u ‹u ∈ U ∧ ∃ w ∈ W, x = u + w›.1 w ‹w ∈ W ∧ x = u + w›.1
  Then P x = w
    := by rw [‹w ∈ W ∧ x = u + w›.2]; exact this
  Then x = u + P x
    := by rw [this]; exact ‹w ∈ W ∧ x = u + w›.2
  Then ∃ u ∈ U, x = u + P x, as desired
    := ⟨u, ‹u ∈ U ∧ ∃ w ∈ W, x = u + w›.1, this⟩

Theorem projection_compression (projection removes the component in an invariant summand)
  Let U, W ⊆ V.
  Suppose U is a subspace of V.
  Suppose W is a subspace of V.
  Suppose sum_space ![U, W] = Set.univ.
  Let P be a linear map from V to W.
  Suppose ∀ u ∈ U, ∀ w ∈ W, P (u + w) = w.
  Let S be a linear map from V to V.
  Suppose U is invariant under S.
  Then ∀ x : V, P (S (P x)) = P (S x).
Proof
  We claim that ∀ u ∈ U, P u = 0
    Let u ∈ U
    Because (∀ r ∈ U, ∀ s ∈ W, P (r + s) = s) ∧ W is a subspace of V, (P (u + 0) : V) = 0
      := ‹(∀ r ∈ U, ∀ s ∈ W, P (r + s) = s) ∧ W is a subspace of V›.1 u ‹u ∈ U› 0
        ‹(∀ r ∈ U, ∀ s ∈ W, P (r + s) = s) ∧ W is a subspace of V›.2.2.2.1
    Then (P u : V) = 0
      := by rw [← VectorSpace.additive_identity (F := F) u]; exact this
    Then P u = 0, as desired
      := Subtype.ext this
  We have ∀ u ∈ U, P u = 0, and call this hzero
    := this
  Let x ∈ V
  By projected_decomposition, choose u ∈ U such that x = u + P x
    := projected_decomposition ‹Subspace W› ‹sum_space ![U, W] = Set.univ› ‹∀ u ∈ U, ∀ w ∈ W, P (u + w) = w› x
  Because U is invariant under S, S u ∈ U
    := ‹U is invariant under S›.2 u ‹u ∈ U ∧ x = u + P x›.1
  By hzero, P (S u) = 0
    := hzero _ this
  We have P (S x) = P (S (u + P x))
                    := by rw [← ‹u ∈ U ∧ x = u + P x›.2]
                  = P (S u + S (P x))
                    := by rw [S.additivity u (P x)]
                  = P (S u) + P (S (P x))
                    := P.additivity (S u) (S (P x))
  Then P (S x) = 0 + P (S (P x))
    := by rw [this, ‹P (S u) = 0›]
  Then P (S (P x)) = P (S x), as desired
    := by
      rw [this, VectorSpace.commutativity 0 (P (S (P x))),
        VectorSpace.additive_identity (P (S (P x)))]

Theorem single_vector_basis (a nonzero vector is a basis of its span)
  Let x ∈ V.
  Suppose x ≠ 0.
  Then (fun _ : Fin 1 ↦ x) is a basis of (span (fun _ : Fin 1 ↦ x)).
Proof
  We claim that (fun _ : Fin 1 ↦ x) is linearly independent
    Let a : Fin 1 → F
    Suppose (∑ k : Fin 1, a k • x) = 0
    By Arta.Almanac.FiniteSums.sum_one, a 0 • x = 0
      := by rw [Arta.Almanac.FiniteSums.sum_one] at this; exact this
    We claim that a 0 = 0
      Suppose for a contradiction that a 0 ≠ 0
      We have (a 0)⁻¹ ⋅ a 0 = 1
        := by
          rw [Arta.Almanac.Field.ScalarField.multiplicative_commutativity]
          exact Arta.Almanac.Field.ScalarField.multiplicative_inverse _ this
      We have x = 1 • x
                  := (VectorSpace.multiplicative_identity x).symm
                = ((a 0)⁻¹ ⋅ a 0) • x
                  := by rw [this]
                = (a 0)⁻¹ • (a 0 • x)
                  := VectorSpace.scalar_associativity (a 0)⁻¹ (a 0) x
      By 1.31, x = 0, a contradiction
        := by rw [this, ‹a 0 • x = 0›, smul_zero]
    Let k ∈ Fin 1
    We have k = 0
      := Fin.ext (by omega)
    Then a k = 0, as desired
      := by rw [this]; exact ‹a 0 = 0›
  Then (fun _ : Fin 1 ↦ x) is a basis of (span (fun _ : Fin 1 ↦ x)), as desired
    := ⟨this, rfl⟩

Theorem initial_span_append (initial spans in the second part of an appended list)
  Let n, m ∈ ℕ and u : Fin n → V and v : Fin m → V and k ∈ Fin m.
  Then span (upTo v k) ⊆ span (upTo (Fin.append u v) (Fin.natAdd n k)).
Proof
  Define W = span (upTo (Fin.append u v) (Fin.natAdd n k))
  We have (W is a subspace of V), and call this hW using 2.6
    := (span_smallest _).1
  We claim that ∀ j, upTo v k j ∈ W
    Let j ∈ Fin m
    We consider the cases of j ≤ k
    Case j ≤ k
      We have Fin.natAdd n j ≤ Fin.natAdd n k
        := (show n + j.val ≤ n + k.val from by omega)
      By initial_span_member, (Fin.append u v) (Fin.natAdd n j) ∈ W
        := initial_span_member (Fin.append u v) this
      By Arta.Almanac.FiniteSets.append_right, v j ∈ W
        := by rw [Arta.Almanac.FiniteSets.append_right] at this; exact this
      Then upTo v k j ∈ W, as desired
        := by rw [upTo, ite_eq_left ‹j ≤ k›]; exact this
    Case ¬ j ≤ k
      By hW, 0 ∈ W
        := hW.2.2.1
      Then upTo v k j ∈ W, as desired
        := by rw [upTo, ite_eq_right ‹¬ j ≤ k›]; exact this
  By 2.6 and hW, span (upTo v k) ⊆ span (upTo (Fin.append u v) (Fin.natAdd n k)), as desired
    := (span_smallest (upTo v k)).2.2 W hW this

Theorem triangular_after_adjoining (adjoining an invariant first vector to a triangular basis)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let n ∈ ℕ and b : Fin n → U and x ∈ V.
  Let S be a linear map from V to V.
  Let R be a linear map from U to U.
  Suppose b is a basis of U.
  Suppose (ℳ(R, b)) is upper triangular.
  Suppose ∃ a : F, S x = a • x.
  Suppose ∀ k, ∃ a : F, S (b k) = a • x + R (b k).
  Let v : Fin (1 + n) → V.
  Suppose v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k).
  Suppose v is a basis of V.
  Then (ℳ(S, v)) is upper triangular.
Proof
  Define front = fun _ : Fin 1 ↦ x
  Define tail = fun k ↦ (b k : V)
  We claim that ∀ i : Fin 1, S (v (Fin.castAdd n i)) ∈ span (upTo v (Fin.castAdd n i))
    Let i ∈ Fin 1
    Because v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k), v (Fin.castAdd n i) = x
      := by rw [‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›, Arta.Almanac.FiniteSets.append_left]
    By initial_span_member, v (Fin.castAdd n i) ∈ span (upTo v (Fin.castAdd n i))
      := initial_span_member v (by omega)
    Then x ∈ span (upTo v (Fin.castAdd n i))
      := by rw [← ‹v (Fin.castAdd n i) = x›]; exact this
    Choose a ∈ F such that S x = a • x
      := ‹∃ a : F, S x = a • x›
    By 2.6, a • x ∈ span (upTo v (Fin.castAdd n i))
      := (span_smallest _).1.2.1 a x ‹x ∈ span (upTo v (Fin.castAdd n i))›
    Then S (v (Fin.castAdd n i)) ∈ span (upTo v (Fin.castAdd n i)), as desired
      := by rw [‹v (Fin.castAdd n i) = x›, ‹S x = a • x›]; exact this
  We have ∀ i : Fin 1, S (v (Fin.castAdd n i)) ∈ span (upTo v (Fin.castAdd n i)), and call this hfirst
    := this
  We claim that ∀ k : Fin n, S (v (Fin.natAdd 1 k)) ∈ span (upTo v (Fin.natAdd 1 k))
    Let k ∈ Fin n
    By 5.39, ∀ j, (span (upTo b j)) is invariant under R
      := (upper_triangular_conditions R ‹b is a basis of U›).1.mp ‹(ℳ(R, b)) is upper triangular›
    By this and 5.39, ∀ j, R (b j) ∈ span (upTo b j)
      := (upper_triangular_conditions R ‹b is a basis of U›).2.1.mp this
    Then R (b k) ∈ span (upTo b k)
      := this k
    By carrier_initial_span, (R (b k) : V) ∈ span (upTo tail k)
      := carrier_initial_span (b := b) (k := k) ‹U is a subspace of V› (R (b k)) this
    By initial_span_append, (R (b k) : V) ∈ span (upTo (Fin.append front tail) (Fin.natAdd 1 k))
      := initial_span_append front tail k this
    Because v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k), (R (b k) : V) ∈ span (upTo v (Fin.natAdd 1 k))
      := by rw [‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›]; exact this
    We have Fin.castAdd n 0 ≤ Fin.natAdd 1 k
      := (show 0 ≤ 1 + k.val from by omega)
    By initial_span_member, v (Fin.castAdd n 0) ∈ span (upTo v (Fin.natAdd 1 k))
      := initial_span_member v this
    Because v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k), x ∈ span (upTo v (Fin.natAdd 1 k))
      := by rw [‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›, Arta.Almanac.FiniteSets.append_left] at this; rw [‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›]; exact this
    Choose a ∈ F such that S (b k) = a • x + R (b k)
      := ‹∀ k, ∃ a : F, S (b k) = a • x + R (b k)› k
    By 2.6, a • x ∈ span (upTo v (Fin.natAdd 1 k))
      := (span_smallest _).1.2.1 a x ‹x ∈ span (upTo v (Fin.natAdd 1 k))›
    By 2.6, a • x + R (b k) ∈ span (upTo v (Fin.natAdd 1 k))
      := (span_smallest _).1.1 _ this _ ‹(R (b k) : V) ∈ span (upTo v (Fin.natAdd 1 k))›
    Because v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k), S (v (Fin.natAdd 1 k)) ∈ span (upTo v (Fin.natAdd 1 k)), as desired
      := by
        rw [‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›, Arta.Almanac.FiniteSets.append_right, ‹S (b k) = a • x + (R (b k) : V)›]
        rw [← ‹v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ b k)›]
        exact this
  By Arta.Almanac.FiniteSets.forall_append_indices and hfirst,
      ∀ k, S (v k) ∈ span (upTo v k)
    := Arta.Almanac.FiniteSets.forall_append_indices hfirst this
  By 5.39, ∀ k, (span (upTo v k)) is invariant under S
    := (upper_triangular_conditions S ‹v is a basis of V›).2.1.mpr this
  By this and 5.39, (ℳ(S, v)) is upper triangular, as desired
    := (upper_triangular_conditions S ‹v is a basis of V›).1.mpr this

Theorem compressed_operator (compression of an operator to a complement)
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let P be a linear map from V to U.
  Let T be a linear map from V to V.
  Then ∃ R : LinearMap U U,
    ∀ w, R w = P (T w).
Proof
  Define f = fun w : U ↦ P (T w)
  We claim that ∀ x y, f (x + y) = f x + f y
    Let x, y : U
    We have P (T (x.val + y.val)) = P (T x.val + T y.val)
      := by rw [T.additivity x.val y.val]
    Then f (x + y) = P (T x.val + T y.val)
                     := this
                   = f x + f y, as desired
                     := P.additivity (T x.val) (T y.val)
  We claim that ∀ a : F, ∀ x, f (a • x) = a • f x
    Let a ∈ F
    Let x : U
    We have P (T (a • x.val)) = P (a • T x.val)
      := by rw [T.homogeneity a x.val]
    Then f (a • x) = P (a • T x.val)
                     := this
                   = a • f x, as desired
                     := P.homogeneity a (T x.val)
  Then ∃ R : LinearMap U U,
      ∀ w, R w = P (T w), as desired
    := ⟨⟨f, ‹∀ x y, f (x + y) = f x + f y›, this⟩, fun _ ↦ rfl⟩

end SimultaneousTriangularSupport

Theorem 5.80 simultaneously_upper_triangular (commuting operators are simultaneously upper triangularizable)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Let S and T be linear maps from W to W.
  Suppose S commutes with T.
  Then ∃ n : ℕ, ∃ v : Fin n → W,
    v is a basis of W ∧
      (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular.
Proof
  We use strong induction on d = dim W
  We have W is finite-dimensional, and call this hfinite
    := ‹IsFiniteDimensional W›
  We have S commutes with T, and call this hcomm
    := ‹Commutes S T›
  By 2.31 and hfinite, choose m ∈ ℕ such that ∃ b : Fin m → W, b is a basis of W
    := exists_basis hfinite
  Choose b : Fin m → W such that b is a basis of W
    := ‹∃ b : Fin m → W, IsBasis b W›
  By dim_eq_length, dim W = m
    := dim_eq_length ‹IsBasis b W›
  We consider the cases of d ≤ 1
  Case d ≤ 1
    We claim that ∀ A : Fin m → Fin m → ℂ, A is upper triangular
      Let A : Fin m → Fin m → ℂ
      Let j, k ∈ Fin m
      Suppose k < j
      Then A j k = 0, as desired
        := by omega
    Then ∃ n : ℕ, ∃ v : Fin n → W, v is a basis of W ∧
        (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular, as desired
      := ⟨m, b, ‹IsBasis b W›, this _, this _⟩
  Case ¬ d ≤ 1
    We have 0 < m
      := by omega
    We claim that W ≠ {0}
      Suppose W = {0}
      By independent_vectors_nonzero, choose i ∈ Fin m such that b i ≠ 0
        := ⟨⟨0, ‹0 < m›⟩, independent_vectors_nonzero ‹IsBasis b W›.1 _⟩
      We have b i ∈ ({0} : Set W)
        := by rw [← ‹W = {0}›]; exact True.intro
      Then b i = 0, a contradiction
        := this
    By 5.78, hfinite and hcomm, choose x ∈ W such that
        (∃ a : ℂ, x is an eigenvector of S with eigenvalue a) ∧
          ∃ b : ℂ, x is an eigenvector of T with eigenvalue b
      := common_eigenvector hfinite this hcomm
    Choose a ∈ ℂ such that x is an eigenvector of S with eigenvalue a
      := ‹(∃ a : ℂ, eigenvector x S a) ∧ ∃ b : ℂ, eigenvector x T b›.1
    Choose c ∈ ℂ such that x is an eigenvector of T with eigenvalue c
      := ‹(∃ a : ℂ, eigenvector x S a) ∧ ∃ b : ℂ, eigenvector x T b›.2
    Define line = span (fun _ : Fin 1 ↦ x)
    We have line is a subspace of W, and call this hline using 2.6
      := (span_smallest (fun _ : Fin 1 ↦ x)).1
    We have ((fun _ : Fin 1 ↦ x) is a basis of line), and call this hbline using single_vector_basis
      := single_vector_basis ‹eigenvector x S a›.1
    By dim_eq_length and hbline, dim line = 1
      := dim_eq_length hbline
    By 2.6, x ∈ line
      := (span_smallest (fun _ : Fin 1 ↦ x)).2.1 0
    By hline, S x ∈ line
      := by rw [‹eigenvector x S a›.2]; exact hline.2.1 a x ‹x ∈ line›
    We have (line is invariant under S), and call this hSline using span_invariant_of_images
      := span_invariant_of_images (fun _ : Fin 1 ↦ this)
    By hline, T x ∈ line
      := by rw [‹eigenvector x T c›.2]; exact hline.2.1 c x ‹x ∈ line›
    We have (line is invariant under T), and call this hTline using span_invariant_of_images
      := span_invariant_of_images (fun _ : Fin 1 ↦ this)
    By 2.33, hfinite and hline, choose U : Set W such that
        U is a subspace of W ∧ sum_space ![line, U] = Set.univ ∧ (![line, U] is a direct sum)
      := exists_direct_complement hfinite hline
    We have U is a subspace of W, and call this hU
      := ‹Subspace U ∧ sum_space ![line, U] = Set.univ ∧ direct_sum ![line, U]›.1
    We have sum_space ![line, U] = Set.univ, and call this hsum
      := ‹Subspace U ∧ sum_space ![line, U] = Set.univ ∧ direct_sum ![line, U]›.2.1
    We have (![line, U]) is a direct sum, and call this hdirect
      := ‹Subspace U ∧ sum_space ![line, U] = Set.univ ∧ direct_sum ![line, U]›.2.2
    By direct_sum_projection, hline, hU, hsum and hdirect,
        choose P : LinearMap (F := ℂ) W U such that
          ∀ u ∈ line, ∀ w ∈ U, P (u + w) = w
      := direct_sum_projection hline hU hsum hdirect
    We have ∀ u ∈ line, ∀ w ∈ U, P (u + w) = w, and call this hP
      := ‹∀ u ∈ line, ∀ w ∈ U, (P (u + w) : W) = w›
    By compressed_operator and hU, choose S' : LinearMap (F := ℂ) U U such that
        ∀ w, S' w = P (S w)
      := compressed_operator hU P S
    By compressed_operator and hU, choose T' : LinearMap (F := ℂ) U U such that
        ∀ w, T' w = P (T w)
      := compressed_operator hU P T
    We have ∀ w, S' w = P (S w), and call this hS'
      := ‹∀ w, S' w = P (S w)›
    We have ∀ w, T' w = P (T w), and call this hT'
      := ‹∀ w, T' w = P (T w)›
    We claim that ∀ w : U, (S' ⋅ T') w = (T' ⋅ S') w
      Let w : U
      By operator_composition_apply, hS' and hT', (S' ⋅ T') w = P (S (P (T w)))
        := by rw [operator_composition_apply, hS', hT']
      By projection_compression, hline, hU, hsum, hP and hSline,
          (S' ⋅ T') w = P (S (T w))
        := by rw [this]; exact projection_compression hline hU hsum hP hSline (T w)
      By operator_composition_apply, hT' and hS', (T' ⋅ S') w = P (T (P (S w)))
        := by rw [operator_composition_apply, hT', hS']
      By projection_compression, hline, hU, hsum, hP and hTline,
          (T' ⋅ S') w = P (T (S w))
        := by rw [this]; exact projection_compression hline hU hsum hP hTline (S w)
      By hcomm, P (S (T w)) = P (T (S w))
        := congrArg (fun R : LinearMap (F := ℂ) W W ↦ P (R w)) hcomm
      Then (S' ⋅ T') w = (T' ⋅ S') w, as desired
        := by
          rw [‹(S' ⋅ T') w = P (S (T w))›, ‹(T' ⋅ S') w = P (T (S w))›]
          exact this
    We have (S' commutes with T'), and call this hcomm' using operators_equal
      := operators_equal this
    By 2.25, hfinite and hU, U is finite-dimensional
      := subspace_finite_dimensional hfinite hU
    We have ((Set.univ : Set U) is finite-dimensional), and call this hfiniteU using finite_subspace_carrier and hU
      := finite_subspace_carrier hU this
    By Arta.Almanac.FiniteSets.forall_two, hline and hU,
        ∀ k, ((![line, U] : Fin 2 → Set W) k) is a subspace of W
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨hline, hU⟩
    By 3.94, hfinite and hdirect,
        dim (sum_space ![line, U]) = ∑ k, dim ((![line, U] : Fin 2 → Set W) k)
      := (direct_sum_iff_dim hfinite this).mp hdirect
    By hsum and Arta.Almanac.FiniteSums.sum_two,
        dim W = dim line + dim U
      := by rw [← hsum]; rw [Arta.Almanac.FiniteSums.sum_two] at this; exact this
    We have dim U < d
      := by omega
    By carrier_dimension and hU, dim (Set.univ : Set U) = dim U
      := carrier_dimension hU ‹IsFiniteDimensional U›
    By the induction hypothesis, hfiniteU and hcomm', choose r ∈ ℕ such that
        ∃ u : Fin r → U, (u is a basis of U) ∧
          (ℳ(S', u)) is upper triangular ∧ (ℳ(T', u)) is upper triangular
      := ih (dim U) ‹dim U < d› hfiniteU hcomm' this
    Choose u : Fin r → U such that (u is a basis of U) ∧
        (ℳ(S', u)) is upper triangular ∧ (ℳ(T', u)) is upper triangular
      := ‹∃ u : Fin r → U, IsBasis u U ∧
        upper_triangular_matrix ℳ(S', u) ∧ upper_triangular_matrix ℳ(T', u)›
    We have (u is a basis of U) ∧
        (ℳ(S', u)) is upper triangular ∧ (ℳ(T', u)) is upper triangular, and call this hu
      := ‹IsBasis u U ∧ upper_triangular_matrix ℳ(S', u) ∧ upper_triangular_matrix ℳ(T', u)›
    By carrier_basis_in_subspace, hU and hu, (fun k ↦ (u k : W)) is a basis of U
      := carrier_basis_in_subspace U hU hu.1
    Define v = Fin.append (fun _ : Fin 1 ↦ x) (fun k ↦ u k)
    We have (v is a basis of W), and call this hv using
        basis_of_two_summands, hfinite, hline, hU, hsum, hdirect and hbline
      := basis_of_two_summands hfinite hline hU hsum hdirect hbline this
    We claim that ∀ z : W, ∃ a : ℂ, z = a • x + P z
      Let z ∈ W
      By projected_decomposition, hU, hsum and hP, choose y ∈ line such that z = y + P z
        := projected_decomposition hU hsum hP z
      Choose e : Fin 1 → ℂ such that y = ∑ k : Fin 1, e k • x
        := ‹y ∈ line ∧ z = y + (P z : W)›.1
      By Arta.Almanac.FiniteSums.sum_one, y = e 0 • x
        := by rw [‹y = ∑ k : Fin 1, e k • x›, Arta.Almanac.FiniteSums.sum_one]
      Then z = e 0 • x + P z
        := by rw [← this]; exact ‹y ∈ line ∧ z = y + (P z : W)›.2
      Then ∃ a : ℂ, z = a • x + P z, as desired
        := ⟨e 0, this⟩
    We have ∀ z : W, ∃ a : ℂ, z = a • x + P z, and call this hdecomp
      := this
    We claim that ∀ k, ∃ a : ℂ, S (u k) = a • x + S' (u k)
      Let k ∈ Fin r
      By hdecomp, choose e ∈ ℂ such that S (u k) = e • x + P (S (u k))
        := hdecomp (S (u k))
      By hS', S (u k) = e • x + S' (u k)
        := by rw [hS' (u k)]; exact this
      Then ∃ a : ℂ, S (u k) = a • x + S' (u k), as desired
        := ⟨e, this⟩
    By triangular_after_adjoining, hU, hu and hv, (ℳ(S, v)) is upper triangular
      := triangular_after_adjoining hU hu.1 hu.2.1 ⟨a, ‹eigenvector x S a›.2⟩ this rfl hv
    We claim that ∀ k, ∃ a : ℂ, T (u k) = a • x + T' (u k)
      Let k ∈ Fin r
      By hdecomp, choose e ∈ ℂ such that T (u k) = e • x + P (T (u k))
        := hdecomp (T (u k))
      By hT', T (u k) = e • x + T' (u k)
        := by rw [hT' (u k)]; exact this
      Then ∃ a : ℂ, T (u k) = a • x + T' (u k), as desired
        := ⟨e, this⟩
    By triangular_after_adjoining, hU, hu and hv, (ℳ(T, v)) is upper triangular
      := triangular_after_adjoining hU hu.1 hu.2.2 ⟨c, ‹eigenvector x T c›.2⟩ this rfl hv
    By hv, ∃ n : ℕ, ∃ v : Fin n → W, v is a basis of W ∧
        (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular, as desired
      := ⟨1 + r, v, hv, ‹upper_triangular_matrix ℳ(S, v)›, this⟩

Theorem upper_triangular_arithmetic (sums and products of upper-triangular matrices)
  Let n ∈ ℕ and A, B : Fin n → Fin n → F.
  Suppose A is upper triangular.
  Suppose B is upper triangular.
  Then (A + B) is upper triangular ∧ (matrix_product A B) is upper triangular ∧
    ∀ k, matrix_product A B k k = A k k ⋅ B k k.
Proof
  We claim that (A + B) is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    Because A is upper triangular ∧ B is upper triangular, (A + B) j k = 0, as desired
      := by
        rw [matrix_add_apply, ‹A is upper triangular ∧ B is upper triangular›.1 j k this,
          ‹A is upper triangular ∧ B is upper triangular›.2 j k this]
        ring
  We have (A + B) is upper triangular, and call this hadd
    := this
  We claim that (matrix_product A B) is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    We claim that ∀ r, A j r ⋅ B r k = 0
      Let r ∈ Fin n
      We consider the cases of r < j
      Case r < j
        Because A is upper triangular, A j r ⋅ B r k = 0, as desired
          := by rw [‹A is upper triangular› j r this]; ring
      Case ¬ r < j
        Then k < r
          := by omega
        Because B is upper triangular, A j r ⋅ B r k = 0, as desired
          := by rw [‹B is upper triangular› r k this]; ring
    Then matrix_product A B j k = ∑ r : Fin n, 0
                                  := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ this r)
                                = 0, as desired
                                  := Arta.Almanac.FiniteSums.sum_zero Finset.univ
  We have (matrix_product A B) is upper triangular, and call this hprod
    := this
  We claim that ∀ k, matrix_product A B k k = A k k ⋅ B k k
    Let k ∈ Fin n
    We claim that ∀ r, A k r ⋅ B r k = if r = k then A k k ⋅ B k k else 0
      Let r ∈ Fin n
      We consider the cases of r = k
      Case r = k
        Then A k r ⋅ B r k = A k k ⋅ B k k, as desired
          := by rw [this]
      Case r ≠ k
        We consider the cases of r < k
        Case r < k
          Because A is upper triangular, A k r ⋅ B r k = 0, as desired
            := by rw [‹A is upper triangular› k r this]; ring
        Case ¬ r < k
          Then k < r
            := by omega
          Because B is upper triangular, A k r ⋅ B r k = 0, as desired
            := by rw [‹B is upper triangular› r k this]; ring
    Then matrix_product A B k k = ∑ r : Fin n, (if r = k then A k k ⋅ B k k else 0)
                                  := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ this r)
                                = A k k ⋅ B k k, as desired
                                  := Arta.Almanac.FiniteSums.sum_single k (A k k ⋅ B k k)
  By hadd and hprod, (A + B) is upper triangular ∧ (matrix_product A B) is upper triangular ∧
      (∀ k, matrix_product A B k k = A k k ⋅ B k k), as desired
    := ⟨hadd, hprod, this⟩

Theorem 5.81 eigenvalues_sum_product (eigenvalues of sum and product of commuting operators)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Let S and T be linear maps from W to W.
  Suppose S commutes with T.
  Then the following hold:
    (a) ∀ a : ℂ, a is an eigenvalue of (S + T) → ∃ b c : ℂ,
      b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b + c;
    (b) ∀ a : ℂ, a is an eigenvalue of (S ⋅ T) → ∃ b c : ℂ,
      b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b ⋅ c.
Proof
  By 5.80, choose n ∈ ℕ such that ∃ v : Fin n → W,
      v is a basis of W ∧
        (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular
    := simultaneously_upper_triangular ‹IsFiniteDimensional W› ‹Commutes S T›
  Choose v : Fin n → W such that v is a basis of W ∧
      (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular
    := ‹∃ v : Fin n → W, IsBasis v W ∧
      upper_triangular_matrix ℳ(S, v) ∧ upper_triangular_matrix ℳ(T, v)›
  We have v is a basis of W ∧
      (ℳ(S, v)) is upper triangular ∧ (ℳ(T, v)) is upper triangular, and call this hv
    := ‹IsBasis v W ∧
      upper_triangular_matrix ℳ(S, v) ∧ upper_triangular_matrix ℳ(T, v)›
  By 3.35 and hv, ℳ(S + T, v) = ℳ(S, v) + ℳ(T, v), and call this hadd
    := matrixOf_add (S := S) (T := T) hv.1 hv.1
  By 3.43 and hv, ℳ(S ⋅ T, v) = matrix_product ℳ(S, v) ℳ(T, v), and call this hprod
    := matrixOf_comp (S := S) (T := T) hv.1 hv.1 hv.1
  By upper_triangular_arithmetic and hv,
      (ℳ(S, v) + ℳ(T, v)) is upper triangular ∧
        (matrix_product ℳ(S, v) ℳ(T, v)) is upper triangular ∧
          ∀ k, matrix_product ℳ(S, v) ℳ(T, v) k k = ℳ(S, v) k k ⋅ ℳ(T, v) k k,
      and call this harithmetic
    := upper_triangular_arithmetic hv.2.1 hv.2.2
  We claim that ∀ a : ℂ, a is an eigenvalue of (S + T) → ∃ b c : ℂ,
      b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b + c
    Let a ∈ ℂ
    Suppose a is an eigenvalue of (S + T)
    By hadd and harithmetic, (ℳ(S + T, v)) is upper triangular
      := by rw [hadd]; exact harithmetic.1
    By 5.41 and hv, choose k ∈ Fin n such that ℳ(S + T, v) k k = a
      := (eigenvalues_upper_triangular (T := (S + T)) hv.1 this a).mp ‹eigenvalue a (S + T)›
    By 5.41 and hv, (ℳ(S, v) k k) is an eigenvalue of S
      := (eigenvalues_upper_triangular (T := S) hv.1 hv.2.1 _).mpr ⟨k, rfl⟩
    By 5.41 and hv, (ℳ(T, v) k k) is an eigenvalue of T
      := (eigenvalues_upper_triangular hv.1 hv.2.2 _).mpr ⟨k, rfl⟩
    By hadd and 3.34, a = ℳ(S, v) k k + ℳ(T, v) k k
      := by
        rw [← ‹ℳ(S + T, v) k k = a›, hadd]
        exact matrix_add_apply (F := ℂ) ℳ(S, v) ℳ(T, v) k k
    Then ∃ b c : ℂ, b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b + c, as desired
      := ⟨ℳ(S, v) k k, ℳ(T, v) k k, ‹eigenvalue (ℳ(S, v) k k) S›,
        ‹eigenvalue (ℳ(T, v) k k) T›, this⟩
  We have ∀ a : ℂ, a is an eigenvalue of (S + T) → ∃ b c : ℂ,
      b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b + c, and call this hsum
    := this
  We claim that ∀ a : ℂ, a is an eigenvalue of (S ⋅ T) → ∃ b c : ℂ,
      b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b ⋅ c
    Let a ∈ ℂ
    Suppose a is an eigenvalue of (S ⋅ T)
    By hprod and harithmetic, (ℳ(S ⋅ T, v)) is upper triangular
      := by rw [hprod]; exact harithmetic.2.1
    By 5.41 and hv, choose k ∈ Fin n such that ℳ(S ⋅ T, v) k k = a
      := (eigenvalues_upper_triangular (T := (S ⋅ T)) hv.1 this a).mp ‹eigenvalue a (S ⋅ T)›
    By 5.41 and hv, (ℳ(S, v) k k) is an eigenvalue of S
      := (eigenvalues_upper_triangular (T := S) hv.1 hv.2.1 _).mpr ⟨k, rfl⟩
    By 5.41 and hv, (ℳ(T, v) k k) is an eigenvalue of T
      := (eigenvalues_upper_triangular hv.1 hv.2.2 _).mpr ⟨k, rfl⟩
    By hprod and harithmetic, a = ℳ(S, v) k k ⋅ ℳ(T, v) k k
      := by rw [← ‹ℳ(S ⋅ T, v) k k = a›, hprod]; exact harithmetic.2.2 k
    Then ∃ b c : ℂ, b is an eigenvalue of S ∧ c is an eigenvalue of T ∧ a = b ⋅ c, as desired
      := ⟨ℳ(S, v) k k, ℳ(T, v) k k, ‹eigenvalue (ℳ(S, v) k k) S›,
        ‹eigenvalue (ℳ(T, v) k k) T›, this⟩
  By hsum, (a) and (b) hold, as desired
    := ⟨hsum, this⟩

end Corpus.Axler
