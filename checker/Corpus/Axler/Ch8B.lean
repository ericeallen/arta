import Corpus.Axler.TriangularMatrices

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open Arta.Almanac.PolynomialFunctions (indexed_product_degree linear_factor_degree power_degree)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.

section GeneralizedEigenspaces

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Definition 8.19 generalizedEigenspace (generalized eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Define G(μ, T) = {v : V | ∃ k : ℕ, 0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0}.

Theorem generalized_eigenspace_eigenvectors (8.19 generalized eigenspace as the generalized eigenvectors and 0)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Then G(μ, T) = {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}.
Proof
  We claim that G(μ, T) ⊆ {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}
    Let v ∈ G(μ, T)
    If v = 0, then v ∈ {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}
      := Or.inr this
    Now suppose v ≠ 0
      := by inspection
      Then v is a generalized eigenvector of T with eigenvalue μ
        := ⟨this, ‹v ∈ G(μ, T)›⟩
      Thus v ∈ {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}, as desired
        := Or.inl this
  We claim that {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0} ⊆ G(μ, T)
    Let v ∈ {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}
    If v = 0, then v ∈ G(μ, T)
      := ⟨1, Nat.zero_lt_succ 0, by rw [this, linear_map_zero]⟩
    Now suppose v ≠ 0
      := by inspection
      Then v is a generalized eigenvector of T with eigenvalue μ
        := ‹generalized_eigenvector v T μ ∨ v = 0›.resolve_right this
      Thus v ∈ G(μ, T), as desired
        := this.2
  Then G(μ, T) = {v : V | v is a generalized eigenvector of T with eigenvalue μ} ∪ {0}, as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹G(μ, T) ⊆ {v : V | generalized_eigenvector v T μ} ∪ {0}› this

Theorem eigenspace_subset_generalized (8.19 eigenspace is contained in generalized eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Then E(μ, T) ⊆ G(μ, T).
Proof
  Let v ∈ E(μ, T)
  By eigenspace_null, v ∈ null (T - μ • I (V := V))
    := by rw [← eigenspace_null]; exact ‹v ∈ E(μ, T)›
  By opPower_succ_apply and opPower_zero_apply, ((T - μ • I (V := V)) ^ 1) v = 0
    := by rw [opPower_succ_apply, opPower_zero_apply]; exact this
  Thus v ∈ G(μ, T), as desired
    := ⟨1, Nat.zero_lt_succ 0, this⟩

Theorem 8.20 generalizedEigenspace_eq_null (description of generalized eigenspaces)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then G(μ, T) = null ((T - μ • I (V := V)) ^ (dim V)).
Proof
  We claim that G(μ, T) ⊆ null ((T - μ • I (V := V)) ^ (dim V))
    Let v ∈ G(μ, T)
    Choose k ∈ ℕ such that 0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0
      := ‹v ∈ G(μ, T)›
    By null_pow_subset_dimension, v ∈ null ((T - μ • I (V := V)) ^ (dim V)), as desired
      := null_pow_subset_dimension ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (T - μ • I) k
        ‹0 < k ∧ ((T - μ • I (V := V)) ^ k) v = 0›.2
  We claim that null ((T - μ • I (V := V)) ^ (dim V)) ⊆ G(μ, T)
    Let v ∈ null ((T - μ • I (V := V)) ^ (dim V))
    By dimension_positive, 0 < dim V
      := dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
    Then v ∈ G(μ, T), as desired
      := ⟨dim V, this,
        ‹v ∈ null ((T - μ • I) ^ (dim V))›⟩
  Then G(μ, T) = null ((T - μ • I (V := V)) ^ (dim V)), as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹G(μ, T) ⊆ null ((T - μ • I) ^ (dim V))› this

Theorem generalizedEigenspace_subspace (8.20 generalized eigenspace is a subspace)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then G(μ, T) is a subspace of V.
Proof
  By 8.20 and 3.13, G(μ, T) is a subspace of V, as desired
    := by rw [generalizedEigenspace_eq_null ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T μ]; exact null_subspace _

Theorem generalizedEigenspace_shift_invariant (8.20 generalized eigenspace is invariant under the shifted operator)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then G(μ, T) is invariant under (T - μ • I (V := V)).
Proof
  Define S = T - μ • I (V := V)
  By generalizedEigenspace_subspace, G(μ, T) is a subspace of V
    := generalizedEigenspace_subspace ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T μ
  We claim that ∀ v ∈ G(μ, T), S v ∈ G(μ, T)
    Let v ∈ G(μ, T)
    Choose k ∈ ℕ such that 0 < k ∧ (S ^ k) v = 0
      := ‹v ∈ G(μ, T)›
    By opPower_apply_commute, (S ^ k) (S v) = 0
      := by rw [opPower_apply_commute, ‹0 < k ∧ (S ^ k) v = 0›.2, linear_map_zero]
    Thus S v ∈ G(μ, T), as desired
      := ⟨k, ‹0 < k ∧ (S ^ k) v = 0›.1, this⟩
  Thus G(μ, T) is invariant under S, as desired
    := ⟨‹Subspace G(μ, T)›, this⟩

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem generalized_eigenvectors_zero
  Let T be a linear map from V to V.
  Let m ∈ ℕ and μ : Fin m → F and w : Fin m → V.
  Suppose μ is injective.
  Suppose ∀ k, w k ≠ 0 → (w k) is a generalized eigenvector of T with eigenvalue (μ k).
  Suppose (∑ k, w k) = 0.
  Then ∀ k, w k = 0.
Proof
  Define nonzero = fun k : Fin m ↦ w k ≠ 0
  Define s = Finset.univ.filter nonzero
  Define e = s.equivFin
  Define z = fun i : Fin s.card ↦ w (e.symm i)
  We claim that (fun i : Fin s.card ↦ μ (e.symm i)) is injective
    Let i, j ∈ Fin s.card
    Suppose μ (e.symm i) = μ (e.symm j)
    Because μ is injective, (e.symm i).val = (e.symm j).val
      := ‹Function.Injective μ› this
    Hence e.symm i = e.symm j
      := Subtype.ext this
    Hence i = j, as desired
      := Arta.Almanac.FiniteSets.equiv_injective e.symm this
  We have (fun i : Fin s.card ↦ μ (e.symm i)) is injective, and call this hinj
    := this
  We claim that ∀ i : Fin s.card, (z i) is a generalized eigenvector of T with eigenvalue (μ (e.symm i))
    Let i ∈ Fin s.card
    We have (e.symm i).val ∈ s
      := (e.symm i).property
    We have w (e.symm i) ≠ 0
      := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
       (p := nonzero) (x := (e.symm i).val)).mp this).2
    Then (z i) is a generalized eigenvector of T with eigenvalue (μ (e.symm i)), as desired
      := ‹∀ k, w k ≠ 0 → generalized_eigenvector (w k) T (μ k)› _ this
  By 8.12 and hinj, z is linearly independent, and call this hind
    := generalized_eigenvectors_linIndep ‹IsFiniteDimensional V›
      ‹V ≠ {0}› hinj this
  We claim that ∀ i : Fin s.card, 1 • w (e.symm i) = w (e.symm i)
    Let i ∈ Fin s.card
    Then 1 • w (e.symm i) = w (e.symm i), as desired
      := VectorSpace.multiplicative_identity (w (e.symm i))
  Because (∑ k, w k) = 0, (∑ i : Fin s.card, 1 • w (e.symm i)) = ∑ i : Fin s.card, w (e.symm i)
                                                                 := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
                                                               = ∑ i : s, w i
                                                                 := Arta.Almanac.FiniteSums.sum_reindex e.symm (fun i : s ↦ w i)
                                                               = ∑ k ∈ s, w k
                                                                 := Arta.Almanac.FiniteSums.sum_subtype s w
                                                               = ∑ k, w k
                                                                 := Arta.Almanac.FiniteSums.sum_filter_nonzero (S := Finset.univ) (g := w)
                                                               = 0
                                                                 := ‹(∑ k, w k) = 0›
  By hind, ∀ i : Fin s.card, (1 : F) = 0
    := hind (fun _ ↦ 1) this
  Let k ∈ Fin m
  Suppose for a contradiction that w k ≠ 0
  We have k ∈ (Finset.univ : Finset (Fin m)) ∧ w k ≠ 0
    := ⟨Arta.Almanac.FiniteSets.member_univ k, this⟩
  Then k ∈ s
    := (Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
     (p := nonzero) (x := k)).mpr this
  Hence (1 : F) = 0
    := ‹∀ i : Fin s.card, (1 : F) = 0› (e ⟨k, this⟩)
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

end


Theorem generalizedEigenspace_dimension_positive
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Suppose μ is an eigenvalue of T.
  Then 0 < dim G(μ, T).
Proof
  Define U = G(μ, T)
  By generalizedEigenspace_subspace, U is a subspace of V
    := generalizedEigenspace_subspace ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T μ
  Choose w ∈ V such that w ≠ 0 ∧ T w = μ • w
    := ‹eigenvalue μ T›
  By eigenspace_subset_generalized, w ∈ U
    := eigenspace_subset_generalized ‹IsFiniteDimensional V›
      ‹V ≠ {0}› μ T ‹w ≠ 0 ∧ T w = μ • w›.2
  We claim that U ≠ {0}
    Suppose U = {0}
    Then w ∈ ({0} : Set V)
      := by rw [← this]; exact ‹w ∈ U›
    Hence w = 0
      := this
    This is a contradiction
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By PowerSubspaces.subspace_type_finite, (Set.univ : Set U) is finite-dimensional
    := PowerSubspaces.subspace_type_finite (U := U) ‹Subspace U› ‹IsFiniteDimensional U›
  By PowerSubspaces.subspace_type_nonzero, (Set.univ : Set U) ≠ {0}
    := PowerSubspaces.subspace_type_nonzero (U := U) ‹Subspace U› ‹U ≠ {0}›
  By dimension_positive and PowerSubspaces.subspace_type_dimension, 0 < dim U, as desired
    := by
      rw [← PowerSubspaces.subspace_type_dimension (U := U) ‹Subspace U› ‹IsFiniteDimensional U›]
      exact dimension_positive ‹IsFiniteDimensional (Set.univ : Set U)› this


end GeneralizedEigenspaces

noncomputable def generalizedRestriction {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    (T : LinearMap V V) (μ : F)
    (hfinite : IsFiniteDimensional V := by assumption)
    (hnonzero : V ≠ {0} := by assumption) :=
  let subspace : Subspace G(μ, T) :=
    by apply generalizedEigenspace_subspace <;> assumption
  let invariant : invariant_subspace G(μ, T) (T - μ • I (V := V)) :=
    by apply generalizedEigenspace_shift_invariant <;> assumption
  ((T - μ • I (V := V))|_G(μ, T))

section ComplexDecomposition

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.22 generalized_eigenspace_decomposition (generalized eigenspace decomposition)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then the following hold:
    (a) ∀ k, G(μ k, T) is invariant under T;
    (b) ∀ k, (generalizedRestriction T (μ k)) is nilpotent;
    (c) sum_space (fun k ↦ G(μ k, T)) = Set.univ ∧
      (fun k ↦ G(μ k, T)) is a direct sum.
Proof
  Define U = fun k : Fin m ↦ G(μ k, T)
  Define n = dim W
  We claim that ∀ k, (U k) is a subspace of W
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W, as desired
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  We claim that ∀ k, (U k) is invariant under T
    Let k ∈ Fin m
    By linear_factor_polynomial, (fun z : ℂ ↦ z - μ k) is a polynomial
      := linear_factor_polynomial (μ k)
    By this and ShiftPolynomials.power_polynomial,
        (fun z : ℂ ↦ (z - μ k) ^ n) is a polynomial
      := ShiftPolynomials.power_polynomial this n
    By 5.18, (null ((fun z : ℂ ↦ (z - μ k) ^ n)(T))) is invariant under T
      := (null_range_invariant T this).1
    By 8.20 and ShiftPolynomials.shifted_power_apply, (U k) is invariant under T, as desired
      := by
        rw (transparency := .default) [ShiftPolynomials.shifted_power_apply (F := ℂ)] at this
        simp only [U]
        rw [generalizedEigenspace_eq_null ‹IsFiniteDimensional W›
          ‹W ≠ {0}› T (μ k)]; exact this
  We claim that ∀ k, (generalizedRestriction T (μ k)) is nilpotent
    Let k ∈ Fin m
    Define A = T - μ k • I (F := ℂ) (V := W)
    By generalizedEigenspace_shift_invariant, (U k) is invariant under A
      := generalizedEigenspace_shift_invariant ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
    We have (U k) is a subspace of W
      := ‹∀ k, Subspace (U k)› k
    Define S = generalizedRestriction T (μ k)
    We claim that ∀ u : U k, (S ^ n) u = (0 : LinearMap (F := ℂ) (U k) (U k)) u
      Let u : U k
      We have (u : W) ∈ G(μ k, T)
        := u.property
      By 8.20, (A ^ n) u = 0
        := by rw [generalizedEigenspace_eq_null ‹IsFiniteDimensional W›
          ‹W ≠ {0}› T (μ k)] at this; exact this
      By power_restriction, ((S ^ n) u : W) = 0
        := by rw [← this]; exact power_restriction ‹Subspace (U k)› ‹invariant_subspace (U k) A› n u
      Then (S ^ n) u = 0
        := Subtype.ext this
      By map_zero_apply, (S ^ n) u = (0 : LinearMap (F := ℂ) (U k) (U k)) u, as desired
        := by rw [map_zero_apply u]; exact this
    By linear_map_ext, S ^ n = 0
      := linear_map_ext this
    By dimension_positive, 0 < n
      := dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
    Then S is nilpotent, as desired
      := ⟨n, this, ‹S ^ n = 0›⟩
  We claim that ∀ w : Fin m → W, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0
    Let w ∈ Fin m → W
    Suppose ∀ k, w k ∈ U k
    Suppose (∑ k, w k) = 0
    We claim that ∀ k, w k ≠ 0 → (w k) is a generalized eigenvector of T with eigenvalue (μ k)
      Let k ∈ Fin m
      Suppose w k ≠ 0
      Then (w k) is a generalized eigenvector of T with eigenvalue (μ k), as desired
        := ⟨this, ‹∀ k, w k ∈ U k› k⟩
    By generalized_eigenvectors_zero, ∀ k, w k = 0, as desired
      := generalized_eigenvectors_zero ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹eigenvalues μ T›.1 this ‹(∑ k, w k) = 0›
  By 1.45, U is a direct sum
    := (direct_sum_iff ‹∀ k, Subspace (U k)›).mpr this
  By 1.40, (sum_space U) is a subspace of W
    := (sum_smallest ‹∀ k, Subspace (U k)›).1
  By 8.9, choose r ∈ ℕ such that ∃ v : Fin r → W,
      v is a basis of W ∧ ∀ j, ∃ α : ℂ, (v j) is a generalized eigenvector of T with eigenvalue α
    := exists_generalized_eigenbasis ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T
  Choose v ∈ Fin r → W such that
      v is a basis of W ∧ ∀ j, ∃ α : ℂ, (v j) is a generalized eigenvector of T with eigenvalue α
    := this
  We claim that ∀ j, v j ∈ sum_space U
    Let j ∈ Fin r
    Choose α ∈ ℂ such that (v j) is a generalized eigenvector of T with eigenvalue α
      := ‹IsBasis v Set.univ ∧ ∀ j, ∃ α : ℂ, generalized_eigenvector (v j) T α›.2 j
    By eigenvalue_of_generalized_eigenvector, α is an eigenvalue of T
      := eigenvalue_of_generalized_eigenvector ‹IsFiniteDimensional W›
        ‹W ≠ {0}› this
    Choose k ∈ Fin m such that μ k = α
      := (‹eigenvalues μ T›.2 α).mp this
    We have v j ∈ U k
      := by simp only [U]; rw [‹μ k = α›]; exact ‹generalized_eigenvector (v j) T α›.2
    By 1.40, v j ∈ sum_space U, as desired
      := (sum_smallest ‹∀ k, Subspace (U k)›).2.1 k this
  By 2.6, span v ⊆ sum_space U
    := (span_smallest v).2.2 (sum_space U) ‹Subspace (sum_space U)› this
  Then W ⊆ sum_space U
    := by rw [‹IsBasis v Set.univ ∧ ∀ j, ∃ α : ℂ, generalized_eigenvector (v j) T α›.1.2] at this; exact this
  Then sum_space U = Set.univ
    := Arta.Almanac.Sets.subset_antisymm (fun _ _ ↦ True.intro) this
  Then (∀ k, (U k) is invariant under T) ∧
    (∀ k, (generalizedRestriction T (μ k)) is nilpotent) ∧
    sum_space U = Set.univ ∧ U is a direct sum
    := ⟨‹∀ k, invariant_subspace (U k) T›,
      ‹∀ k, Nilpotent (generalizedRestriction T (μ k))›, this, ‹direct_sum U›⟩

end ComplexDecomposition

section Multiplicities

Throughout, let V be a vector space over F.

Definition 8.23 eigenvalueMultiplicity (multiplicity)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Define eigenvalueMultiplicity T μ = dim G(μ, T).

Theorem eigenvalueMultiplicity_eq_null (8.23 multiplicity as the dimension of a null space)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Suppose μ is an eigenvalue of T.
  Then eigenvalueMultiplicity T μ =
    dim (null ((T - μ • I (V := V)) ^ (dim V))).
Proof
  By 8.20, G(μ, T) = null ((T - μ • I (V := V)) ^ (dim V))
    := generalizedEigenspace_eq_null ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T μ
  Thus eigenvalueMultiplicity T μ = dim (null ((T - μ • I (V := V)) ^ (dim V))), as desired
    := congrArg dim this

end Multiplicities

section ComplexMultiplicities

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.25 sum_multiplicities (sum of the multiplicities equals dimension)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Then ∑ k, eigenvalueMultiplicity T (μ k) = dim W.
Proof
  Define U = fun k : Fin m ↦ G(μ k, T)
  By 8.22, sum_space U = Set.univ ∧ U is a direct sum
    := (generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›).2.2
  We claim that ∀ k, (U k) is a subspace of W
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W, as desired
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  By 3.94, dim (sum_space U) = ∑ k, dim G(μ k, T)
    := (direct_sum_iff_dim ‹IsFiniteDimensional W› this).mp
      ‹sum_space U = Set.univ ∧ direct_sum U›.2
  Thus ∑ k, eigenvalueMultiplicity T (μ k) = dim W, as desired
    := by rw [‹sum_space U = Set.univ ∧ direct_sum U›.1] at this; exact this.symm

end ComplexMultiplicities

section MultiplicityTerminology

Throughout, let V be a vector space over F.

Definition algebraicMultiplicity (8.25 algebraic multiplicity)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Define algebraicMultiplicity T μ = eigenvalueMultiplicity T μ.

Definition geometricMultiplicity (8.25 geometric multiplicity)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Define geometricMultiplicity T μ = dim E(μ, T).

end MultiplicityTerminology

section CharacteristicPolynomials

Throughout, let W be a vector space over ℂ.

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem finite_eigenvalue_list
  Suppose W is finite-dimensional.
  Let T be a linear map from W to W.
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T.
Proof
  By minimalPolynomial_factors, choose n ∈ ℕ such that ∃ ν : Fin n → ℂ,
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - ν k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, ν k = a
    := minimalPolynomial_factors ‹IsFiniteDimensional W› T
  Choose ν ∈ Fin n → ℂ such that
      (∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - ν k)) ∧
        ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, ν k = a
    := this
  Define s = Finset.univ.image ν
  Define e = s.equivFin
  Define μ = fun i : Fin s.card ↦ (e.symm i).val
  We claim that μ is injective
    Let i, j ∈ Fin s.card
    Suppose μ i = μ j
    Then e.symm i = e.symm j
      := Subtype.ext this
    By Arta.Almanac.FiniteSets.equiv_injective, i = j, as desired
      := Arta.Almanac.FiniteSets.equiv_injective e.symm this
  We claim that ∀ a : ℂ, a is an eigenvalue of T ↔ ∃ k, μ k = a
    Let a ∈ ℂ
    First suppose a is an eigenvalue of T
      Choose j ∈ Fin n such that ν j = a
        := (‹(∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - ν k)) ∧
          ∀ a : ℂ, eigenvalue a T ↔ ∃ k, ν k = a›.2 a).mp this
      We have ∃ j ∈ (Finset.univ : Finset (Fin n)), ν j = a
        := ⟨j, Arta.Almanac.FiniteSets.member_univ j, this⟩
      By Arta.Almanac.FiniteSets.member_image, a ∈ s
        := (Arta.Almanac.FiniteSets.member_image (s := Finset.univ) (f := ν) (y := a)).mpr this
      Define b = (⟨a, ‹a ∈ s›⟩ : s)
      By Arta.Almanac.FiniteSets.inverse_apply, e.symm (e b) = b
        := Arta.Almanac.FiniteSets.inverse_apply e b
      Then μ (e b) = a
        := congrArg Subtype.val this
      Then ∃ k, μ k = a, as desired
        := ⟨e b, this⟩
    Conversely, suppose ∃ k, μ k = a
      Choose k ∈ Fin s.card such that μ k = a
        := this
      We have a ∈ s
        := by rw [← this]; exact (e.symm k).property
      By Arta.Almanac.FiniteSets.member_image, choose j ∈ Fin n such that j ∈ Finset.univ ∧ ν j = a
        := (Arta.Almanac.FiniteSets.member_image (s := Finset.univ) (f := ν) (y := a)).mp this
      Then a is an eigenvalue of T, as desired
        := (‹(∀ z : ℂ, minimalPolynomial T z = ∏ k, (z - ν k)) ∧
          ∀ a : ℂ, eigenvalue a T ↔ ∃ k, ν k = a›.2 a).mpr ⟨j, this.2⟩
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T, as desired
    := ⟨s.card, μ, ‹Function.Injective μ›, this⟩

end

Theorem eigenvalue_image_membership
  Let T be a linear map from W to W.
  Let m ∈ ℕ.
  Let μ ∈ Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Let a ∈ ℂ.
  Then a ∈ Finset.univ.image μ ↔ a is an eigenvalue of T.
Proof
  First suppose a ∈ Finset.univ.image μ
    By Arta.Almanac.FiniteSets.member_image, choose k ∈ Fin m such that k ∈ Finset.univ ∧ μ k = a
      := (Arta.Almanac.FiniteSets.member_image (s := Finset.univ) (f := μ) (y := a)).mp this
    Then a is an eigenvalue of T, as desired
      := (‹eigenvalues μ T›.2 a).mpr ⟨k, this.2⟩
  Conversely, suppose a is an eigenvalue of T
    Choose k ∈ Fin m such that μ k = a
      := (‹eigenvalues μ T›.2 a).mp this
    We have ∃ k ∈ (Finset.univ : Finset (Fin m)), μ k = a
      := ⟨k, Arta.Almanac.FiniteSets.member_univ k, this⟩
    By Arta.Almanac.FiniteSets.member_image, a ∈ Finset.univ.image μ, as desired
      := (Arta.Almanac.FiniteSets.member_image (s := Finset.univ) (f := μ) (y := a)).mpr this

Theorem eigenvalue_product_independent
  Let T be a linear map from W to W.
  Let m, n ∈ ℕ.
  Let μ ∈ Fin m → ℂ.
  Let ν ∈ Fin n → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Suppose ν lists the distinct eigenvalues of T.
  Let f ∈ ℂ → ℂ.
  Then (∏ k, f (μ k)) = ∏ j, f (ν j).
Proof
  Define s = Finset.univ.image μ
  Define r = Finset.univ.image ν
  We claim that ∀ a : ℂ, a ∈ s ↔ a ∈ r
    Let a ∈ ℂ
    By eigenvalue_image_membership, a ∈ s ↔ a is an eigenvalue of T
      := eigenvalue_image_membership ‹eigenvalues μ T› a
    By eigenvalue_image_membership, a ∈ r ↔ a is an eigenvalue of T
      := eigenvalue_image_membership ‹eigenvalues ν T› a
    Thus a ∈ s ↔ a ∈ r, as desired
      := ‹a ∈ s ↔ eigenvalue a T›.trans this.symm
  By Arta.Almanac.FiniteSums.finset_ext, s = r
    := Arta.Almanac.FiniteSums.finset_ext this
  By Arta.Almanac.FiniteSums.product_injective_image, (∏ k, f (μ k)) = ∏ a ∈ s, f a
    := (Arta.Almanac.FiniteSums.product_injective_image (S := Finset.univ) (g := f) ‹eigenvalues μ T›.1).symm
  Then (∏ k, f (μ k)) = ∏ a ∈ r, f a
    := by rw [← ‹s = r›]; exact this
  By Arta.Almanac.FiniteSums.product_injective_image, (∏ k, f (μ k)) = ∏ j, f (ν j), as desired
    := by rw [this]; exact Arta.Almanac.FiniteSums.product_injective_image (S := Finset.univ) (g := f) ‹eigenvalues ν T›.1

Definition 8.26 characteristicPolynomial (characteristic polynomial)
  Let T be a linear map from W to W.
  Define characteristicPolynomial T to be the unique p : ℂ → ℂ such that
    ((W is finite-dimensional) → ∀ m : ℕ, ∀ μ : Fin m → ℂ,
      (μ lists the distinct eigenvalues of T) →
      ∀ z : ℂ, p z = ∏ k, (z - μ k) ^ eigenvalueMultiplicity T (μ k)) ∧
    (¬ (W is finite-dimensional) → p = fun _ ↦ 0).
Proof of existence and uniqueness
  We consider the cases of W is finite-dimensional
  Case W is finite-dimensional
    By finite_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
      := finite_eigenvalue_list ‹IsFiniteDimensional W› T
    Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
      := this
    Define p = fun z : ℂ ↦ ∏ k, (z - μ k) ^ eigenvalueMultiplicity T (μ k)
    We claim that (W is finite-dimensional) → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
        ν lists the distinct eigenvalues of T → ∀ z : ℂ, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)
      Suppose W is finite-dimensional
      Let n ∈ ℕ
      Let ν ∈ Fin n → ℂ
      Suppose ν lists the distinct eigenvalues of T
      Let z ∈ ℂ
      Define f = fun a : ℂ ↦ (z - a) ^ eigenvalueMultiplicity T a
      By eigenvalue_product_independent, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k), as desired
        := eigenvalue_product_independent ‹eigenvalues μ T› ‹eigenvalues ν T› f
    We claim that ¬ (W is finite-dimensional) → p = (fun _ : ℂ ↦ 0)
      Suppose ¬ (W is finite-dimensional)
      Then p = (fun _ : ℂ ↦ 0), as desired
        := (this ‹IsFiniteDimensional W›).elim
    Take p
    Then (if W is finite-dimensional, then ∀ n : ℕ, ∀ ν : Fin n → ℂ,
      ν lists the distinct eigenvalues of T → ∀ z : ℂ, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)) ∧
      (if ¬ (W is finite-dimensional), then p = fun _ ↦ 0)
      := ⟨‹IsFiniteDimensional W → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
        eigenvalues ν T → ∀ z : ℂ, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)›, this⟩
    Let q ∈ ℂ → ℂ
      Suppose (W is finite-dimensional → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
        ν lists the distinct eigenvalues of T → ∀ z : ℂ, q z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)) ∧
        (¬ (W is finite-dimensional) → q = fun _ ↦ 0)
      We claim that ∀ z : ℂ, q z = p z
        Let z ∈ ℂ
        Then q z = p z, as desired
         := ‹(IsFiniteDimensional W → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
            eigenvalues ν T → ∀ z : ℂ, q z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)) ∧
            (¬ IsFiniteDimensional W → q = fun _ ↦ 0)›.1
            ‹IsFiniteDimensional W› m μ ‹eigenvalues μ T› z
      Then q = p, as desired
        := funext this
  Case ¬ (W is finite-dimensional)
    Define p = fun _ : ℂ ↦ (0 : ℂ)
    We claim that (W is finite-dimensional) → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
        ν lists the distinct eigenvalues of T → ∀ z : ℂ, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)
      Suppose W is finite-dimensional
      This is a contradiction
    Take p
    Then (if W is finite-dimensional, then ∀ n : ℕ, ∀ ν : Fin n → ℂ,
      ν lists the distinct eigenvalues of T → ∀ z : ℂ, p z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)) ∧
      (if ¬ (W is finite-dimensional), then p = fun _ ↦ 0)
      := ⟨this, fun _ ↦ rfl⟩
    Let q ∈ ℂ → ℂ
      Suppose (W is finite-dimensional → ∀ n : ℕ, ∀ ν : Fin n → ℂ,
        ν lists the distinct eigenvalues of T → ∀ z : ℂ, q z = ∏ k, (z - ν k) ^ eigenvalueMultiplicity T (ν k)) ∧
        (¬ (W is finite-dimensional) → q = fun _ ↦ 0)
      Then q = p, as desired
        := this.2 ‹¬ IsFiniteDimensional W›

end CharacteristicPolynomials

section ComplexMultiplicities

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem generalized_dimension_power
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Let k ∈ Fin m.
  Let v ∈ W.
  Suppose v ∈ G(μ k, T).
  Then ((T - μ k • I (F := ℂ) (V := W)) ^ (eigenvalueMultiplicity T (μ k))) v = 0.
Proof
  Define U = G(μ k, T)
  Define A = T - μ k • I (F := ℂ) (V := W)
  Define S = generalizedRestriction T (μ k)
  By generalizedEigenspace_subspace, U is a subspace of W
    := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T (μ k)
  By generalizedEigenspace_shift_invariant, U is invariant under A
    := generalizedEigenspace_shift_invariant ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T (μ k)
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional W› ‹Subspace U›
  By PowerSubspaces.subspace_type_finite, (Set.univ : Set U) is finite-dimensional
    := PowerSubspaces.subspace_type_finite (U := U) ‹Subspace U› ‹IsFiniteDimensional U›
  We have (μ k) is an eigenvalue of T
    := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
  Choose w ∈ W such that w ≠ 0 ∧ T w = μ k • w
    := this
  By eigenspace_subset_generalized, w ∈ U
    := eigenspace_subset_generalized ‹IsFiniteDimensional W›
      ‹W ≠ {0}› (μ k) T ‹w ≠ 0 ∧ T w = μ k • w›.2
  We claim that U ≠ {0}
    Suppose U = {0}
    Then w ∈ ({0} : Set W)
      := by rw [← this]; exact ‹w ∈ U›
    Hence w = 0
      := this
    This is a contradiction
  By PowerSubspaces.subspace_type_nonzero, (Set.univ : Set U) ≠ {0}
    := PowerSubspaces.subspace_type_nonzero (U := U) ‹Subspace U› ‹U ≠ {0}›
  By 8.22, S is nilpotent
    := (generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›).2.1 k
  By 8.16 and PowerSubspaces.subspace_type_dimension, S ^ (dim U) = 0
    := by
      rw [← PowerSubspaces.subspace_type_dimension (U := U) ‹Subspace U› ‹IsFiniteDimensional U›]
      exact nilpotent_pow_dim ‹IsFiniteDimensional (Set.univ : Set U)›
        ‹(Set.univ : Set U) ≠ {0}› this
  Define u = (⟨v, ‹v ∈ G(μ k, T)›⟩ : U)
  By map_zero_apply, (S ^ (dim U)) u = 0
    := by rw [‹S ^ (dim U) = 0›, map_zero_apply]
  Then ((S ^ (dim U)) u : W) = 0
    := congrArg Subtype.val this
  By power_restriction, (A ^ (dim U)) v = 0, as desired
    := by rw [← this]; exact (power_restriction ‹Subspace U› ‹invariant_subspace U A› (dim U) u).symm

Theorem 8.28 characteristicPolynomial_degree_zeros (degree and zeros of characteristic polynomial)
  Let T be a linear map from W to W.
  Then the following hold:
    (a) (characteristicPolynomial T) has degree (dim W);
    (b) ∀ μ : ℂ, characteristicPolynomial T μ = 0 ↔ μ is an eigenvalue of T.
Proof
  By finite_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
    := finite_eigenvalue_list ‹IsFiniteDimensional W› T
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
    := this
  Define d = fun k : Fin m ↦ eigenvalueMultiplicity T (μ k)
  Define p = fun z : ℂ ↦ ∏ k, (z - μ k) ^ d k
  By 8.26, ∀ z : ℂ, characteristicPolynomial T z = ∏ k, (z - μ k) ^ d k
    := (characteristicPolynomial_spec T).1 ‹IsFiniteDimensional W› m μ ‹eigenvalues μ T›
  Then characteristicPolynomial T = p
    := funext this
  We claim that ∀ k, (fun z : ℂ ↦ (z - μ k) ^ d k) has degree (d k)
    Let k ∈ Fin m
    By linear_factor_degree, (fun z : ℂ ↦ z - μ k) has degree 1
      := linear_factor_degree (μ k)
    By this and power_degree,
        (fun z : ℂ ↦ (z - μ k) ^ d k) has degree (1 ⋅ d k)
      := power_degree this (d k)
    Then (fun z : ℂ ↦ (z - μ k) ^ d k) has degree (d k), as desired
      := by rw [Nat.one_mul] at this; exact this
  By indexed_product_degree,
      p has degree (∑ k, d k)
    := indexed_product_degree m (fun k z ↦ (z - μ k) ^ d k) d this
  By 8.25, (∑ k, d k) = dim W
    := sum_multiplicities ‹IsFiniteDimensional W› ‹W ≠ {0}› ‹eigenvalues μ T›
  Then (characteristicPolynomial T) has degree (dim W)
    := by rw [‹characteristicPolynomial T = p›, ← this]; exact
      ‹HasDegree p (∑ k, d k)›
  We claim that ∀ a : ℂ, characteristicPolynomial T a = 0 ↔ a is an eigenvalue of T
    Let a ∈ ℂ
    First suppose characteristicPolynomial T a = 0
      Then (∏ k, (a - μ k) ^ d k) = 0
        := by rw [← ‹∀ z : ℂ, characteristicPolynomial T z = ∏ k, (z - μ k) ^ d k› a]; exact this
      By Arta.Almanac.FiniteSums.product_zero_iff, choose k ∈ Fin m such that (a - μ k) ^ d k = 0
        := (Arta.Almanac.FiniteSums.product_zero_iff (fun k : Fin m ↦ (a - μ k) ^ d k)).mp this
      By Arta.Almanac.RealOrComplex.zero_of_power_zero, a - μ k = 0
        := Arta.Almanac.RealOrComplex.zero_of_power_zero this
      By scalar_difference_zero, a = μ k
        := scalar_difference_zero this
      Then a is an eigenvalue of T, as desired
        := by rw [this]; exact (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
    Conversely, suppose a is an eigenvalue of T
      Choose k ∈ Fin m such that μ k = a
        := (‹eigenvalues μ T›.2 a).mp this
      We have (μ k) is an eigenvalue of T
        := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
      By generalizedEigenspace_dimension_positive, 0 < d k
        := generalizedEigenspace_dimension_positive ‹IsFiniteDimensional W›
          ‹W ≠ {0}› this
      We have a - μ k = 0
        := by rw [‹μ k = a›]; ring
      By scalar_zero_power, (a - μ k) ^ d k = 0
        := by rw [this]; exact scalar_zero_power ‹0 < d k›
      By Arta.Almanac.FiniteSums.product_zero_iff, (∏ k, (a - μ k) ^ d k) = 0
        := (Arta.Almanac.FiniteSums.product_zero_iff (fun k : Fin m ↦ (a - μ k) ^ d k)).mpr ⟨k, this⟩
      Then characteristicPolynomial T a = 0, as desired
        := by rw [‹∀ z : ℂ, characteristicPolynomial T z = ∏ k, (z - μ k) ^ d k› a]; exact this
  Then (characteristicPolynomial T) has degree (dim W) ∧
    ∀ a : ℂ, characteristicPolynomial T a = 0 ↔ a is an eigenvalue of T
    := ⟨‹HasDegree (characteristicPolynomial T) (dim W)›, this⟩

@[junk_condition]
Theorem characteristic_polynomial
  Let T be a linear map from W to W.
  Let q : ℂ → ℂ.
  Suppose q = characteristicPolynomial T.
  Then q is a polynomial.
Proof
  By 8.28, (characteristicPolynomial T) has degree (dim W)
    := (characteristicPolynomial_degree_zeros ‹IsFiniteDimensional W› ‹W ≠ {0}› T).1
  By hasDegree_polynomial, (characteristicPolynomial T) is a polynomial
    := hasDegree_polynomial this
  Then q is a polynomial, as desired
    := by rw [‹q = characteristicPolynomial T›]; exact this

Theorem 8.29 cayley_hamilton (Cayley–Hamilton theorem)
  Let T be a linear map from W to W.
  Let q : ℂ → ℂ.
  Suppose q = characteristicPolynomial T.
  Then q(T) = 0.
Proof
  By characteristic_polynomial, q is a polynomial
    := characteristic_polynomial ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹q = characteristicPolynomial T›
  By finite_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
    := finite_eigenvalue_list ‹IsFiniteDimensional W› T
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
    := this
  By 5.19, choose a ∈ ℂ such that a is an eigenvalue of T
    := exists_eigenvalue ‹IsFiniteDimensional W› ‹W ≠ {0}› T
  We have ∃ k, μ k = a
    := (‹eigenvalues μ T›.2 a).mp this
  By Arta.Almanac.FiniteSets.positive_of_index_exists, 0 < m
    := Arta.Almanac.FiniteSets.positive_of_index_exists this
  Choose r ∈ ℕ such that m = r + 1
    := ⟨m - 1, by omega⟩
  Substituting r + 1 for m
  Define d = fun k : Fin (r + 1) ↦ eigenvalueMultiplicity T (μ k)
  Define U = fun k : Fin (r + 1) ↦ G(μ k, T)
  By 8.26, ∀ z : ℂ, q z = ∏ k, (z - μ k) ^ d k
    := by rw [‹q = characteristicPolynomial T›]; exact
      (characteristicPolynomial_spec T).1 ‹IsFiniteDimensional W› (r + 1) μ ‹eigenvalues μ T›
  We claim that ∀ k, ∀ v ∈ G(μ k, T), q(T) v = 0
    Let k ∈ Fin (r + 1)
    Let v ∈ W
    Suppose v ∈ G(μ k, T)
    Define p = fun z : ℂ ↦ (z - μ k) ^ d k
    Define s = fun z : ℂ ↦ ∏ i : Fin r, (z - μ (k.succAbove i)) ^ d (k.succAbove i)
    By linear_factor_polynomial, (fun z : ℂ ↦ z - μ k) is a polynomial
      := linear_factor_polynomial (μ k)
    By this and ShiftPolynomials.power_polynomial, p is a polynomial
      := ShiftPolynomials.power_polynomial this (d k)
    We claim that ∀ i : Fin r, (fun z : ℂ ↦ (z - μ (k.succAbove i)) ^ d (k.succAbove i)) has degree (d (k.succAbove i))
      Let i ∈ Fin r
      By linear_factor_degree, (fun z : ℂ ↦ z - μ (k.succAbove i)) has degree 1
        := linear_factor_degree (μ (k.succAbove i))
      By this and power_degree,
          (fun z : ℂ ↦ (z - μ (k.succAbove i)) ^ d (k.succAbove i)) has degree (1 ⋅ d (k.succAbove i))
        := power_degree this (d (k.succAbove i))
      Then (fun z : ℂ ↦ (z - μ (k.succAbove i)) ^ d (k.succAbove i)) has degree (d (k.succAbove i)), as desired
        := by rw [Nat.one_mul] at this; exact this
    Define degrees = fun i : Fin r ↦ d (k.succAbove i)
    Define factors = fun i ↦ fun z : ℂ ↦ (z - μ (k.succAbove i)) ^ degrees i
    By indexed_product_degree, s has degree (∑ i : Fin r, d (k.succAbove i))
      := indexed_product_degree r
        factors degrees this
    Choose c ∈ Fin ((∑ i : Fin r, d (k.succAbove i)) + 1) → ℂ such that
        c (Fin.last (∑ i : Fin r, d (k.succAbove i))) ≠ 0 ∧
        ∀ z : ℂ, s z = ∑ i, c i ⋅ z ^ i.val
      := this
    Define degree = ∑ i : Fin r, d (k.succAbove i)
    Then s is a polynomial
      := ⟨degree, c, this.2⟩
    We claim that ∀ z : ℂ, q z = (p ⋅ s) z
      Let z ∈ ℂ
      By Arta.Almanac.FiniteSums.product_remove_index, q z = (p ⋅ s) z, as desired
        := by rw [‹∀ z : ℂ, q z = ∏ k, (z - μ k) ^ d k› z]; exact Arta.Almanac.FiniteSums.product_remove_index (fun i : Fin (r + 1) ↦ (z - μ i) ^ d i) k
    Then q = p ⋅ s
      := funext this
    By polynomial_product_polynomial, (p ⋅ s) is a polynomial
      := polynomial_product_polynomial ‹PolynomialFunction p› ‹PolynomialFunction s›
    We have q(T) = (p ⋅ s)(T) using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction q› this ‹q = p ⋅ s›
    By 5.17, q(T) = ((s)(T)) ⋅ (p(T))
      := by
        rw [this, (polyApply_mul T ‹PolynomialFunction p› ‹PolynomialFunction s›).1]
        exact (polyApply_mul T ‹PolynomialFunction p› ‹PolynomialFunction s›).2
    By generalized_dimension_power, ((T - μ k • I (F := ℂ) (V := W)) ^ (d k)) v = 0
      := generalized_dimension_power ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹eigenvalues μ T› ‹v ∈ G(μ k, T)›
    By ShiftPolynomials.shifted_power_apply, p(T) v = 0
      := by
        rw (transparency := .default) [ShiftPolynomials.shifted_power_apply (F := ℂ)]
        exact this
    By operator_composition_apply and linear_map_zero, q(T) v = 0, as desired
      := by rw [‹q(T) = ((s)(T)) ⋅ (p(T))›,
        operator_composition_apply, this, linear_map_zero]
  By 8.22, sum_space U = Set.univ
    := (generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›).2.2.1
  We claim that ∀ v : W, q(T) v = (0 : LinearMap (F := ℂ) W W) v
    Let v ∈ W
    Then v ∈ sum_space U
      := by rw [‹sum_space U = Set.univ›]; exact True.intro
    Choose u ∈ Fin (r + 1) → W such that (∀ k, u k ∈ G(μ k, T)) ∧ v = ∑ k, u k
      := this
    By linear_map_zero, q(T) 0 = 0
      := linear_map_zero (q(T))
    By LinearMap.additivity, ∀ x y : W, q(T) (x + y) = q(T) x + q(T) y
      := LinearMap.additivity (q(T))
    By Arta.Almanac.FiniteSums.sum_map,
        q(T) v = ∑ k : Fin (r + 1), q(T) (u k)
      := by
        rw [‹(∀ k, u k ∈ G(μ k, T)) ∧ v = ∑ k, u k›.2]
        exact Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun x : W ↦ q(T) x) u
          ‹q(T) 0 = 0› this
    We claim that ∀ k, q(T) (u k) = 0
      Let k ∈ Fin (r + 1)
      We have u k ∈ G(μ k, T)
        := ‹(∀ k, u k ∈ G(μ k, T)) ∧ v = ∑ k, u k›.1 k
      Then q(T) (u k) = 0, as desired
        := ‹∀ k, ∀ v ∈ G(μ k, T), q(T) v = 0› k (u k) this
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero,
        (∑ k : Fin (r + 1), q(T) (u k)) = 0
      := by rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)]; exact Arta.Almanac.FiniteSums.sum_zero Finset.univ
    By map_zero_apply, q(T) v = (0 : LinearMap (F := ℂ) W W) v, as desired
      := by rw [map_zero_apply v, ‹q(T) v = ∑ k : Fin (r + 1), q(T) (u k)›]; exact this
  By linear_map_ext, q(T) = 0, as desired
    := linear_map_ext this

Theorem 8.30 characteristicPolynomial_multiple (characteristic polynomial is a multiple of minimal polynomial)
  Let T be a linear map from W to W.
  Then ∃ s : ℂ → ℂ, s is a polynomial ∧
    ∀ z : ℂ, characteristicPolynomial T z = minimalPolynomial T z ⋅ s z.
Proof
  Define n = dim W
  By 8.28, (characteristicPolynomial T) has degree n
    := (characteristicPolynomial_degree_zeros ‹IsFiniteDimensional W›
      ‹W ≠ {0}› T).1
  Choose a ∈ Fin (n + 1) → ℂ such that a (Fin.last n) ≠ 0 ∧
      ∀ z : ℂ, characteristicPolynomial T z = ∑ k, a k ⋅ z ^ k.val
    := this
  Then (characteristicPolynomial T) is a polynomial
    := ⟨n, a, this.2⟩
  By 8.29, (characteristicPolynomial T)(T) = 0
    := cayley_hamilton ‹IsFiniteDimensional W› ‹W ≠ {0}› rfl
  By 5.29, ∃ s : ℂ → ℂ, s is a polynomial ∧
      ∀ z : ℂ, characteristicPolynomial T z = minimalPolynomial T z ⋅ s z, as desired
    := (polyApply_eq_zero_iff ‹IsFiniteDimensional W› T
      ‹PolynomialFunction (characteristicPolynomial T)›).mp this

Theorem 8.31 multiplicity_diagonal (multiplicity of an eigenvalue equals number of times on diagonal)
  Let T be a linear map from W to W.
  Let n ∈ ℕ and v : Fin n → W.
  Suppose v is a basis of W.
  Suppose (ℳ(T, v)) is upper triangular.
  Then ∀ μ : ℂ, μ is an eigenvalue of T →
    (Finset.univ.filter (fun k ↦ ℳ(T, v) k k = μ)).card = eigenvalueMultiplicity T μ.
Proof
  Define D = fun a : ℂ ↦ (Finset.univ.filter (fun k ↦ ℳ(T, v) k k = a)).card
  We claim that ∀ a : ℂ, a is an eigenvalue of T → eigenvalueMultiplicity T a ≤ D a
    Let a ∈ ℂ
    Suppose a is an eigenvalue of T
    Define S = T - a • I (F := ℂ) (V := W)
    Define N = dim W
    By TriangularMatrices.shift_matrix, ∀ i j, ℳ(S, v) i j = ℳ(T, v) i j - if i = j then a else 0, and call this shift_formula
      := TriangularMatrices.shift_matrix (T := T) (a := a) ‹IsBasis v Set.univ›
    We claim that (ℳ(S, v)) is upper triangular
      Let i, j ∈ Fin n
      Suppose j < i
      We have i ≠ j
        := by omega
      By shift_formula, ℳ(S, v) i j = 0, as desired
        := by
          rw [shift_formula, ite_eq_right this, ‹upper_triangular_matrix ℳ(T, v)› i j ‹j < i›]
          exact (difference_zero (F := ℂ) _ _).mpr rfl
    By TriangularMatrices.power_triangular, (ℳ(S ^ N, v)) is upper triangular ∧
        ∀ k, ℳ(S ^ N, v) k k = ℳ(S, v) k k ^ N
      := TriangularMatrices.power_triangular ‹IsBasis v Set.univ› this N
    Define Z = Finset.univ.filter (fun k ↦ ℳ(S ^ N, v) k k = 0)
    By TriangularMatrices.nullity_bound, dim (null (S ^ N)) ≤ Z.card
      := TriangularMatrices.nullity_bound ‹IsFiniteDimensional W›
        ‹IsBasis v Set.univ› this.1
    By dimension_positive, 0 < N
      := dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
    We claim that ∀ k, ℳ(S ^ N, v) k k = 0 ↔ ℳ(T, v) k k = a
      Let k ∈ Fin n
      By shift_formula, ℳ(S ^ N, v) k k = (ℳ(T, v) k k - a) ^ N
        := by rw [‹upper_triangular_matrix ℳ(S ^ N, v) ∧ ∀ k, ℳ(S ^ N, v) k k = ℳ(S, v) k k ^ N›.2,
          shift_formula, ite_eq_left rfl]
      First suppose ℳ(S ^ N, v) k k = 0
        Then (ℳ(T, v) k k - a) ^ N = 0
         := ‹ℳ(S ^ N, v) k k = (ℳ(T, v) k k - a) ^ N›.symm.trans this
        By zero_of_power_zero, ℳ(T, v) k k - a = 0
         := zero_of_power_zero this
        By scalar_difference_zero, ℳ(T, v) k k = a, as desired
         := scalar_difference_zero this
      Conversely, suppose ℳ(T, v) k k = a
        We have ℳ(T, v) k k - a = 0
         := by rw [this]; ring
        By scalar_zero_power, ℳ(S ^ N, v) k k = 0, as desired
         := by rw [‹ℳ(S ^ N, v) k k = (ℳ(T, v) k k - a) ^ N›, this]; exact scalar_zero_power ‹0 < N›
    By Arta.Almanac.FiniteSets.filter_ext,
        Finset.univ.filter (fun k ↦ ℳ(S ^ N, v) k k = 0) =
        Finset.univ.filter (fun k ↦ ℳ(T, v) k k = a)
      := Arta.Almanac.FiniteSets.filter_ext (fun k _ ↦ this k)
    Then dim (null (S ^ N)) ≤ D a
      := by
        simp only [D]
        rw [← this]
        exact ‹dim (null (S ^ N)) ≤ Z.card›
    By eigenvalueMultiplicity_eq_null, eigenvalueMultiplicity T a ≤ D a, as desired
      := by rw [eigenvalueMultiplicity_eq_null ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹eigenvalue a T›]; exact this
  By finite_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
    := finite_eigenvalue_list ‹IsFiniteDimensional W› T
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
    := this
  We claim that ∀ k : Fin n, ∃ j, μ j = ℳ(T, v) k k
    Let k ∈ Fin n
    By 5.41, (ℳ(T, v) k k) is an eigenvalue of T
      := (eigenvalues_upper_triangular ‹IsBasis v Set.univ› ‹upper_triangular_matrix ℳ(T, v)› (ℳ(T, v) k k)).mpr ⟨k, rfl⟩
    Then ∃ j, μ j = ℳ(T, v) k k, as desired
      := (‹eigenvalues μ T›.2 (ℳ(T, v) k k)).mp this
  By Arta.Almanac.FiniteSums.sum_counts_of_injective_list, (∑ j, D (μ j)) = n
    := Arta.Almanac.FiniteSums.sum_counts_of_injective_list ‹eigenvalues μ T›.1 this
  By 8.25 and dim_eq_length, (∑ j, eigenvalueMultiplicity T (μ j)) = n
    := by rw [sum_multiplicities ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›]; exact dim_eq_length ‹IsBasis v Set.univ›
  Then (∑ j, eigenvalueMultiplicity T (μ j)) = ∑ j, D (μ j)
    := this.trans ‹(∑ j, D (μ j)) = n›.symm
  We claim that ∀ j, eigenvalueMultiplicity T (μ j) ≤ D (μ j)
    Let j ∈ Fin m
    We have (μ j) is an eigenvalue of T
      := (‹eigenvalues μ T›.2 (μ j)).mpr ⟨j, rfl⟩
    Then eigenvalueMultiplicity T (μ j) ≤ D (μ j), as desired
      := ‹∀ a : ℂ, eigenvalue a T → eigenvalueMultiplicity T a ≤ D a› (μ j) this
  By Arta.Almanac.FiniteSums.equal_of_sum_equal_of_le, ∀ j, eigenvalueMultiplicity T (μ j) = D (μ j)
    := Arta.Almanac.FiniteSums.equal_of_sum_equal_of_le this
      ‹(∑ j, eigenvalueMultiplicity T (μ j)) = ∑ j, D (μ j)›
  Let a ∈ ℂ
  Suppose a is an eigenvalue of T
  Choose j ∈ Fin m such that μ j = a
    := (‹eigenvalues μ T›.2 a).mp this
  Then D a = eigenvalueMultiplicity T a, as desired
    := by rw [← this]; exact (‹∀ j, eigenvalueMultiplicity T (μ j) = D (μ j)› j).symm

end ComplexMultiplicities

Definition blockOffset (8.35 position of a diagonal block)
  Let m ∈ ℕ and d : Fin m → ℕ and k : Fin m.
  Define blockOffset d k = ∑ j ∈ Finset.univ.filter (fun j ↦ j < k), d j.

Definition 8.35 HasDiagonalBlocks (block diagonal matrix)
  Let n, m ∈ ℕ and A : Fin n → Fin n → F and d : Fin m → ℕ.
  Let B : (k : Fin m) → Fin (d k) → Fin (d k) → F.
  A has diagonal blocks B of sizes d iff
    n = ∑ k, d k ∧ (∀ k, 0 < d k) ∧
    ∀ i j, A i j = ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
      if i.val = blockOffset d k + r.val ∧ j.val = blockOffset d k + s.val
      then B k r s else 0.

Definition BlockDiagonal (8.35 block diagonal matrices)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  A is block diagonal iff ∃ m : ℕ, ∃ d : Fin m → ℕ,
    ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → F,
      A has diagonal blocks B of sizes d.

section ComplexBlocks

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem direct_sum_basis
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let U ∈ Fin m → Set W.
  Let b ∈ (k : Fin m) → Fin (d k) → W.
  Suppose ∀ k, (U k) is a subspace of W.
  Suppose ∀ k, (b k) is a basis of (U k).
  Suppose U is a direct sum.
  Suppose dim W = ∑ k, d k.
  Then (Arta.Almanac.FiniteSums.concat b) is a basis of W.
Proof
  Define v = Arta.Almanac.FiniteSums.concat b
  We claim that v is linearly independent
    Let a ∈ Fin (∑ k, d k) → ℂ
    Suppose (∑ i, a i • v i) = 0
    Define u = fun k : Fin m ↦ ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j
    We claim that ∀ k, u k ∈ U k
      Let k ∈ Fin m
      We have (b k) is a basis of (U k)
        := ‹∀ k, IsBasis (b k) (U k)› k
      We have (U k) is a subspace of W
        := ‹∀ k, Subspace (U k)› k
      We claim that ∀ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ U k
        Let j ∈ Fin (d k)
        By basis_vectors_mem, b k j ∈ U k
         := basis_vectors_mem ‹IsBasis (b k) (U k)› j
        Then a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ U k, as desired
         := (‹∀ k, Subspace (U k)› k).2.1 _ _ this
      By subspace_sum, u k ∈ U k, as desired
        := subspace_sum ‹Subspace (U k)› this
    By Arta.Almanac.FiniteSums.sum_concat_smul, (∑ k, u k) = 0
      := by rw [← ‹(∑ i, a i • v i) = 0›]; exact (Arta.Almanac.FiniteSums.sum_concat_smul b a).symm
    By 1.45, ∀ k, u k = 0
      := (direct_sum_iff ‹∀ k, Subspace (U k)›).mp ‹direct_sum U› u ‹∀ k, u k ∈ U k› this
    Let i ∈ Fin (∑ k, d k)
    Define k = (finSigmaFinEquiv.symm i).1
    Define j = (finSigmaFinEquiv.symm i).2
    We have u k = 0
      := ‹∀ k, u k = 0› k
    We have a (finSigmaFinEquiv ⟨k, j⟩) = 0
      := (‹∀ k, IsBasis (b k) (U k)› k).1 _ this j
    By Arta.Almanac.FiniteSets.apply_inverse, a i = 0, as desired
      := by rw [Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv i] at this; exact this
  By isBasis_of_linIndep, v is a basis of W, as desired
    := isBasis_of_linIndep ‹IsFiniteDimensional W›
      ‹dim W = ∑ k, d k›.symm this

Theorem matrix_of_blocks
  Let T be a linear map from W to W.
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let b ∈ (k : Fin m) → Fin (d k) → W.
  Let B ∈ (k : Fin m) → Fin (d k) → Fin (d k) → ℂ.
  Suppose (Arta.Almanac.FiniteSums.concat b) is a basis of W.
  Suppose ∀ k, 0 < d k.
  Suppose ∀ k s, T (b k s) = ∑ r, B k r s • b k r.
  Then (ℳ(T, Arta.Almanac.FiniteSums.concat b)) has diagonal blocks B of sizes d.
Proof
  Define v = Arta.Almanac.FiniteSums.concat b
  Define A = fun i j : Fin (∑ k, d k) ↦ ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
    if i = finSigmaFinEquiv ⟨k, r⟩ ∧ j = finSigmaFinEquiv ⟨k, s⟩ then B k r s else 0
  We claim that ∀ k s, T (v (finSigmaFinEquiv ⟨k, s⟩)) = ∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i
    Let k ∈ Fin m
    Let s ∈ Fin (d k)
    Define column = fun i : Fin (∑ k, d k) ↦ ∑ r : Fin (d k), if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0
    By Arta.Almanac.FiniteSums.block_column, ∀ i, A i (finSigmaFinEquiv ⟨k, s⟩) =
        column i
      := Arta.Almanac.FiniteSums.block_column (B := B) (s := s)
    We claim that ∀ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i =
        column i • v i
      Let i ∈ Fin (∑ k, d k)
      Then A i (finSigmaFinEquiv ⟨k, s⟩) • v i =
          column i • v i, as desired
        := by rw [‹∀ i, A i (finSigmaFinEquiv ⟨k, s⟩) = column i› i]
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) =
        ∑ i, column i • v i
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    Define embedding = fun r : Fin (d k) ↦ finSigmaFinEquiv ⟨k, r⟩
    Define coefficients = fun r : Fin (d k) ↦ B k r s
    Define action = fun i : Fin (∑ k, d k) ↦ fun c : ℂ ↦ c • v i
    We claim that ∀ i, action i 0 = 0
      Let i ∈ Fin (∑ k, d k)
      By zero_smul, action i 0 = 0, as desired
        := zero_smul (v i)
    We claim that ∀ i a c, action i (a + c) = action i a + action i c
      Let i ∈ Fin (∑ k, d k)
      Let a, c ∈ ℂ
      By VectorSpace.distributivity_over_scalars, action i (a + c) = action i a + action i c, as desired
        := VectorSpace.distributivity_over_scalars a c (v i)
    By Arta.Almanac.FiniteSums.sum_inserted_terms,
        (∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩)
      := by rw [‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ i, column i • v i›]; exact Arta.Almanac.FiniteSums.sum_inserted_terms (e := embedding) (b := coefficients) (h := action) ‹∀ i, action i 0 = 0› this
    We claim that ∀ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩) = B k r s • b k r
      Let r ∈ Fin (d k)
      By Arta.Almanac.FiniteSums.concat_at, v (finSigmaFinEquiv ⟨k, r⟩) = b k r
        := Arta.Almanac.FiniteSums.concat_at b r
      Then B k r s • v (finSigmaFinEquiv ⟨k, r⟩) = B k r s • b k r, as desired
        := congrArg (fun w : W ↦ B k r s • w) this
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • b k r
      := by rw [‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩)›]; exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    By Arta.Almanac.FiniteSums.concat_at, v (finSigmaFinEquiv ⟨k, s⟩) = b k s
      := Arta.Almanac.FiniteSums.concat_at b s
    Then T (v (finSigmaFinEquiv ⟨k, s⟩)) = ∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i, as desired
      := by rw [this, ‹∀ k s, T (b k s) = ∑ r, B k r s • b k r› k s]; exact ‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • b k r›.symm
  We claim that ∀ j, T (v j) = ∑ i, A i j • v i
    Let j ∈ Fin (∑ k, d k)
    Define k = (finSigmaFinEquiv.symm j).1
    Define s = (finSigmaFinEquiv.symm j).2
    We have T (v (finSigmaFinEquiv ⟨k, s⟩)) = ∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i
      := ‹∀ k s, T (v (finSigmaFinEquiv ⟨k, s⟩)) = ∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i› k s
    By Arta.Almanac.FiniteSets.apply_inverse, T (v j) = ∑ i, A i j • v i, as desired
      := by rw [Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv j] at this; exact this
  By matrixOf_characterization, A = ℳ(T, v)
    := matrixOf_characterization ‹IsBasis (Arta.Almanac.FiniteSums.concat b) Set.univ›
      ‹IsBasis (Arta.Almanac.FiniteSums.concat b) Set.univ› this
  We claim that ∀ i : Fin (∑ k, d k), ∀ k : Fin m, ∀ r : Fin (d k), i.val = blockOffset d k + r.val ↔ i = finSigmaFinEquiv ⟨k, r⟩
    Let i ∈ Fin (∑ k, d k)
    Let k ∈ Fin m
    Let r ∈ Fin (d k)
    By Arta.Almanac.FiniteSums.block_index_value,
        (finSigmaFinEquiv ⟨k, r⟩).val = blockOffset d k + r.val
      := Arta.Almanac.FiniteSums.block_index_value r
    Then i.val = blockOffset d k + r.val ↔ i = finSigmaFinEquiv ⟨k, r⟩, as desired
      := by rw [← this]; exact Fin.ext_iff.symm
  We claim that ∀ i j, ℳ(T, v) i j = ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
      if i.val = blockOffset d k + r.val ∧ j.val = blockOffset d k + s.val then B k r s else 0
    Let i, j ∈ Fin (∑ k, d k)
    Define f = fun k : Fin m ↦ fun r s : Fin (d k) ↦
      if i = finSigmaFinEquiv ⟨k, r⟩ ∧ j = finSigmaFinEquiv ⟨k, s⟩ then B k r s else 0
    Define g = fun k : Fin m ↦ fun r s : Fin (d k) ↦
      if i.val = blockOffset d k + r.val ∧ j.val = blockOffset d k + s.val then B k r s else 0
    We claim that ∀ k r s, f k r s = g k r s
      Let k ∈ Fin m
      Let r, s ∈ Fin (d k)
      Then f k r s = g k r s, as desired
        := by simp only [f, g, ‹∀ i : Fin (∑ k, d k), ∀ k : Fin m, ∀ r : Fin (d k), i.val = blockOffset d k + r.val ↔ i = finSigmaFinEquiv ⟨k, r⟩›]
    We claim that ∀ k r, (∑ s, f k r s) = ∑ s, g k r s
      Let k ∈ Fin m
      Let r ∈ Fin (d k)
      By Arta.Almanac.FiniteSums.sum_equal, (∑ s, f k r s) = ∑ s, g k r s, as desired
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun s _ ↦ ‹∀ k r s, f k r s = g k r s› k r s)
    We claim that ∀ k, (∑ r, ∑ s, f k r s) = ∑ r, ∑ s, g k r s
      Let k ∈ Fin m
      By Arta.Almanac.FiniteSums.sum_equal, (∑ r, ∑ s, f k r s) = ∑ r, ∑ s, g k r s, as desired
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ ‹∀ k r, (∑ s, f k r s) = ∑ s, g k r s› k r)
    By Arta.Almanac.FiniteSums.sum_equal, (∑ k, ∑ r, ∑ s, f k r s) = ∑ k, ∑ r, ∑ s, g k r s
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    Then ℳ(T, v) i j = ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i.val = blockOffset d k + r.val ∧ j.val = blockOffset d k + s.val then B k r s else 0, as desired
      := by rw [← ‹A = ℳ(T, v)›]; exact this
  Then (ℳ(T, v)) has diagonal blocks B of sizes d
    := ⟨rfl, ‹∀ k, 0 < d k›, this⟩

Theorem generalized_eigenspace_nilpotent_bases
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ.
  Suppose μ lists the distinct eigenvalues of T.
  Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k).
  By generalizedEigenspace_subspace, ∀ k, G(μ k, T) is a subspace of W.
    := fun k ↦ generalizedEigenspace_subspace ‹IsFiniteDimensional W› ‹W ≠ {0}› T (μ k)
  Then ∀ k, ∃ u : Fin (d k) → G(μ k, T),
    IsBasis (F := ℂ) u (Set.univ : Set G(μ k, T)) ∧
      ∀ i j, j ≤ i → ℳ(generalizedRestriction T (μ k), u) i j = 0.
Proof
  Define U = fun k : Fin m ↦ G(μ k, T)
  We claim that ∀ k, (U k) is a subspace of W
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W, as desired
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  Let k ∈ Fin m
  We have (U k) is a subspace of W
    := ‹∀ k, Subspace (U k)› k
  By 2.25, (U k) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional W› this
  By PowerSubspaces.subspace_type_finite, (Set.univ : Set (U k)) is finite-dimensional
    := PowerSubspaces.subspace_type_finite (U := U k) ‹Subspace (U k)› ‹IsFiniteDimensional (U k)›
  We have (μ k) is an eigenvalue of T
    := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
  Choose w ∈ W such that w ≠ 0 ∧ T w = μ k • w
    := this
  By eigenspace_subset_generalized, w ∈ U k
    := eigenspace_subset_generalized ‹IsFiniteDimensional W›
      ‹W ≠ {0}› (μ k) T ‹w ≠ 0 ∧ T w = μ k • w›.2
  We claim that U k ≠ {0}
    Suppose U k = {0}
    Then w ∈ ({0} : Set W)
      := by rw [← this]; exact ‹w ∈ U k›
    Hence w = 0
      := this
    This is a contradiction
  By PowerSubspaces.subspace_type_nonzero, (Set.univ : Set (U k)) ≠ {0}
    := PowerSubspaces.subspace_type_nonzero (U := U k) ‹Subspace (U k)› ‹U k ≠ {0}›
  Define S = generalizedRestriction T (μ k)
  By 8.22, S is nilpotent
    := (generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›).2.1 k
  Define P = fun r : ℕ ↦ ∃ u : Fin r → U k,
    u is a basis of (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0
  By 8.18, ∃ m : ℕ, 0 < m ∧ ∀ z : ℂ, minimalPolynomial S z = z ^ m
    := (nilpotent_conditions ‹IsFiniteDimensional (Set.univ : Set (U k))›
      ‹(Set.univ : Set (U k)) ≠ {0}› S).1.mp this
  By 8.18, choose r ∈ ℕ such that P r
    := (nilpotent_conditions ‹IsFiniteDimensional (Set.univ : Set (U k))›
      ‹(Set.univ : Set (U k)) ≠ {0}› S).2.1.mp this
  Choose w ∈ Fin r → U k such that w is a basis of (U k) ∧ ∀ i j, j ≤ i → ℳ(S, w) i j = 0
    := this
  By dim_eq_length and PowerSubspaces.subspace_type_dimension, r = dim (U k)
    := by rw [← PowerSubspaces.subspace_type_dimension (U := U k) ‹Subspace (U k)› ‹IsFiniteDimensional (U k)›]; exact (dim_eq_length ‹IsBasis w (U k) ∧ ∀ i j, j ≤ i → ℳ(S, w) i j = 0›.1).symm
  Then r = d k
    := by rw [‹∀ k, d k = eigenvalueMultiplicity T (μ k)› k]; exact this
  Then P (d k), as desired
    := by rw [← this]; exact ⟨w, ‹IsBasis w (U k) ∧ ∀ i j, j ≤ i → ℳ(S, w) i j = 0›⟩

Theorem generalized_eigenspace_triangular_blocks
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ.
  Suppose μ lists the distinct eigenvalues of T.
  Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k).
  Then ∀ k, ∃ b : Fin (d k) → W, ∃ B : Fin (d k) → Fin (d k) → ℂ,
      b is a basis of G(μ k, T) ∧ B is upper triangular ∧ (∀ j, B j j = μ k) ∧
      ∀ j, T (b j) = ∑ i, B i j • b i.
Proof
  Define U = fun k : Fin m ↦ G(μ k, T)
  We claim that ∀ k, (U k) is a subspace of W
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W, as desired
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  Let k ∈ Fin m
  We have (U k) is a subspace of W
    := ‹∀ k, Subspace (U k)› k
  Define S = generalizedRestriction T (μ k)
  By generalized_eigenspace_nilpotent_bases, choose u ∈ Fin (d k) → U k
      such that u is a basis of (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0
    := generalized_eigenspace_nilpotent_bases ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹eigenvalues μ T› ‹∀ k, d k = eigenvalueMultiplicity T (μ k)› k
  Define b = fun j : Fin (d k) ↦ (u j : W)
  Define A = ℳ(S, u)
  Define B = fun i j : Fin (d k) ↦ A i j + if i = j then μ k else 0
  By PowerSubspaces.subspace_type_basis_out, b is a basis of (U k)
    := PowerSubspaces.subspace_type_basis_out (U := U k) ‹Subspace (U k)›
      ‹IsBasis u (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0›.1
  We claim that B is upper triangular
    Let i, j ∈ Fin (d k)
    Suppose j < i
    We have i ≠ j
      := by omega
    Then B i j = 0, as desired
      := by simp only [B, A, ite_eq_right this, ‹IsBasis u (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0›.2 i j (by omega)]; ring
  We claim that ∀ j, B j j = μ k
    Let j ∈ Fin (d k)
    Then B j j = μ k, as desired
      := by simp only [B, A, ite_true, ‹IsBasis u (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0›.2 j j (by omega)]; ring
  We claim that ∀ j, T (b j) = ∑ i, B i j • b i
    Let j ∈ Fin (d k)
    By matrixOf_equation, S (u j) = ∑ i, A i j • u i
      := matrixOf_equation S ‹IsBasis u (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0›.1
        ‹IsBasis u (U k) ∧ ∀ i j, j ≤ i → ℳ(S, u) i j = 0›.1 j
    Applying Subtype.val to both sides of the equation above gives S (u j) = (∑ i, A i j • u i).val
      := this
    By PowerSubspaces.subspace_type_combination, S (u j) = ∑ i, A i j • b i
      := by rw [this]; exact PowerSubspaces.subspace_type_combination (U := U k) ‹Subspace (U k)› u (fun i ↦ A i j)
    By generalizedEigenspace_shift_invariant, (U k) is invariant under (T - μ k • I (F := ℂ) (V := W))
      := generalizedEigenspace_shift_invariant ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
    By restrictOp, S (u j) = (T - μ k • I (F := ℂ) (V := W)) (b j)
      := restrictOp_spec (T - μ k • I (F := ℂ) (V := W)) (U k)
        ‹Subspace (U k)› this (u j)
    By operator_shift_apply, T (b j) - μ k • b j = ∑ i, A i j • b i
      := by
        rw (transparency := .default) [← operator_shift_apply (F := ℂ), ← this]
        exact ‹S (u j) = ∑ i, A i j • b i›
    By vector_sub_add, T (b j) = (∑ i, A i j • b i) + μ k • b j
      := by rw [← this]; exact (vector_sub_add (T (b j)) (μ k • b j)).symm
    Define delta = fun i : Fin (d k) ↦ if i = j then μ k else 0
    We claim that ∀ i, (if i = j then μ k else 0) • b i = if i = j then μ k • b j else 0
      Let i ∈ Fin (d k)
      We consider the cases of i = j
      Case i = j
        Then μ k • b i = μ k • b j, as desired
          := by rw [this]
      Case i ≠ j
        By zero_smul, (0 : ℂ) • b i = 0, as desired
          := zero_smul (b i)
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single,
        (∑ i, delta i • b i) = μ k • b j
      := by rw [← Arta.Almanac.FiniteSums.sum_single j (μ k • b j)]; exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By combination_add, (∑ i, B i j • b i) = (∑ i, A i j • b i) + ∑ i, delta i • b i
      := combination_add b (fun i ↦ A i j) delta
    Then T (b j) = ∑ i, B i j • b i, as desired
      := by rw [this, ‹(∑ i, delta i • b i) = μ k • b j›]; exact ‹T (b j) = (∑ i, A i j • b i) + μ k • b j›
  Then ∃ b : Fin (d k) → W, ∃ B : Fin (d k) → Fin (d k) → ℂ,
      b is a basis of (U k) ∧ B is upper triangular ∧ (∀ j, B j j = μ k) ∧
      ∀ j, T (b j) = ∑ i, B i j • b i, as desired
    := ⟨b, B, ‹IsBasis b (U k)›, ‹upper_triangular_matrix B›, ‹∀ j, B j j = μ k›, this⟩

Theorem 8.37 upper_triangular_blocks (block diagonal matrix with upper-triangular blocks)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ and d : Fin m → ℕ.
  Suppose μ lists the distinct eigenvalues of T.
  Suppose ∀ k, d k = eigenvalueMultiplicity T (μ k).
  Then ∃ n : ℕ, ∃ v : Fin n → W,
    ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → ℂ,
      v is a basis of W ∧ (ℳ(T, v)) has diagonal blocks B of sizes d ∧
      ∀ k, (B k) is upper triangular ∧ ∀ j, B k j j = μ k.
Proof
  Define U = fun k : Fin m ↦ G(μ k, T)
  We claim that ∀ k, (U k) is a subspace of W
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W, as desired
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  We claim that ∀ k, 0 < d k
    Let k ∈ Fin m
    We have (μ k) is an eigenvalue of T
      := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
    By generalizedEigenspace_dimension_positive, 0 < d k, as desired
      := by
        rw [‹∀ k, d k = eigenvalueMultiplicity T (μ k)› k]
        exact generalizedEigenspace_dimension_positive ‹IsFiniteDimensional W›
          ‹W ≠ {0}› this
  By generalized_eigenspace_triangular_blocks, ∀ k, ∃ b : Fin (d k) → W, ∃ B : Fin (d k) → Fin (d k) → ℂ,
      b is a basis of (U k) ∧ B is upper triangular ∧ (∀ j, B j j = μ k) ∧
      ∀ j, T (b j) = ∑ i, B i j • b i
    := generalized_eigenspace_triangular_blocks ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹eigenvalues μ T› ‹∀ k, d k = eigenvalueMultiplicity T (μ k)›
  Choose b ∈ (k : Fin m) → Fin (d k) → W such that ∀ k, ∃ B : Fin (d k) → Fin (d k) → ℂ,
      (b k) is a basis of (U k) ∧ B is upper triangular ∧ (∀ j, B j j = μ k) ∧
      ∀ j, T (b k j) = ∑ i, B i j • b k i
    := Classical.axiomOfChoice this
  Choose B ∈ (k : Fin m) → Fin (d k) → Fin (d k) → ℂ such that ∀ k,
      (b k) is a basis of (U k) ∧ (B k) is upper triangular ∧ (∀ j, B k j j = μ k) ∧
      ∀ j, T (b k j) = ∑ i, B k i j • b k i
    := Classical.axiomOfChoice this
  We have ∀ k, (b k) is a basis of (U k) ∧ (B k) is upper triangular ∧ (∀ j, B k j j = μ k) ∧
      ∀ j, T (b k j) = ∑ i, B k i j • b k i, and call this blocks
    := this
  Define v = Arta.Almanac.FiniteSums.concat b
  By 8.22, U is a direct sum
    := (generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›).2.2.2
  By Arta.Almanac.FiniteSums.sum_equal, (∑ k, d k) = ∑ k, eigenvalueMultiplicity T (μ k)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, d k = eigenvalueMultiplicity T (μ k)› k)
  By 8.25, dim W = ∑ k, d k
    := by rw [this, sum_multiplicities ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›]
  By direct_sum_basis and blocks, v is a basis of W
    := direct_sum_basis ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹∀ k, Subspace (U k)›
      (fun k ↦ (blocks k).1) ‹direct_sum U› this
  By matrix_of_blocks and blocks, (ℳ(T, v)) has diagonal blocks B of sizes d
    := matrix_of_blocks ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹IsBasis v Set.univ› ‹∀ k, 0 < d k› (fun k j ↦ (blocks k).2.2.2 j)
  Define n = ∑ k, d k
  By blocks, the desired result holds
    := ⟨n, v, B, ‹IsBasis v Set.univ›, this, fun k ↦ ⟨(blocks k).2.1, (blocks k).2.2.1⟩⟩

end ComplexBlocks

end Corpus.Axler
