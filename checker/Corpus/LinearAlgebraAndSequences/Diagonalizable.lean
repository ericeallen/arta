import Corpus.LinearAlgebraAndSequences.VectorSpace
import ArtaReader.Almanac.Matrix
import ArtaReader.Almanac.RingIdentities

open Arta.Almanac.RealOrComplex Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.Sets
open scoped BigOperators Classical


open scoped Arta.Almanac.Functions

namespace Corpus.LinearAlgebraAndSequences.Axler

instance vectorAddCommMonoid {F V : Type*} [RCLike F] [VectorSpace V F] : AddCommMonoid V where
  add_assoc := VectorSpace.associativity
  add_zero := VectorSpace.additive_identity
  zero_add v := (VectorSpace.commutativity 0 v).trans (VectorSpace.additive_identity v)
  add_comm := VectorSpace.commutativity
  nsmul := nsmulRec

arta_book

Definition LinearOperator (linear operator)
  Let F be ℝ or ℂ
  Let V be a vector space over F
  A linear operator on V is a function T : V → V such that
    (additivity) for all u, v ∈ V, T (u + v) = T u + T v;
    (homogeneity) for all a ∈ F and v ∈ V, T (a • v) = a • T v

Throughout, let F be ℝ or ℂ
Throughout, let V be a vector space over F

Definition 2.4 span (span)
  Let n ∈ ℕ and v : Fin n → V
  Define span v = {u : V | ∃ a : Fin n → F, u = ∑ i, a i • v i}

Definition 2.9 finite_dimensional (finite-dimensional)
  Define finite_dimensional = ∃ n : ℕ, ∃ v : Fin n → V, span v = Set.univ

Definition 2.15 independent (linearly independent)
  Let n ∈ ℕ and v : Fin n → V
  v is linearly independent iff
    ∀ a : Fin n → F, (∑ i, a i • v i) = 0 → ∀ i, a i = 0

Definition 2.26 basis_of (basis)
  Let n ∈ ℕ and v : Fin n → V and U ⊆ V
  v is a basis of U (plural bases) iff
    v is linearly independent ∧ (∀ i, v i ∈ U) ∧ span v = U

Definition basis (basis)
  Let n ∈ ℕ and v : Fin n → V
  v is a basis (plural bases) iff v is a basis of (Set.univ : Set V)

Definition 2.35 dimension (dimension)
  Let U ⊆ V
  Define dim U = if (∃ n : ℕ, ∃ v : Fin n → V, v is a basis of U) then
    sInf {n : ℕ | ∃ v : Fin n → V, v is a basis of U} else 0

Definition 1.36 sum_space (sum of subspaces)
  Let m ∈ ℕ and U : Fin m → Set V
  Define sum_space U = {u : V | ∃ w : Fin m → V, (∀ k, w k ∈ U k) ∧ u = ∑ k, w k}

Theorem 1.40 sum_smallest (cited: Axler2024, Theorem 1.40)
  Let m ∈ ℕ and U : Fin m → Set V
  Suppose ∀ k, (U k) is a subspace of V
  Then (sum_space U) is a subspace of V ∧
    (∀ k, U k ⊆ sum_space U) ∧
    (for all W ⊆ V such that W is a subspace of V,
      (∀ k, U k ⊆ W) → sum_space U ⊆ W)

Definition 1.41 direct_sum (direct sum)
  Let m ∈ ℕ and U : Fin m → Set V
  U is a direct sum iff
    ∀ u ∈ sum_space U, ∃! w : Fin m → V, (∀ k, w k ∈ U k) ∧ u = ∑ k, w k

Theorem 1.45 direct_sum_iff (cited: Axler2024, Theorem 1.45)
  Let m ∈ ℕ and U : Fin m → Set V
  Suppose ∀ k, (U k) is a subspace of V
  Then (U is a direct sum) ↔
    ∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0

Definition 5.8 eigenvector (eigenvector)
  Let v : V
  Let T : LinearOperator (F := F) V
  Let μ : F
  v is an eigenvector of T with eigenvalue μ iff v ≠ 0 ∧ T v = μ • v

Definition 5.5 eigenvalue (eigenvalue)
  Let μ : F
  Let T : LinearOperator (F := F) V
  μ is an eigenvalue of T iff ∃ v : V, v is an eigenvector of T with eigenvalue μ

Definition eigenvalues (distinct eigenvalues)
  Let m ∈ ℕ and μ : Fin m → F
  Let T : LinearOperator (F := F) V
  μ lists the distinct eigenvalues of T iff
    μ is injective ∧ ∀ a : F, a is an eigenvalue of T ↔ ∃ k, μ k = a

Theorem sum_coordinate
  Let n ∈ ℕ and v : Fin n → V and a ∈ F and k : Fin n
  Then (∑ i, (if i = k then a else 0) • v i) = a • v k
Proof
  We claim that ∀ i : Fin n, (if i = k then a else 0) • v i = if i = k then a • v k else 0
    Let i : Fin n
    We consider the cases i = k and ¬ i = k
    Case i = k
      Then a • v i = a • v k, as desired
        := congrArg (fun j : Fin n ↦ a • v j) this
    Case ¬ i = k
      Then 0 • v i = 0, as desired
        := zero_smul (v i)
  Then (∑ i, (if i = k then a else 0) • v i) = a • v k, as desired
    := by rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i), sum_single k (a • v k)]

Theorem independent_nonzero
  Let n ∈ ℕ and v : Fin n → V
  Suppose v is linearly independent
  Then ∀ k, v k ≠ 0
Proof
  Let k : Fin n
  Suppose v k = 0
  Define a = fun i : Fin n ↦ if i = k then (1 : F) else 0
  Then (∑ i, a i • v i) = 0
    := by
      rw [← this, ← VectorSpace.multiplicative_identity (F := F) (v k)]
      exact sum_coordinate v 1 k
  Because v is linearly independent, a k = 0
    := ‹v is linearly independent› a this k
  Then (1 : F) = 0
    := by rw [← this]; exact (ite_eq_left rfl).symm
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem 2.28 basis_criterion (cited: Axler2024, Theorem 2.28)
  Let n ∈ ℕ and v : Fin n → V
  Then v is a basis ↔ ∀ u : V, ∃! a : Fin n → F, u = ∑ i, a i • v i

Theorem 2.25 subspace_finite_dimensional (cited: Axler2024, Theorem 2.25)
  Suppose finite_dimensional (F := F) (V := V)
  Let U ⊆ V
  Suppose U is a subspace of V
  Then ∃ n : ℕ, ∃ v : Fin n → V, span v = U

Theorem 2.31 exists_basis (cited: Axler2024, Theorem 2.31)
  Let U ⊆ V
  Suppose ∃ n : ℕ, ∃ v : Fin n → V, span v = U
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of U

Theorem 2.37 dim_le (cited: Axler2024, Theorem 2.37)
  Suppose finite_dimensional (F := F) (V := V)
  Let U ⊆ V
  Suppose U is a subspace of V
  Then dim U ≤ dim (Set.univ : Set V)

Theorem 2.38 basis_of_independent (cited: Axler2024, Theorem 2.38)
  Suppose finite_dimensional (F := F) (V := V)
  Let n ∈ ℕ and v : Fin n → V
  Suppose dim (Set.univ : Set V) = n
  Suppose v is linearly independent
  Then v is a basis

Theorem 5.11 eigenvectors_independent (cited: Axler2024, Theorem 5.11)
  Let T : LinearOperator (F := F) V
  Let n ∈ ℕ and v : Fin n → V and μ : Fin n → F
  Suppose μ is injective
  Suppose ∀ k, (v k) is an eigenvector of T with eigenvalue (μ k)
  Then v is linearly independent

Theorem eigenvectors_zero
  Let T : LinearOperator (F := F) V
  Let n ∈ ℕ and μ : Fin n → F and w : Fin n → V
  Suppose μ is injective
  Suppose ∀ k, T (w k) = μ k • w k
  Suppose (∑ k, w k) = 0
  Then ∀ k, w k = 0
Proof
  Define nonzero = fun k : Fin n ↦ w k ≠ 0
  Define s = Finset.univ.filter nonzero
  Define e = s.equivFin
  Define z = fun i : Fin s.card ↦ w (e.symm i)
  We claim that (fun i : Fin s.card ↦ μ (e.symm i)) is injective
    Let i, j : Fin s.card
    Suppose μ (e.symm i) = μ (e.symm j)
    Because μ is injective, (e.symm i).val = (e.symm j).val
      := ‹Function.Injective μ› this
    Then e.symm i = e.symm j
      := Subtype.ext this
    Hence i = j, as desired
      := Arta.Almanac.FiniteSets.equiv_injective e.symm this
  We claim that ∀ i : Fin s.card, (z i) is an eigenvector of T with eigenvalue (μ (e.symm i))
    Let i : Fin s.card
    We have (e.symm i).val ∈ s
      := (e.symm i).property
    We have w (e.symm i) ≠ 0
      := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
        (p := nonzero) (x := (e.symm i).val)).mp this).2
    Because ∀ k, T (w k) = μ k • w k, (z i) is an eigenvector of T with eigenvalue (μ (e.symm i)), as desired
      := ⟨this, ‹∀ k, T (w k) = μ k • w k› _⟩
  Because (fun i : Fin s.card ↦ μ (e.symm i)) is injective, z is linearly independent using 5.11
    := eigenvectors_independent (T := T) ‹Function.Injective (fun i : Fin s.card ↦ μ (e.symm i))› this
  We claim that ∀ i : Fin s.card, 1 • w (e.symm i) = w (e.symm i)
    Let i : Fin s.card
    By (multiplicative identity), 1 • w (e.symm i) = w (e.symm i), as desired
      := VectorSpace.multiplicative_identity (w (e.symm i))
  Because (∑ k, w k) = 0, (∑ i : Fin s.card, 1 • w (e.symm i)) = 0
    := by
      rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i), sum_reindex e.symm (fun i : s ↦ w i),
        sum_subtype s w, ← ‹(∑ k, w k) = 0›]
      exact sum_filter_nonzero (S := Finset.univ) (g := w)
  Because z is linearly independent, ∀ i : Fin s.card, (1 : F) = 0
    := ‹z is linearly independent› (fun _ ↦ 1) this
  Let k : Fin n
  Suppose for a contradiction that w k ≠ 0
  We have k ∈ (Finset.univ : Finset (Fin n)) ∧ w k ≠ 0
    := ⟨Arta.Almanac.FiniteSets.member_univ k, this⟩
  Then k ∈ s
    := (Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
      (p := nonzero) (x := k)).mpr this
  Hence Nonempty (Fin s.card)
    := ⟨e ⟨k, this⟩⟩
  Hence (1 : F) = 0
    := ‹∀ i : Fin s.card, (1 : F) = 0› (Classical.choice this)
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem basis_at_dimension
  Let U ⊆ V
  Suppose ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of U
  Then ∃ v : Fin (dim U) → V, v is a basis of U
Proof
  By 2.35, ∃ v : Fin (dim U) → V, v is a basis of U, as desired
    := by
      rw [dim, ite_eq_left ‹∃ n : ℕ, ∃ v : Fin n → V, v is a basis of U›]
      exact Arta.Almanac.Naturals.nonempty_naturals_have_minimum
        (S := {n : ℕ | ∃ v : Fin n → V, v is a basis of U})
        ‹∃ n : ℕ, ∃ v : Fin n → V, v is a basis of U›


Definition 5.48 diagonal_matrix (diagonal matrix)
  Let n ∈ ℕ and A : Matrix (Fin n) (Fin n) F
  A is diagonal iff ∀ j k, j ≠ k → A j k = 0

Definition operator_matrix (matrix of a linear operator)
  Let T : LinearOperator (F := F) V
  Let n ∈ ℕ and v : Fin n → V
  Define ℳ(T, v) = fun j k ↦
    (@Classical.epsilon (Fin n → F) ⟨0⟩ (fun a : Fin n → F ↦ T (v k) = ∑ i, a i • v i)) j

Theorem matrix_expansion
  Let T : LinearOperator (F := F) V
  Let n ∈ ℕ and v : Fin n → V
  Suppose v is a basis
  Then ∀ k, T (v k) = ∑ j, ℳ(T, v) j k • v j
Proof
  Let k : Fin n
  By 2.28, ∃! a : Fin n → F, T (v k) = ∑ i, a i • v i
    := (basis_criterion v).mp ‹v is a basis› (T (v k))
  Hence ∃ a : Fin n → F, T (v k) = ∑ i, a i • v i
    := Arta.Almanac.Logic.unique_exists this
  By Classical.epsilon_spec, T (v k) = ∑ j, ℳ(T, v) j k • v j, as desired
    := Classical.epsilon_spec this

Theorem diagonal_matrix_criterion
  Let T : LinearOperator (F := F) V
  Let n ∈ ℕ and v : Fin n → V and a : Fin n → F
  Suppose v is a basis
  Then ((ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k) ↔ ∀ k, T (v k) = a k • v k
Proof
  Recall v is a basis, and call this basisProperty
    := ‹v is a basis›
  First suppose (ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k
    Let k : Fin n
    We claim that ∀ j : Fin n, ℳ(T, v) j k • v j = (if j = k then a k else 0) • v j
      Let j : Fin n
      We consider the cases j = k and ¬ j = k
      Case j = k
        Because (ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k, ℳ(T, v) j k • v j = a k • v j, as desired
          := by rw [this, ‹(ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k›.2 k]
      Case ¬ j = k
        Then ℳ(T, v) j k • v j = 0 • v j, as desired
          := by rw [‹(ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k›.1 j k this]
    By matrix_expansion and basisProperty, T (v k) = a k • v k, as desired
      := by
        rw [matrix_expansion T basisProperty k, sum_equal (S := Finset.univ) (fun j _ ↦ this j),
          sum_coordinate v (a k) k]
  Conversely, suppose ∀ k, T (v k) = a k • v k
    We claim that ∀ k : Fin n, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0)
      Let k : Fin n
      By 2.28, ∃! c : Fin n → F, T (v k) = ∑ j, c j • v j
        := (basis_criterion v).mp basisProperty (T (v k))
      By matrix_expansion and basisProperty, T (v k) = ∑ j, ℳ(T, v) j k • v j
        := matrix_expansion T basisProperty k
      Because ∀ k, T (v k) = a k • v k, T (v k) = ∑ j, (if j = k then a k else 0) • v j
        := by rw [‹∀ k, T (v k) = a k • v k› k, sum_coordinate v (a k) k]
      Because ∃! c : Fin n → F, T (v k) = ∑ j, c j • v j, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0), as desired
        := Arta.Almanac.Logic.unique_equal ‹∃! c : Fin n → F, T (v k) = ∑ j, c j • v j› ‹T (v k) = ∑ j, ℳ(T, v) j k • v j› this
    We claim that (ℳ(T, v)) is diagonal
      Let j, k : Fin n
      Suppose j ≠ k
      Because ∀ k : Fin n, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0), ℳ(T, v) j k = 0, as desired
        := by simp only [funext_iff] at *; rw [‹∀ k : Fin n, ∀ j : Fin n, ℳ(T, v) j k = if j = k then a k else 0› k j, ite_eq_right this]
    We claim that ∀ k, ℳ(T, v) k k = a k
      Let k : Fin n
      Because ∀ k : Fin n, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0), ℳ(T, v) k k = a k, as desired
        := by simp only [funext_iff] at *; rw [‹∀ k : Fin n, ∀ j : Fin n, ℳ(T, v) j k = if j = k then a k else 0› k k, ite_eq_left rfl]
    Hence (ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k, as desired
      := ⟨‹(ℳ(T, v)) is diagonal›, this⟩

Definition 5.50 Diagonalizable (diagonalizable)
  Let T : LinearOperator (F := F) V
  T is diagonalizable iff
    ∃ n : ℕ, ∃ v : Fin n → V, v is a basis ∧ (ℳ(T, v)) is diagonal

Definition 3.11 null (null space)
  Let S : V → V
  Define null S = {v : V | S v = 0}

Definition 5.52 eigenspace (eigenspace)
  Let μ ∈ F
  Let T : LinearOperator (F := F) V
  Define E(μ, T) = null (fun v ↦ T v - μ • v)

Theorem eigenspace_membership
  Let μ ∈ F
  Let T : LinearOperator (F := F) V
  Let v ∈ V
  Then v ∈ E(μ, T) ↔ T v = μ • v
Proof
  By sub_eq_zero, v ∈ E(μ, T) ↔ T v = μ • v, as desired
    := sub_eq_zero _ _

Theorem eigenspaces_subspace
  Let μ ∈ F
  Let T : LinearOperator (F := F) V
  Then E(μ, T) is a subspace of V
Proof
  We have T 0 = μ • 0
    := by rw [← zero_smul (0 : V), T.homogeneity]; simp only [zero_smul, smul_zero]
  Hence 0 ∈ E(μ, T)
    := (eigenspace_membership μ T 0).mpr this
  We claim that ∀ u ∈ E(μ, T), ∀ w ∈ E(μ, T), u + w ∈ E(μ, T)
    Let u ∈ E(μ, T)
    Let w ∈ E(μ, T)
    We have T u = μ • u
      := (eigenspace_membership μ T u).mp ‹u ∈ E(μ,T)›
    We have T w = μ • w
      := (eigenspace_membership μ T w).mp ‹w ∈ E(μ,T)›
    Then T (u + w) = T u + T w
                      := T.additivity u w
                   = μ • u + μ • w
                      := by rw [‹T u = μ • u›, ‹T w = μ • w›]
                   = μ • (u + w)
                      := (VectorSpace.distributivity_over_vectors μ u w).symm
    Hence u + w ∈ E(μ, T), as desired
      := (eigenspace_membership μ T (u + w)).mpr this
  We claim that for all a ∈ F and u ∈ E(μ, T), a • u ∈ E(μ, T)
    Let a ∈ F
    Let u ∈ E(μ, T)
    We have T u = μ • u
      := (eigenspace_membership μ T u).mp ‹u ∈ E(μ,T)›
    Then T (a • u) = a • T u
                       := T.homogeneity a u
                   = a • (μ • u)
                       := by rw [this]
                   = (a ⋅ μ) • u
                       := (VectorSpace.scalar_associativity a μ u).symm
                   = (μ ⋅ a) • u
                       := by rw [ScalarField.multiplicative_commutativity a μ]
                   = μ • (a • u)
                       := VectorSpace.scalar_associativity μ a u
    Hence a • u ∈ E(μ, T), as desired
      := (eigenspace_membership μ T (a • u)).mpr this
  By 1.34, E(μ, T) is a subspace of V, as desired
    := (subspace_conditions _).mpr ⟨‹0 ∈ E(μ, T)›, ‹∀ u ∈ E(μ, T), ∀ w ∈ E(μ, T), u + w ∈ E(μ, T)›, this⟩

Theorem 3.94 direct_sum_dimension (cited: Axler2024, Theorem 3.94)
  Suppose finite_dimensional (F := F) (V := V)
  Let m ∈ ℕ and U : Fin m → Set V
  Suppose ∀ k, (U k) is a subspace of V
  Then U is a direct sum ↔ dim (sum_space U) = ∑ k, dim (U k)

Theorem 5.54 eigenspaces_direct_sum (sum of eigenspaces is a direct sum)
  Let T : LinearOperator (F := F) V
  Let m ∈ ℕ and μ : Fin m → F
  Suppose μ is injective
  Suppose ∀ k, (μ k) is an eigenvalue of T
  Then (fun k ↦ E(μ k, T)) is a direct sum ∧
    (finite_dimensional (F := F) (V := V) →
      (∑ k, dim E(μ k, T)) ≤ dim (Set.univ : Set V))
Proof
  We claim that ∀ k, E(μ k, T) is a subspace of V
    Let k : Fin m
    By eigenspaces_subspace, E(μ k, T) is a subspace of V, as desired
      := eigenspaces_subspace (μ k) T
  We have ∀ k, E(μ k, T) is a subspace of V, and call this eigenspaces
    := this
  We claim that ∀ w : Fin m → V, (∀ k, w k ∈ E(μ k, T)) →
      (∑ k, w k) = 0 → ∀ k, w k = 0
    Let w : Fin m → V
    Suppose ∀ k, w k ∈ E(μ k, T)
    Suppose (∑ k, w k) = 0
    We claim that ∀ k, T (w k) = μ k • w k
      Let k : Fin m
      We have w k ∈ E(μ k, T)
        := ‹∀ k, w k ∈ E(μ k, T)› k
      Then T (w k) = μ k • w k, as desired
        := (eigenspace_membership (μ k) T (w k)).mp this
    By eigenvectors_zero, ∀ k, w k = 0, as desired
      := eigenvectors_zero (T := T) ‹Function.Injective μ›
        this ‹(∑ k, w k) = 0›
  By 1.45 and eigenspaces, (fun k ↦ E(μ k, T)) is a direct sum, and call this directSum
    := (direct_sum_iff eigenspaces).mpr this
  We claim that finite_dimensional (F := F) (V := V) →
      (∑ k, dim E(μ k, T)) ≤ dim (Set.univ : Set V)
    Suppose finite_dimensional (F := F) (V := V)
    By 3.94, eigenspaces and directSum,
        dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T)
      := (direct_sum_dimension ‹finite_dimensional (F := F) (V := V)› eigenspaces).mp directSum
    By 1.40 and eigenspaces, (sum_space (fun k ↦ E(μ k, T))) is a subspace of V
      := (sum_smallest eigenspaces).1
    By 2.37, dim (sum_space (fun k ↦ E(μ k, T))) ≤ dim (Set.univ : Set V)
      := dim_le ‹finite_dimensional (F := F) (V := V)› this
    Because dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T), (∑ k, dim E(μ k, T)) ≤ dim (Set.univ : Set V), as desired
      := by rw [← ‹dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T)›]; exact this
  By directSum, (fun k ↦ E(μ k, T)) is a direct sum ∧
      (finite_dimensional (F := F) (V := V) →
        (∑ k, dim E(μ k, T)) ≤ dim (Set.univ : Set V)), as desired
    := ⟨directSum, this⟩

Theorem eigenspace_sum
  Let X be a set
  Let S : Finset X and μ ∈ F
  Let T : LinearOperator (F := F) V
  Let w : X → V
  Suppose ∀ i ∈ S, w i ∈ E(μ, T)
  Then (∑ i ∈ S, w i) ∈ E(μ, T)
Proof
  We have E(μ, T) is a subspace of V
    := eigenspaces_subspace μ T
  By 1.34, 0 ∈ E(μ, T) ∧ (∀ u ∈ E(μ, T), ∀ w ∈ E(μ, T), u + w ∈ E(μ, T)) ∧
      ∀ a : F, ∀ u ∈ E(μ, T), a • u ∈ E(μ, T)
    := (subspace_conditions _).mp this
  Because ∀ i ∈ S, w i ∈ E(μ, T), (∑ i ∈ S, w i) ∈ E(μ, T), as desired
    := sum_closed this.1 this.2.1 ‹∀ i ∈ S, w i ∈ E(μ, T)›

Theorem eigenspace_scalar
  Let μ, a ∈ F
  Let T : LinearOperator (F := F) V
  Let v ∈ V
  Suppose v ∈ E(μ, T)
  Then a • v ∈ E(μ, T)
Proof
  We have E(μ, T) is a subspace of V
    := eigenspaces_subspace μ T
  By 1.34, 0 ∈ E(μ, T) ∧ (∀ u ∈ E(μ, T), ∀ w ∈ E(μ, T), u + w ∈ E(μ, T)) ∧
      ∀ a : F, ∀ u ∈ E(μ, T), a • u ∈ E(μ, T)
    := (subspace_conditions _).mp this
  Because v ∈ E(μ, T), a • v ∈ E(μ, T), as desired
    := this.2.2 a v ‹v ∈ E(μ, T)›

Theorem 5.55 diagonalizable_conditions (conditions equivalent to diagonalizability)
  Suppose finite_dimensional (F := F) (V := V)
  Let T : LinearOperator (F := F) V
  Let m ∈ ℕ and μ : Fin m → F
  Suppose μ lists the distinct eigenvalues of T
  Then the following are equivalent:
    (a) T is diagonalizable;
    (b) ∃ n : ℕ, ∃ v : Fin n → V, v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a;
    (c) sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum;
    (d) dim (Set.univ : Set V) = ∑ k, dim E(μ k, T)
Proof
  Recall finite_dimensional (F := F) (V := V), and call this finiteDimension
    := ‹finite_dimensional (F := F) (V := V)›
  Recall μ lists the distinct eigenvalues of T, and call this distinctEigenvalues
    := ‹μ lists the distinct eigenvalues of T›
  We claim that ∀ k, E(μ k, T) is a subspace of V
    Let k : Fin m
    By eigenspaces_subspace, E(μ k, T) is a subspace of V, as desired
      := eigenspaces_subspace (μ k) T
  We have ∀ k, E(μ k, T) is a subspace of V, and call this eigenspaces
    := this
  First suppose (a) holds
    By 5.50, choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis ∧ (ℳ(T, v)) is diagonal
      := by rw [Diagonalizable] at this; exact this
    Choose v : Fin n → V such that v is a basis ∧ (ℳ(T, v)) is diagonal
      := this
    Hence ∀ k, T (v k) = ℳ(T, v) k k • v k
      := (diagonal_matrix_criterion T (fun k ↦ ℳ(T, v) k k) ‹v is a basis ∧ (ℳ(T, v)) is diagonal›.1).mp ⟨‹v is a basis ∧ (ℳ(T, v)) is diagonal›.2, fun _ ↦ rfl⟩
    Then ∀ k, v k ≠ 0
      := independent_nonzero ‹v is a basis ∧ (ℳ(T, v)) is diagonal›.1.1
    Hence ∃ n : ℕ, ∃ v : Fin n → V, v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a,
        proving that (a) implies (b)
      := ⟨n, v, ‹v is a basis ∧ (ℳ(T, v)) is diagonal›.1, fun k ↦ ⟨ℳ(T, v) k k, this k, ‹∀ k, T (v k) = ℳ(T, v) k k • v k› k⟩⟩

  Conversely, suppose (b) holds
    Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    Choose v : Fin n → V such that v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    Hence ∀ k, ∃ a : F, T (v k) = a • v k
      := fun k ↦ ⟨(‹v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a›.2 k).choose, (‹v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a›.2 k).choose_spec.2⟩
    Choose a : Fin n → F such that ∀ k, T (v k) = a k • v k
      := Classical.axiomOfChoice this
    To prove that (a) holds, take n, v
    Hence (ℳ(T, v)) is diagonal, proving that (b) implies (a)
      := ((diagonal_matrix_criterion T a ‹v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a›.1).mpr ‹∀ k, T (v k) = a k • v k›).1

  Now suppose (b) holds
    Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    Choose v : Fin n → V such that v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    We claim that ∀ u : V, u ∈ sum_space (fun k ↦ E(μ k, T))
      Let u ∈ V
      Because v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a, ∃! c : Fin n → F, u = ∑ i, c i • v i using 2.28
        := (basis_criterion v).mp ‹v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a›.1 u
      Choose c : Fin n → F such that u = ∑ i, c i • v i
        := Arta.Almanac.Logic.unique_exists this
      We claim that ∀ i, ∃ k : Fin m, v i ∈ E(μ k, T)
        Let i : Fin n
        Choose a ∈ F such that (v i) is an eigenvector of T with eigenvalue a
          := ‹v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a›.2 i
        By distinctEigenvalues, choose k : Fin m such that μ k = a
          := (distinctEigenvalues.2 a).mp ⟨v i, ‹eigenvector (v i) T a›⟩
        We have T (v i) = μ k • v i
          := by rw [‹μ k = a›]; exact ‹eigenvector (v i) T a›.2
        Hence v i ∈ E(μ k, T), as desired
          := (eigenspace_membership (μ k) T (v i)).mpr this
      Choose κ : Fin n → Fin m such that ∀ i, v i ∈ E(μ (κ i), T)
        := Classical.axiomOfChoice this
      Define w = fun k : Fin m ↦ ∑ i ∈ Finset.univ with κ i = k, c i • v i
      We claim that ∀ k, w k ∈ E(μ k, T)
        Let k : Fin m
        Define fiber = fun i : Fin n ↦ κ i = k
        We claim that ∀ i ∈ Finset.univ.filter fiber, c i • v i ∈ E(μ k, T)
          Let i ∈ Finset.univ.filter fiber
          We have κ i = k
            := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ) (p := fiber) (x := i)).mp ‹i ∈ Finset.filter fiber Finset.univ›).2
          Because ∀ i, v i ∈ E(μ (κ i), T), v i ∈ E(μ k, T)
            := by rw [← this]; exact ‹∀ i, v i ∈ E(μ (κ i), T)› i
          Hence c i • v i ∈ E(μ k, T), as desired
            := eigenspace_scalar (μ := μ k) (a := c i) (T := T) this
        Hence w k ∈ E(μ k, T), as desired
          := eigenspace_sum (μ := μ k) (T := T) this
      Then u = ∑ k, w k
        := by
          rw [‹u = ∑ i, c i • v i›]
          exact (sum_fiberwise Finset.univ κ (fun i ↦ c i • v i)).symm
      Because ∀ k, w k ∈ E(μ k, T), u ∈ sum_space (fun k ↦ E(μ k, T)), as desired
        := ⟨w, ‹∀ k, w k ∈ E(μ k, T)›, this⟩
    Hence sum_space (fun k ↦ E(μ k, T)) = Set.univ
      := Arta.Almanac.Sets.equal_of_membership (fun u ↦ ⟨fun _ ↦ True.intro, fun _ ↦ this u⟩)
    By 5.54, sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum,
        proving that (b) implies (c)
      := ⟨this, (eigenspaces_direct_sum (T := T) distinctEigenvalues.1 (fun k ↦ (distinctEigenvalues.2 _).mpr ⟨k, rfl⟩)).1⟩

  Now suppose (c) holds
    Because sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum, dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T) using 3.94, finiteDimension and eigenspaces
      := (direct_sum_dimension finiteDimension eigenspaces).mp ‹sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum›.2
    Hence dim (Set.univ : Set V) = ∑ k, dim E(μ k, T), proving that (c) implies (d)
      := by rw [‹sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum›.1] at this; exact this

  (5.56) Finally, suppose (d) holds; thus dim (Set.univ : Set V) = ∑ k, dim E(μ k, T)
    := this
    We claim that ∀ k, ∃ b : Fin (dim E(μ k, T)) → V, b is a basis of E(μ k, T)
      Let k : Fin m
      By eigenspaces, E(μ k, T) is a subspace of V
        := eigenspaces k
      By 2.25, ∃ n : ℕ, ∃ b : Fin n → V, span b = E(μ k, T)
        := subspace_finite_dimensional finiteDimension this
      By 2.31, ∃ n : ℕ, ∃ b : Fin n → V, b is a basis of E(μ k, T)
        := exists_basis this
      Hence ∃ b : Fin (dim E(μ k, T)) → V, b is a basis of E(μ k, T), as desired
        := basis_at_dimension this
    Choose e : (k : Fin m) → Fin (dim E(μ k, T)) → V such that ∀ k, (e k) is a basis of E(μ k, T), and call this eigenspaceBases
      := Classical.axiomOfChoice this
    Define v = concat e
    We claim that ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      Let i : Fin (∑ k, dim E(μ k, T))
      Define k = (finSigmaFinEquiv.symm i).1
      Take (μ k)
      We have (e k) is linearly independent
        := (eigenspaceBases k).1
      Hence v i ≠ 0
        := independent_nonzero this (finSigmaFinEquiv.symm i).2
      We have v i ∈ E(μ k, T)
        := (eigenspaceBases k).2.1 (finSigmaFinEquiv.symm i).2
      Then T (v i) = μ k • v i
        := (eigenspace_membership (μ k) T (v i)).mp this
      Hence (v i) is an eigenvector of T with eigenvalue (μ k), as desired
        := ⟨‹v i ≠ 0›, this⟩
    By 5.56, (∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a) ∧
        dim (Set.univ : Set V) = ∑ k, dim E(μ k, T), and call this eigenbasisData
      := ⟨this, «5.56»⟩
    We claim that v is linearly independent
      Let a : Fin (∑ k, dim E(μ k, T)) → F
      Suppose (∑ i, a i • v i) = 0
      Define u = fun k : Fin m ↦ ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j
      We claim that ∀ k, u k ∈ E(μ k, T)
        Let k : Fin m
        We claim that ∀ j : Fin (dim E(μ k, T)), a (finSigmaFinEquiv ⟨k, j⟩) • e k j ∈ E(μ k, T)
          Let j : Fin (dim E(μ k, T))
          We have e k j ∈ E(μ k, T)
            := (eigenspaceBases k).2.1 j
          Hence a (finSigmaFinEquiv ⟨k, j⟩) • e k j ∈ E(μ k, T), as desired
            := eigenspace_scalar (μ := μ k) (a := _) (T := T) this
        Hence u k ∈ E(μ k, T), as desired
          := eigenspace_sum (μ := μ k) (T := T) (fun j _ ↦ this j)
      Because (∑ i, a i • v i) = 0, we have (∑ k, u k) = 0
        := by rw [← ‹(∑ i, a i • v i) = 0›]; exact (sum_concat_smul e a).symm
      We claim that ∀ k, T (u k) = μ k • u k
        Let k : Fin m
        Because ∀ k, u k ∈ E(μ k, T), T (u k) = μ k • u k, as desired
          := by rw [← eigenspace_membership (μ k) T (u k)]; exact ‹∀ k, u k ∈ E(μ k, T)› k
      Because (∑ k, u k) = 0, ∀ k, u k = 0 using eigenvectors_zero
        := eigenvectors_zero (T := T) distinctEigenvalues.1 this ‹(∑ k, u k) = 0›
      Let i : Fin (∑ k, dim E(μ k, T))
      We have a i = a (finSigmaFinEquiv (finSigmaFinEquiv.symm i))
        := by rw [Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv i]
      We have u (finSigmaFinEquiv.symm i).1 = 0
        := ‹∀ k, u k = 0› (finSigmaFinEquiv.symm i).1
      By eigenspaceBases, a (finSigmaFinEquiv (finSigmaFinEquiv.symm i)) = 0
        := (eigenspaceBases (finSigmaFinEquiv.symm i).1).1 _ this (finSigmaFinEquiv.symm i).2
      Hence a i = 0, as desired
        := ‹a i = a (finSigmaFinEquiv (finSigmaFinEquiv.symm i))›.trans this
    Hence v is linearly independent
      := this
    Because v is linearly independent, v is a basis using 2.38 and eigenbasisData
      := basis_of_independent finiteDimension eigenbasisData.2 ‹v is linearly independent›
    Hence ∃ n : ℕ, ∃ v : Fin n → V, v is a basis ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a,
        proving that (d) implies (b)
      := ⟨∑ k, dim E(μ k, T), v, ‹v is a basis›, eigenbasisData.1⟩

end Corpus.LinearAlgebraAndSequences.Axler
