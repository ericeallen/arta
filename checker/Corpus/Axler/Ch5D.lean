import Corpus.Axler.Ch5C

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.Sets
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open Arta.Almanac.PolynomialFunctions (linear_factors_polynomial monic_divisor_distinct_linear_factors)

namespace Corpus.Axler

open Arta.Almanac.Functions
open Corpus.Axler hiding Injective

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.

Definition 5.48 diagonal_matrix (diagonal matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  A is diagonal iff ∀ j k, j ≠ k → A j k = 0.

Throughout, let V be a vector space over F.

Definition 5.50 Diagonalizable (diagonalizable)
  Let T be a linear map from V to V.
  T is diagonalizable iff ∃ n : ℕ, ∃ v : Fin n → V,
    v is a basis of V ∧ (ℳ(T, v)) is diagonal.

Definition 5.52 eigenspace (eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Define E(μ, T) = {v : V | T v = μ • v}.

Theorem eigenspace_null (5.52 eigenspace as a null space)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Then E(μ, T) = null (T - μ • I).
Proof
  We claim that ∀ v : V, v ∈ E(μ, T) ↔ v ∈ null (T - μ • I)
    Let v ∈ V
    By operator_difference_apply,
        (T - μ • I (V := V)) v = T v - (μ • I) v
      := operator_difference_apply T (μ • I) v
    By map_smul, (μ • I) v = μ • I v
                                  := map_smul_spec μ I v
                           = μ • v
                             := by rw [map_id_spec v]
    Hence (T - μ • I (V := V)) v = T v - μ • v
      := by rw [‹(T - μ • I (V := V)) v = T v - (μ • I) v›, this]
    By sub_eq_zero, v ∈ E(μ, T) ↔ T v - μ • v = 0
      := (sub_eq_zero (T v) (μ • v)).symm
    Hence v ∈ E(μ, T) ↔ v ∈ null (T - μ • I), as desired
      := by rw [← ‹(T - μ • I (V := V)) v = T v - μ • v›] at this; exact this
  Hence E(μ, T) = null (T - μ • I), as desired
    := Arta.Almanac.Sets.equal_of_membership this

Theorem eigenspace_eigenvectors (5.52 eigenspace as the eigenvectors and 0)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Then E(μ, T) = {v : V | v is an eigenvector of T with eigenvalue μ} ∪ {0}.
Proof
  We claim that ∀ v : V,
      v ∈ E(μ, T) ↔ v ∈ {w : V | w is an eigenvector of T with eigenvalue μ} ∪ {0}
    Let v ∈ V
    We consider the cases of v = 0
    Case v = 0
      By 3.10 and 1.31, T v = μ • v
        := by rw [this, linear_map_zero, smul_zero]
      Hence v ∈ E(μ, T) ↔
          v ∈ {w : V | w is an eigenvector of T with eigenvalue μ} ∪ {0}, as desired
        := iff_of_true this (Or.inr ‹v = 0›)
    Case v ≠ 0
      Then v ∈ E(μ, T) ↔
          v ∈ {w : V | w is an eigenvector of T with eigenvalue μ} ∪ {0}, as desired
        := show (T v = μ • v) ↔ ((v ≠ 0 ∧ T v = μ • v) ∨ v = 0) from
          by inspection
  Hence E(μ, T) = {v : V | v is an eigenvector of T with eigenvalue μ} ∪ {0}, as desired
    := Arta.Almanac.Sets.equal_of_membership this

Theorem eigenspace_subspace (5.52 each eigenspace is a subspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Then E(μ, T) is a subspace of V.
Proof
  By eigenspace_null and 3.13, E(μ, T) is a subspace of V, as desired
    := by rw [eigenspace_null]; exact null_subspace _

Theorem eigenvectors_zero (5.54 a vanishing sum from distinct eigenspaces)
  Let T be a linear map from V to V.
  Let m ∈ ℕ and μ : Fin m → F and w : Fin m → V.
  Suppose μ is injective.
  Suppose ∀ k, T (w k) = μ k • w k.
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
  We claim that ∀ i : Fin s.card, (z i) is an eigenvector of T with eigenvalue (μ (e.symm i))
    Let i ∈ Fin s.card
    We have (e.symm i).val ∈ s
      := (e.symm i).property
    Then w (e.symm i) ≠ 0
      := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
       (p := nonzero) (x := (e.symm i).val)).mp this).2
    Because (∀ k, T (w k) = μ k • w k), (z i) is an eigenvector of T with eigenvalue (μ (e.symm i)), as desired
      := ⟨this, ‹∀ k, T (w k) = μ k • w k› _⟩
  By 5.11 and hinj, z is linearly independent, and call this hind
    := eigenvectors_linIndep hinj this
  We claim that ∀ i : Fin s.card, 1 • w (e.symm i) = w (e.symm i)
    Let i ∈ Fin s.card
    Then 1 • w (e.symm i) = w (e.symm i), as desired
      := VectorSpace.multiplicative_identity (w (e.symm i))
  Because (∑ k, w k) = 0, (∑ i : Fin s.card, 1 • w (e.symm i)) = ∑ i : Fin s.card, w (e.symm i)
                                                                 := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
                                                               = ∑ i : s, w i
                                                                 := Arta.Almanac.FiniteSums.sum_reindex e.symm (fun i : s ↦ w i)
                                                               = ∑ i ∈ s, w i
                                                                 := Arta.Almanac.FiniteSums.sum_subtype s w
                                                               = ∑ i, w i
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

Theorem 5.54 eigenspaces_direct_sum (sum of eigenspaces is a direct sum)
  Let T be a linear map from V to V.
  Let m ∈ ℕ and μ : Fin m → F.
  Suppose μ is injective.
  Suppose ∀ k, (μ k) is an eigenvalue of T.
  Then (fun k ↦ E(μ k, T)) is a direct sum ∧
    ((V is finite-dimensional) →
      (∑ k, dim E(μ k, T)) ≤ dim V).
Proof
  We claim that ∀ k, E(μ k, T) is a subspace of V
    Let k ∈ Fin m
    By eigenspace_subspace, E(μ k, T) is a subspace of V, as desired
      := eigenspace_subspace (μ k) T
  We have ∀ k, E(μ k, T) is a subspace of V, and call this hspaces
    := this
  We claim that ∀ w : Fin m → V, (∀ k, w k ∈ E(μ k, T)) →
      (∑ k, w k) = 0 → ∀ k, w k = 0
    Let w ∈ Fin m → V
    Suppose ∀ k, w k ∈ E(μ k, T)
    Suppose (∑ k, w k) = 0
    By eigenvectors_zero, ∀ k, w k = 0, as desired
      := eigenvectors_zero ‹Function.Injective μ›
        ‹∀ k, w k ∈ E(μ k, T)› this
  By 1.45 and hspaces, (fun k ↦ E(μ k, T)) is a direct sum, and call this hsum
    := (direct_sum_iff hspaces).mpr this
  We claim that (V is finite-dimensional) →
      (∑ k, dim E(μ k, T)) ≤ dim V
    Suppose V is finite-dimensional
    By 3.94, hspaces and hsum,
        dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T), and call this hdim
      := (direct_sum_iff_dim ‹IsFiniteDimensional V› hspaces).mp hsum
    By 1.40 and hspaces, (sum_space (fun k ↦ E(μ k, T))) is a subspace of V
      := (sum_smallest hspaces).1
    By 2.37, dim (sum_space (fun k ↦ E(μ k, T))) ≤ dim V
      := dim_le ‹IsFiniteDimensional V› this
    By hdim, (∑ k, dim E(μ k, T)) ≤ dim V, as desired
      := by rw [← hdim]; exact this
  By hsum, (fun k ↦ E(μ k, T)) is a direct sum ∧
      ((V is finite-dimensional) →
        (∑ k, dim E(μ k, T)) ≤ dim V), as desired
    := ⟨hsum, this⟩

Definition eigenvalues (5.55 distinct eigenvalues)
  Let m ∈ ℕ and μ : Fin m → F.
  Let T be a linear map from V to V.
  μ lists the distinct eigenvalues of T iff μ is injective ∧
    ∀ a : F, a is an eigenvalue of T ↔ ∃ k, μ k = a.

Theorem single_coefficient_sum (a linear combination with one coefficient)
  Let n ∈ ℕ and v : Fin n → V and a ∈ F and k ∈ Fin n.
  Then (∑ i, (if i = k then a else 0) • v i) = a • v k.
Proof
  We claim that ∀ i : Fin n, (if i = k then a else 0) • v i = if i = k then a • v k else 0
    Let i ∈ Fin n
    We consider the cases of i = k
    Case i = k
      Then a • v i = a • v k, as desired
        := congrArg (fun j ↦ a • v j) this
    Case i ≠ k
      By 1.30, 0 • v i = 0, as desired
        := zero_smul (v i)
  Then (∑ i, (if i = k then a else 0) • v i) = ∑ i, (if i = k then a • v k else 0)
                                               := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
                                             = a • v k, as desired
                                               := Arta.Almanac.FiniteSums.sum_single k (a • v k)

Theorem independent_vectors_nonzero (a linearly independent list contains no zero vector)
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is linearly independent.
  Then ∀ k, v k ≠ 0.
Proof
  Let k ∈ Fin n
  Suppose v k = 0
  Define a = fun i : Fin n ↦ if i = k then (1 : F) else 0
  By single_coefficient_sum, (∑ i, a i • v i) = 1 • v k
                                                := single_coefficient_sum v 1 k
                                              = v k
                                                := VectorSpace.multiplicative_identity (v k)
                                              = 0
                                                := ‹v k = 0›
  Because v is linearly independent, a k = 0
    := ‹v is linearly independent› a this k
  Then (1 : F) = 0
    := by rw [← this]; exact (ite_eq_left rfl).symm
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem diagonal_matrix_criterion (5.55 a diagonal matrix is equivalent to scaling each basis vector)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and a : Fin n → F.
  Suppose v is a basis of V.
  Then ((ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k) ↔ ∀ k, T (v k) = a k • v k.
Proof
  First suppose (ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k, and call this h
    Let k ∈ Fin n
    We claim that ∀ j : Fin n, ℳ(T, v) j k • v j = (if j = k then a k else 0) • v j
      Let j ∈ Fin n
      We consider the cases of j = k
      Case j = k
        By h, ℳ(T, v) j k • v j = a k • v j, as desired
          := by rw [this, h.2 k]
      Case j ≠ k
        By h, ℳ(T, v) j k • v j = 0 • v j, as desired
          := by rw [h.1 j k this]
    By 3.31 and single_coefficient_sum, T (v k) = ∑ j, ℳ(T, v) j k • v j
                                                  := (matrixOf_spec T v v).1 ⟨‹v is a basis of V›, ‹v is a basis of V›⟩ k
                                                = ∑ j, (if j = k then a k else 0) • v j
                                                  := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
                                                = a k • v k, as desired
                                                  := single_coefficient_sum v (a k) k
  Conversely, suppose ∀ k, T (v k) = a k • v k, and call this h
    We claim that ∀ k : Fin n, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0)
      Let k ∈ Fin n
      By 2.28, ∃! c : Fin n → F, T (v k) = ∑ j, c j • v j
        := (isBasis_iff_unique v).mp ‹v is a basis of V› (T (v k))
      By 3.31, T (v k) = ∑ j, ℳ(T, v) j k • v j
        := (matrixOf_spec T v v).1 ⟨‹v is a basis of V›, ‹v is a basis of V›⟩ k
      By h and single_coefficient_sum, T (v k) = ∑ j, (if j = k then a k else 0) • v j
        := by rw [h k, single_coefficient_sum v (a k) k]
      Hence (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0), as desired
        := Arta.Almanac.Logic.unique_equal ‹∃! c : Fin n → F, T (v k) = ∑ j, c j • v j›
          ‹T (v k) = ∑ j, ℳ(T, v) j k • v j› this
    We have ∀ k : Fin n, (fun j ↦ ℳ(T, v) j k) = (fun j ↦ if j = k then a k else 0),
        and call this hcolumns
      := this
    We claim that (ℳ(T, v)) is diagonal
      Let j, k ∈ Fin n
      Suppose j ≠ k
      By hcolumns, (fun i ↦ ℳ(T, v) i k) = (fun i ↦ if i = k then a k else 0)
        := hcolumns k
      Hence ℳ(T, v) j k = if j = k then a k else 0
                          := congrFun this j
                        = 0, as desired
                          := ite_eq_right ‹j ≠ k›
    We have (ℳ(T, v)) is diagonal, and call this hdiag
      := this
    We claim that ∀ k, ℳ(T, v) k k = a k
      Let k ∈ Fin n
      By hcolumns, (fun i ↦ ℳ(T, v) i k) = (fun i ↦ if i = k then a k else 0)
        := hcolumns k
      Hence ℳ(T, v) k k = if k = k then a k else 0
                          := congrFun this k
                        = a k, as desired
                          := ite_eq_left rfl
    By hdiag, (ℳ(T, v)) is diagonal ∧ ∀ k, ℳ(T, v) k k = a k, as desired
      := ⟨hdiag, this⟩

Theorem eigenspace_membership (membership in an eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then v ∈ E(μ, T) ↔ T v = μ • v.
Proof
  Then v ∈ E(μ, T) ↔ T v = μ • v, as desired
    := Iff.rfl

Theorem eigenspace_scalar (eigenspaces are closed under scalar multiplication)
  Let μ, a ∈ F.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Suppose v ∈ E(μ, T).
  Then a • v ∈ E(μ, T).
Proof
  By eigenspace_subspace, E(μ, T) is a subspace of V
    := eigenspace_subspace μ T
  By this and 1.34, ∀ b : F, ∀ x ∈ E(μ, T), b • x ∈ E(μ, T)
    := ((subspace_iff _).mp this).2.2
  Hence a • v ∈ E(μ, T), as desired
    := this a v ‹v ∈ E(μ, T)›

Theorem eigenspace_sum (eigenspaces are closed under finite sums)
  Let X be a set.
  Let s : Finset X and w : X → V and μ ∈ F.
  Let T be a linear map from V to V.
  Suppose ∀ i ∈ s, w i ∈ E(μ, T).
  Then (∑ i ∈ s, w i) ∈ E(μ, T).
Proof
  By eigenspace_subspace, E(μ, T) is a subspace of V
    := eigenspace_subspace μ T
  By this and 1.34, 0 ∈ E(μ, T)
    := ((subspace_iff _).mp this).1
  By 1.34, ∀ x ∈ E(μ, T), ∀ y ∈ E(μ, T), x + y ∈ E(μ, T)
    := ((subspace_iff _).mp ‹Subspace E(μ, T)›).2.1
  Hence (∑ i ∈ s, w i) ∈ E(μ, T), as desired
    := Arta.Almanac.FiniteSums.sum_closed ‹(0 : V) ∈ E(μ, T)› this ‹∀ i ∈ s, w i ∈ E(μ, T)›

Theorem eigenspace_basis_at_dimension (a basis indexed by the dimension of its eigenspace)
  Let μ ∈ F.
  Let T be a linear map from V to V.
  Suppose ∃ n : ℕ, ∃ b : Fin n → V, b is a basis of E(μ, T).
  Then ∃ b : Fin (dim E(μ, T)) → V, b is a basis of E(μ, T).
Proof
  Choose n ∈ ℕ such that ∃ b : Fin n → V, b is a basis of E(μ, T)
    := ‹∃ n : ℕ, ∃ b : Fin n → V, IsBasis b E(μ, T)›
  Choose b ∈ Fin n → V such that b is a basis of E(μ, T)
    := ‹∃ b : Fin n → V, IsBasis b E(μ, T)›
  By dim_eq_length, dim E(μ, T) = n
    := dim_eq_length ‹IsBasis b E(μ, T)›
  Hence ∃ b : Fin (dim E(μ, T)) → V, b is a basis of E(μ, T), as desired
    := by rw [this]; exact ⟨b, ‹IsBasis b E(μ, T)›⟩

Theorem 5.55 diagonalizable_conditions (conditions equivalent to diagonalizability)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let m ∈ ℕ and μ : Fin m → F.
  Suppose μ lists the distinct eigenvalues of T.
  Then the following are equivalent:
    (a) T is diagonalizable;
    (b) ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧
      ∀ i, (v i) is an eigenvector of T;
    (c) sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum;
    (d) dim V = ∑ k, dim E(μ k, T).
Proof
  We have V is finite-dimensional, and call this hfinite
    := ‹IsFiniteDimensional V›
  We have μ lists the distinct eigenvalues of T, and call this hμ
    := ‹eigenvalues μ T›
  We claim that ∀ k, E(μ k, T) is a subspace of V
    Let k : Fin m
    Then E(μ k, T) is a subspace of V, as desired
      := eigenspace_subspace (μ k) T
  We have ∀ k, E(μ k, T) is a subspace of V, and call this hsubspaces
    := this
  First suppose (a) holds
    By 5.50, choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V ∧ (ℳ(T, v)) is diagonal
      := by rw [Diagonalizable] at this; exact this
    Choose v : Fin n → V such that v is a basis of V ∧ (ℳ(T, v)) is diagonal
      := ‹∃ v : Fin n → V, IsBasis v V ∧ (ℳ(T, v)) is diagonal›
    We have v is a basis of V ∧ (ℳ(T, v)) is diagonal, and call this hv
      := ‹IsBasis v V ∧ (ℳ(T, v)) is diagonal›
    By hv, ∀ k, T (v k) = ℳ(T, v) k k • v k, and call this heq
      := (diagonal_matrix_criterion T (fun k ↦ ℳ(T, v) k k) hv.1).mp ⟨hv.2, fun _ ↦ rfl⟩
    By hv, ∀ k, v k ≠ 0
      := independent_vectors_nonzero hv.1.1
    By heq and hv, ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a,
        proving that (a) implies (b)
      := ⟨n, v, hv.1, fun k ↦ ⟨ℳ(T, v) k k, this k, heq k⟩⟩

  Conversely, suppose (b) holds
    Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    Choose v : Fin n → V such that v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := ‹∃ v : Fin n → V, IsBasis v V ∧ ∀ i, ∃ a : F, eigenvector (v i) T a›
    We have v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a, and call this hv
      := ‹IsBasis v V ∧ ∀ i, ∃ a : F, eigenvector (v i) T a›
    By hv, ∀ k, ∃ a : F, T (v k) = a • v k
      := fun k ↦ ⟨(hv.2 k).choose, (hv.2 k).choose_spec.2⟩
    Choose a : Fin n → F such that ∀ k, T (v k) = a k • v k
      := Classical.axiomOfChoice this
    By hv, (ℳ(T, v)) is diagonal, proving that (b) implies (a)
      := ((diagonal_matrix_criterion T a hv.1).mpr ‹∀ k, T (v k) = a k • v k›).1

  Now suppose (b) holds
    Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := this
    Choose v : Fin n → V such that v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      := ‹∃ v : Fin n → V, IsBasis v V ∧ ∀ i, ∃ a : F, eigenvector (v i) T a›
    We have v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a, and call this hv
      := ‹IsBasis v V ∧ ∀ i, ∃ a : F, eigenvector (v i) T a›
    We claim that ∀ u : V, u ∈ sum_space (fun k ↦ E(μ k, T))
      Let u ∈ V
      By 2.28 and hv, ∃! c : Fin n → F, u = ∑ i, c i • v i
        := (isBasis_iff_unique v).mp hv.1 u
      Choose c : Fin n → F such that u = ∑ i, c i • v i
        := Arta.Almanac.Logic.unique_exists this
      We claim that ∀ i, ∃ k : Fin m, v i ∈ E(μ k, T)
        Let i : Fin n
        Choose a ∈ F such that (v i) is an eigenvector of T with eigenvalue a
          := hv.2 i
        By hμ, choose k : Fin m such that μ k = a
          := (hμ.2 a).mp ⟨v i, ‹eigenvector (v i) T a›⟩
        We have T (v i) = μ k • v i
          := by rw [‹μ k = a›]; exact ‹eigenvector (v i) T a›.2
        Hence v i ∈ E(μ k, T), as desired
          := (eigenspace_membership (μ k) T (v i)).mpr this
      Choose κ : Fin n → Fin m such that ∀ i, v i ∈ E(μ (κ i), T)
        := Classical.axiomOfChoice this
      Define w = fun k : Fin m ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ κ i = k), c i • v i
      We claim that ∀ k, w k ∈ E(μ k, T)
        Let k : Fin m
        Define fiber = fun i : Fin n ↦ κ i = k
        We claim that ∀ i ∈ Finset.univ.filter fiber, c i • v i ∈ E(μ k, T)
          Let i ∈ Finset.univ.filter fiber
          We have κ i = k
            := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ) (p := fiber) (x := i)).mp ‹i ∈ Finset.univ.filter fiber›).2
          Then v i ∈ E(μ k, T)
            := by rw [← this]; exact ‹∀ i, v i ∈ E(μ (κ i), T)› i
          Hence c i • v i ∈ E(μ k, T), as desired
            := eigenspace_scalar (μ := μ k) (a := c i) this
        Hence w k ∈ E(μ k, T), as desired
          := eigenspace_sum (μ := μ k) this
      We have ∀ k, w k ∈ E(μ k, T), and call this hw
        := this
      Then u = ∑ k, w k
        := by
          rw [‹u = ∑ i, c i • v i›]
          exact (Arta.Almanac.FiniteSums.sum_fiberwise Finset.univ κ (fun i ↦ c i • v i)).symm
      By hw, u ∈ sum_space (fun k ↦ E(μ k, T)), as desired
        := ⟨w, hw, this⟩
    Hence sum_space (fun k ↦ E(μ k, T)) = Set.univ
      := Arta.Almanac.Sets.eq_univ_of_forall this
    By 5.54 and hμ, sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum,
        proving that (b) implies (c)
      := ⟨this, (eigenspaces_direct_sum hμ.1 (fun k ↦ (hμ.2 _).mpr ⟨k, rfl⟩)).1⟩

  Now suppose (c) holds
    We have sum_space (fun k ↦ E(μ k, T)) = Set.univ ∧ (fun k ↦ E(μ k, T)) is a direct sum,
        and call this hc
      := this
    By 3.94, hfinite and hsubspaces, dim (sum_space (fun k ↦ E(μ k, T))) = ∑ k, dim E(μ k, T)
      := (direct_sum_iff_dim hfinite hsubspaces).mp hc.2
    By hc, dim V = ∑ k, dim E(μ k, T), proving that (c) implies (d)
      := by rw [hc.1] at this; exact this

  (5.56) Finally, suppose (d) holds; thus dim V = ∑ k, dim E(μ k, T)
    := this
    We claim that ∀ k, ∃ b : Fin (dim E(μ k, T)) → V, b is a basis of E(μ k, T)
      Let k : Fin m
      By hsubspaces, E(μ k, T) is a subspace of V
        := hsubspaces k
      By 2.25 and hfinite, (E(μ k, T)) is finite-dimensional
        := subspace_finite_dimensional hfinite this
      By finite_basis, ∃ n : ℕ, ∃ b : Fin n → V, b is a basis of E(μ k, T)
        := finite_basis this
      Hence ∃ b : Fin (dim E(μ k, T)) → V, b is a basis of E(μ k, T), as desired
        := eigenspace_basis_at_dimension this
    Choose e : (k : Fin m) → Fin (dim E(μ k, T)) → V such that ∀ k, (e k) is a basis of E(μ k, T)
      := Classical.axiomOfChoice this
    We have ∀ k, (e k) is a basis of E(μ k, T), and call this he
      := ‹∀ k, IsBasis (e k) E(μ k, T)›
    Define n = ∑ k, dim E(μ k, T)
    Define v = Arta.Almanac.FiniteSums.concat e
    We claim that ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a
      Let i : Fin (∑ k, dim E(μ k, T))
      Define k = (finSigmaFinEquiv.symm i).1
      Define j = (finSigmaFinEquiv.symm i).2
      Take (μ k)
      By he, (e k) is linearly independent
        := (he k).1
      Hence v i ≠ 0
        := independent_vectors_nonzero this j
      By he, (e k) is a basis of E(μ k, T)
        := he k
      Hence v i ∈ E(μ k, T)
        := basis_vectors_mem this j
      Then T (v i) = μ k • v i
        := (eigenspace_membership (μ k) T (v i)).mp this
      Hence (v i) is an eigenvector of T with eigenvalue (μ k), as desired
        := ⟨‹v i ≠ 0›, this⟩
    By 5.56, (∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a) ∧
        dim V = ∑ k, dim E(μ k, T), and call this hv
      := ⟨this, «5.56»⟩
    We claim that v is linearly independent
      Let a : Fin (∑ k, dim E(μ k, T)) → F
      Suppose (∑ i, a i • v i) = 0, and call this ha
      Define u = fun k : Fin m ↦ ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • e k j
      We claim that ∀ k, u k ∈ E(μ k, T)
        Let k : Fin m
        We claim that ∀ j : Fin (dim E(μ k, T)), a (finSigmaFinEquiv ⟨k, j⟩) • e k j ∈ E(μ k, T)
          Let j : Fin (dim E(μ k, T))
          By he, (e k) is a basis of E(μ k, T)
            := he k
          Hence e k j ∈ E(μ k, T)
            := basis_vectors_mem this j
          Hence a (finSigmaFinEquiv ⟨k, j⟩) • e k j ∈ E(μ k, T), as desired
            := eigenspace_scalar (μ := μ k) (a := a (finSigmaFinEquiv ⟨k, j⟩)) this
        Hence u k ∈ E(μ k, T), as desired
          := eigenspace_sum (μ := μ k) (fun j _ ↦ this j)
      We have ∀ k, u k ∈ E(μ k, T), and call this hmembers
        := this
      By ha, (∑ k, u k) = 0, and call this hu
        := by rw [← ha]; exact (Arta.Almanac.FiniteSums.sum_concat_smul e a).symm
      We claim that ∀ k, T (u k) = μ k • u k
        Let k : Fin m
        By hmembers, u k ∈ E(μ k, T)
          := hmembers k
        Hence T (u k) = μ k • u k, as desired
          := (eigenspace_membership (μ k) T (u k)).mp this
      By eigenvectors_zero, hμ and hu, ∀ k, u k = 0
        := eigenvectors_zero hμ.1 this hu
      Let i : Fin (∑ k, dim E(μ k, T))
      We have a i = a (finSigmaFinEquiv (finSigmaFinEquiv.symm i))
        := by rw [Arta.Almanac.FiniteSets.apply_inverse finSigmaFinEquiv i]
      We have u (finSigmaFinEquiv.symm i).1 = 0
        := ‹∀ k, u k = 0› (finSigmaFinEquiv.symm i).1
      By he, a (finSigmaFinEquiv (finSigmaFinEquiv.symm i)) = 0
        := (he (finSigmaFinEquiv.symm i).1).1 _ this (finSigmaFinEquiv.symm i).2
      Hence a i = 0, as desired
        := ‹a i = a (finSigmaFinEquiv (finSigmaFinEquiv.symm i))›.trans this
    Hence v is linearly independent, and call this hind
      := this
    By hfinite and hind, v is a basis of V, and call this hb
      := isBasis_of_linIndep hfinite hv.2.symm hind
    By hb and hv, ∃ n : ℕ, ∃ v : Fin n → V, v is a basis of V ∧ ∀ i, ∃ a : F, (v i) is an eigenvector of T with eigenvalue a,
        proving that (d) implies (b)
      := ⟨n, v, hb, hv.1⟩


Theorem 5.58 diagonalizable_of_eigenvalues (enough eigenvalues implies diagonalizability)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let μ : Fin (dim V) → F.
  Suppose μ is injective.
  Suppose ∀ k, (μ k) is an eigenvalue of T.
  Then T is diagonalizable.
Proof
  Choose v : Fin (dim V) → V such that
      ∀ k, (v k) is an eigenvector of T with eigenvalue (μ k)
    := Classical.axiomOfChoice ‹∀ k, eigenvalue (μ k) T›
  We have v is linearly independent
    := eigenvectors_linIndep ‹Function.Injective μ›
      ‹∀ k, eigenvector (v k) T (μ k)›
  By 2.38, v is a basis of V
    := isBasis_of_linIndep ‹IsFiniteDimensional V› rfl this
  We have v is a basis of V, and call this hv
    := this
  We claim that ∀ k, T (v k) = μ k • v k
    Let k ∈ Fin (dim V)
    Then T (v k) = μ k • v k, as desired
      := (‹∀ k, eigenvector (v k) T (μ k)› k).2
  By diagonal_matrix_criterion and hv, (ℳ(T, v)) is diagonal
    := ((diagonal_matrix_criterion T μ hv).mpr this).1
  By hv, T is diagonalizable, as desired
    := ⟨dim V, v, hv, this⟩

Theorem direct_sum_decomposition (decomposition into two summands)
  Let U, W ⊆ V.
  Suppose sum_space ![U, W] = Set.univ.
  Let x ∈ V.
  Then ∃ u ∈ U, ∃ w ∈ W, x = u + w.
Proof
  Because sum_space ![U, W] = Set.univ, x ∈ sum_space ![U, W]
    := by rw [‹sum_space ![U, W] = Set.univ›]; exact True.intro
  Choose c : Fin 2 → V such that (∀ k, c k ∈ (![U, W] : Fin 2 → Set V) k) ∧ x = ∑ k, c k
    := this
  By Arta.Almanac.FiniteSums.sum_two, x = c 0 + c 1
    := by
      rw [‹(∀ k, c k ∈ (![U, W] : Fin 2 → Set V) k) ∧ x = ∑ k, c k›.2]
      exact Arta.Almanac.FiniteSums.sum_two c
  Then ∃ u ∈ U, ∃ w ∈ W, x = u + w, as desired
    := ⟨c 0, ‹(∀ k, c k ∈ (![U, W] : Fin 2 → Set V) k) ∧ x = ∑ k, c k›.1 0,
      c 1, ‹(∀ k, c k ∈ (![U, W] : Fin 2 → Set V) k) ∧ x = ∑ k, c k›.1 1, this⟩

Theorem basis_of_two_summands (adjoining bases of complementary subspaces)
  Suppose V is finite-dimensional.
  Let U, W ⊆ V.
  Suppose U is a subspace of V.
  Suppose W is a subspace of V.
  Suppose sum_space ![U, W] = Set.univ.
  Suppose (![U, W]) is a direct sum.
  Let n, m ∈ ℕ and u : Fin n → V and w : Fin m → V.
  Suppose u is a basis of U.
  Suppose w is a basis of W.
  Then (the list u 0, …, u (n - 1), w 0, …, w (m - 1)) is a basis of V.
Proof
  Define v = the list u 0, …, u (n - 1), w 0, …, w (m - 1)
  We claim that ∀ x : V, x ∈ span v
    Let x ∈ V
    By direct_sum_decomposition, choose y ∈ U such that ∃ z ∈ W, x = y + z
      := direct_sum_decomposition ‹sum_space ![U, W] = Set.univ› x
    Choose z ∈ W such that x = y + z
      := ‹y ∈ U ∧ ∃ z ∈ W, x = y + z›.2
    Because u is a basis of U, y ∈ span u
      := by rw [‹u is a basis of U›.2]; exact ‹y ∈ U ∧ ∃ z ∈ W, x = y + z›.1
    Choose a : Fin n → F such that y = ∑ k, a k • u k
      := this
    Because w is a basis of W, z ∈ span w
      := by rw [‹w is a basis of W›.2]; exact ‹z ∈ W ∧ x = y + z›.1
    Choose b : Fin m → F such that z = ∑ k, b k • w k
      := this
    By Arta.Almanac.FiniteSums.sum_append_coefficients,
        (∑ k, (Fin.append a b) k • v k) =
          (∑ k, a k • u k) + ∑ k, b k • w k
      := Arta.Almanac.FiniteSums.sum_append_coefficients u w a b
    Then x = ∑ k, (Fin.append a b) k • v k
      := by
        rw [this, ← ‹y = ∑ k, a k • u k›, ← ‹z = ∑ k, b k • w k›]
        exact ‹z ∈ W ∧ x = y + z›.2
    Hence x ∈ span v, as desired
      := ⟨Fin.append a b, this⟩
  Then v spans V
    := Arta.Almanac.Sets.eq_univ_of_forall this
  By Arta.Almanac.FiniteSets.forall_two, ∀ k, ((![U, W] : Fin 2 → Set V) k) is a subspace of V
    := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹U is a subspace of V›, ‹W is a subspace of V›⟩
  By 3.94, dim (sum_space ![U, W]) = ∑ k, dim ((![U, W] : Fin 2 → Set V) k)
    := (direct_sum_iff_dim ‹V is finite-dimensional› this).mp ‹(![U, W]) is a direct sum›
  Because sum_space ![U, W] = Set.univ, dim V = dim U + dim W
    := by rw [← ‹sum_space ![U, W] = Set.univ›, this]; exact Arta.Almanac.FiniteSums.sum_two _
  By dim_eq_length, n + m = dim V
    := by rw [this, dim_eq_length ‹u is a basis of U›, dim_eq_length ‹w is a basis of W›]
  By 2.42, v is a basis of V, as desired
    := isBasis_of_span ‹V is finite-dimensional› ‹Spans v V› this

Lemma diagonal_basis_of_summands (adjoining diagonalizing bases of complementary subspaces)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let a ∈ F and U, N ⊆ V.
  Suppose U is a subspace of V.
  Suppose N is a subspace of V.
  Suppose U is invariant under T.
  Suppose sum_space ![U, N] = Set.univ.
  Suppose (![U, N]) is a direct sum.
  Suppose (T|_U) is diagonalizable.
  Suppose ∀ x ∈ N, T x = a • x.
  Then T is diagonalizable.
Proof
  Choose m ∈ ℕ such that ∃ u : Fin m → U,
      u is a basis of U ∧ (ℳ((T|_U), u)) is diagonal
    := ‹Diagonalizable (T|_U)›
  Choose u : Fin m → U such that
      u is a basis of U ∧ (ℳ((T|_U), u)) is diagonal
    := this
  Define μ = diagonal ℳ((T|_U), u)
  By diagonal_matrix_criterion, ∀ j, (T|_U) (u j) = μ j • u j
    := (diagonal_matrix_criterion (T|_U) μ
      ‹IsBasis u U ∧ diagonal_matrix ℳ((T|_U), u)›.1).mp
      ⟨‹IsBasis u U ∧ diagonal_matrix ℳ((T|_U), u)›.2, fun _ ↦ rfl⟩
  We claim that ∀ j, T (u j) = μ j • u j
    Let j ∈ Fin m
    By restrictOp, T (u j) = (T|_U) (u j)
      := (restrictOp_spec (T := T) (U := U) ‹Subspace U› ‹invariant_subspace U T› (u j)).symm
    Then T (u j) = μ j • u j
      := by rw [‹∀ j, (T|_U) (u j) = μ j • u j› j] at this; exact this
  By carrier_basis_in_subspace, (fun j ↦ (u j : V)) is a basis of U
    := carrier_basis_in_subspace U ‹Subspace U›
      ‹IsBasis u U ∧ diagonal_matrix ℳ((T|_U), u)›.1
  By 2.25, N is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace N›
  Choose n ∈ ℕ such that ∃ w : Fin n → V, w is a basis of N using finite_basis
    := finite_basis ‹IsFiniteDimensional N›
  Choose w : Fin n → V such that w is a basis of N
    := this
  Define b = fun j ↦ (u j : V)
  Define v = the list b 0, …, b (m - 1), w 0, …, w (n - 1)
  Define ν = Fin.append μ (fun _ : Fin n ↦ a)
  By basis_of_two_summands, v is a basis of V
    := basis_of_two_summands ‹IsFiniteDimensional V› ‹Subspace U› ‹Subspace N›
      ‹sum_space ![U, N] = Set.univ› ‹direct_sum ![U, N]› ‹IsBasis b U› ‹IsBasis w N›
  We claim that ∀ j : Fin m, T (v (Fin.castAdd n j)) = ν (Fin.castAdd n j) • v (Fin.castAdd n j)
    Let j ∈ Fin m
    By Arta.Almanac.FiniteSets.append_left, T (v (Fin.castAdd n j)) = ν (Fin.castAdd n j) • v (Fin.castAdd n j)
      := by simp only [v, ν, Arta.Almanac.FiniteSets.append_left]; exact ‹∀ j, T (u j) = μ j • (u j : V)› j
  We claim that ∀ j : Fin n, T (v (Fin.natAdd m j)) = ν (Fin.natAdd m j) • v (Fin.natAdd m j)
    Let j ∈ Fin n
    By basis_vectors_mem, w j ∈ N
      := basis_vectors_mem ‹IsBasis w N› j
    We have T (w j) = a • w j
      := ‹∀ x ∈ N, T x = a • x› (w j) this
    By Arta.Almanac.FiniteSets.append_right, T (v (Fin.natAdd m j)) = ν (Fin.natAdd m j) • v (Fin.natAdd m j)
      := by simp only [v, ν, Arta.Almanac.FiniteSets.append_right]; exact this
  By Arta.Almanac.FiniteSets.forall_append_indices, ∀ j, T (v j) = ν j • v j
    := Arta.Almanac.FiniteSets.forall_append_indices
      ‹∀ j : Fin m, T (v (Fin.castAdd n j)) = ν (Fin.castAdd n j) • v (Fin.castAdd n j)› this
  By diagonal_matrix_criterion, (ℳ(T, v)) is diagonal
    := ((diagonal_matrix_criterion T ν ‹IsBasis v V›).mpr this).1
  Then T is diagonalizable, as desired
    := ⟨m + n, v, ‹IsBasis v V›, this⟩

Lemma diagonalizable_of_distinct_factors (an annihilating product of distinct factors gives a diagonal basis)
  Let l ∈ List F.
  Suppose l.Nodup.
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Suppose (fun z : F ↦ (l.map (fun a ↦ z - a)).prod)(T) = 0.
  Then T is diagonalizable.
Proof
  We use induction on l, for every V
  Case nil
    By one_annihilator_zero_space, ∀ x : V, x = 0
      := one_annihilator_zero_space ‹(fun _ : F ↦ (1 : F))(T) = 0›
    By Arta.Almanac.Sets.eq_univ_of_forall, ({0} : Set V) = Set.univ
      := Arta.Almanac.Sets.eq_univ_of_forall this
    By zero_space_basis, (fun _ : Fin 0 ↦ 0) is a basis of V
      := by rw [← this]; exact zero_space_basis
    We claim that (ℳ(T, fun _ : Fin 0 ↦ 0)) is diagonal
      Let j, k ∈ Fin 0
      Suppose j ≠ k
      Then ℳ(T, fun _ : Fin 0 ↦ 0) j k = 0
        := Fin.elim0 j
    Then T is diagonalizable, as desired
      := ⟨0, fun _ ↦ 0, ‹IsBasis (fun _ : Fin 0 ↦ 0) V›, this⟩
  Case cons a l
    We have a ∉ l ∧ l.Nodup
      := List.nodup_cons.mp ‹(a :: l).Nodup›
    Define D = T - a • I
    Define U = range D
    Define N = null D
    Define q = fun z : F ↦ (l.map (fun b ↦ z - b)).prod
    By 3.18, U is a subspace of V
      := range_subspace D
    By 3.13, N is a subspace of V
      := null_subspace D
    By shifted_range_invariant, U is invariant under T
      := shifted_range_invariant T a
    By 2.25, U is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
    By finite_subspace_carrier, (Set.univ : Set U) is finite-dimensional
      := finite_subspace_carrier ‹Subspace U› ‹IsFiniteDimensional U›
    By product_zero_on_shifted_range, ∀ u ∈ U, q(T) u = 0
      := product_zero_on_shifted_range
        ‹(fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod)(T) = 0›
    By linear_factors_polynomial, q is a polynomial
      := linear_factors_polynomial l
    By polynomial_zero_restriction, q(T|_U) = 0
      := polynomial_zero_restriction ‹Subspace U› ‹invariant_subspace U T› this
        ‹∀ u ∈ U, q(T) u = 0›
    By the induction hypothesis, (T|_U) is diagonalizable
      := ih (V := U) (T := (T|_U)) ‹a ∉ l ∧ l.Nodup›.2
        ‹IsFiniteDimensional (Set.univ : Set U)› this
    We claim that ∀ x ∈ N, T x = a • x
      Let x ∈ V
      Suppose x ∈ N
      We have D x = 0
        := this
      By shifted_operator_apply, T x - a • x = 0
        := by rw [← shifted_operator_apply T a x]; exact this
      By sub_eq_zero, T x = a • x
        := (sub_eq_zero _ _).mp this
    By list_linear_product_nonzero, q a ≠ 0
      := list_linear_product_nonzero ‹a ∉ l ∧ l.Nodup›.1
    We claim that ∀ x ∈ U ∩ N, x = 0
      Let x ∈ V
      Suppose x ∈ U ∩ N
      We have T x = a • x
        := ‹∀ x ∈ N, T x = a • x› x ‹x ∈ U ∩ N›.2
      By linear_factors_polynomial, q is a polynomial
        := linear_factors_polynomial l
      By polynomial_eigenvector, q(T) x = q a • x
        := polynomial_eigenvector ‹T x = a • x› this
      We have q a • x = 0
        := by rw [← this]; exact ‹∀ u ∈ U, q(T) u = 0› x ‹x ∈ U ∩ N›.1
      Suppose for a contradiction that x ≠ 0
      By scalar_times_nonzero, q a = 0
        := scalar_times_nonzero ‹x ≠ 0› ‹q a • x = 0›
      This is a contradiction
    We have 0 ∈ U ∩ N
      := ⟨‹Subspace U›.2.2.1, ‹Subspace N›.2.2.1⟩
    By Arta.Almanac.Sets.equal_singleton, U ∩ N = {0}
      := (Arta.Almanac.Sets.equal_singleton (U ∩ N) 0).mpr ⟨this, ‹∀ x ∈ U ∩ N, x = 0›⟩
    By 1.46, (![U, N]) is a direct sum
      := (direct_sum_two_iff ‹Subspace U› ‹Subspace N›).mpr this
    By Arta.Almanac.FiniteSets.forall_two, ∀ k, ((![U, N] : Fin 2 → Set V) k) is a subspace of V
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹Subspace U›, ‹Subspace N›⟩
    By 3.94, dim (sum_space ![U, N]) = ∑ k, dim ((![U, N] : Fin 2 → Set V) k)
      := (direct_sum_iff_dim ‹IsFiniteDimensional V› this).mp ‹direct_sum ![U, N]›
    By Arta.Almanac.FiniteSums.sum_two, dim (sum_space ![U, N]) = dim U + dim N
      := by rw [this]; exact Arta.Almanac.FiniteSums.sum_two _
    By 3.21, dim V = dim N + dim U
      := (fundamental_theorem ‹IsFiniteDimensional V› D).2
    We have dim (sum_space ![U, N]) = dim V
      := by omega
    By 1.40, (sum_space ![U, N]) is a subspace of V
      := (sum_smallest ‹∀ k, Subspace ((![U, N] : Fin 2 → Set V) k)›).1
    By 2.39, sum_space ![U, N] = Set.univ
      := eq_univ_of_dim_eq ‹IsFiniteDimensional V› this
        ‹dim (sum_space ![U, N]) = dim V›
    By diagonal_basis_of_summands, T is diagonalizable, as desired
      := diagonal_basis_of_summands ‹IsFiniteDimensional V›
        ‹Subspace U› ‹Subspace N› ‹invariant_subspace U T› ‹sum_space ![U, N] = Set.univ›
        ‹direct_sum ![U, N]› ‹Diagonalizable (T|_U)› ‹∀ x ∈ N, T x = a • x›

Theorem minimalPolynomial_monic (the minimal polynomial is monic)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (minimalPolynomial T) is monic.
Proof
  By 5.24, (minimalPolynomial T) is monic, as desired
    := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).1

Theorem 5.62 diagonalizable_iff (necessary and sufficient condition for diagonalizability)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then T is diagonalizable ↔ ∃ m : ℕ, ∃ μ : Fin m → F,
    μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k).
Proof
  First suppose T is diagonalizable
    Choose n ∈ ℕ such that ∃ v : Fin n → V,
        v is a basis of V ∧ (ℳ(T, v)) is diagonal
      := this
    Choose v : Fin n → V such that v is a basis of V ∧ (ℳ(T, v)) is diagonal
      := this
    Define α = diagonal ℳ(T, v)
    By diagonal_matrix_criterion, ∀ j, T (v j) = α j • v j
      := (diagonal_matrix_criterion T α ‹IsBasis v V ∧ diagonal_matrix ℳ(T, v)›.1).mp
        ⟨‹IsBasis v V ∧ diagonal_matrix ℳ(T, v)›.2, fun _ ↦ rfl⟩
    Choose m ∈ ℕ such that ∃ μ : Fin m → F,
        μ is injective ∧ ∀ a, (∃ j, α j = a) ↔ ∃ k, μ k = a using Arta.Almanac.FiniteSets.enumerate_values
      := Arta.Almanac.FiniteSets.enumerate_values α
    Choose μ : Fin m → F such that
        μ is injective ∧ ∀ a, (∃ j, α j = a) ↔ ∃ k, μ k = a
      := this
    Define q = fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod
    By linear_factors_polynomial, q is a polynomial
      := linear_factors_polynomial (List.ofFn μ)
    We claim that ∀ j, q(T) (v j) = 0
      Let j ∈ Fin n
      We have ∃ k, μ k = α j
        := (‹Function.Injective μ ∧ ∀ a, (∃ j, α j = a) ↔ ∃ k, μ k = a›.2 (α j)).mp ⟨j, rfl⟩
      By scalar_product_zero, (∏ k, (α j - μ k)) = 0
        := (scalar_product_zero μ (α j)).mpr this
      By scalar_product_ofFn, q (α j) = 0
        := by rw [← this]; exact scalar_product_ofFn μ (α j)
      We have T (v j) = α j • v j
        := ‹∀ j, T (v j) = α j • v j› j
      By polynomial_eigenvector, q(T) (v j) = q (α j) • v j
        := polynomial_eigenvector this ‹PolynomialFunction q›
      By 1.30, q(T) (v j) = 0
        := by rw [this, ‹q (α j) = 0›, zero_smul]
    We claim that ∀ x : V, q(T) x = (0 : LinearMap V V) x
      Let x ∈ V
      We have x ∈ span v
        := by rw [‹IsBasis v V ∧ diagonal_matrix ℳ(T, v)›.1.2]; exact True.intro
      By operator_zero_on_span, q(T) x = 0
        := operator_zero_on_span ‹∀ j, q(T) (v j) = 0› x this
      By map_zero, q(T) x = (0 : LinearMap V V) x
        := by rw [this]; exact (map_zero_spec x).symm
    By operators_equal, q(T) = 0
      := operators_equal this
    By 5.29, choose s : F → F such that
        s is a polynomial ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z
      := (polyApply_eq_zero_iff ‹IsFiniteDimensional V› T ‹PolynomialFunction q›).mp this
    By minimalPolynomial_monic, (minimalPolynomial T) is monic
      := minimalPolynomial_monic ‹IsFiniteDimensional V› T
    We claim that ∀ z : F, (∏ k, (z - μ k)) = minimalPolynomial T z ⋅ s z
      Let z ∈ F
      By scalar_product_ofFn, (∏ k, (z - μ k)) = minimalPolynomial T z ⋅ s z
        := by
          rw [← scalar_product_ofFn μ z]
          exact ‹PolynomialFunction s ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z›.2 z
    By monic_divisor_distinct_linear_factors, ∃ r : ℕ, ∃ ν : Fin r → F,
        ν is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - ν k), as desired
      := monic_divisor_distinct_linear_factors
        ‹Function.Injective μ ∧ ∀ a, (∃ j, α j = a) ↔ ∃ k, μ k = a›.1
        ‹monic (minimalPolynomial T)›
        ‹PolynomialFunction s ∧ ∀ z : F, q z = minimalPolynomial T z ⋅ s z›.1 this
  Conversely, suppose ∃ m : ℕ, ∃ μ : Fin m → F,
      μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
    Choose m ∈ ℕ such that ∃ μ : Fin m → F,
        μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
      := this
    Choose μ : Fin m → F such that
        μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
      := this
    We claim that ∀ z : F, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod
      Let z ∈ F
      By scalar_product_ofFn, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod
        := by rw [‹Function.Injective μ ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)›.2 z,
          scalar_product_ofFn μ z]
    By 5.24, (minimalPolynomial T)(T) = 0
      := ((minimalPolynomial_spec T).1 ‹IsFiniteDimensional V›).2.1
    We have minimalPolynomial T = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)
      := funext ‹∀ z : F, minimalPolynomial T z = ((List.ofFn μ).map (fun a ↦ z - a)).prod›
    By minimalPolynomial_polynomial, (minimalPolynomial T) is a polynomial
      := minimalPolynomial_polynomial ‹IsFiniteDimensional V› T
    By linear_factors_polynomial,
        (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod) is a polynomial
      := linear_factors_polynomial (List.ofFn μ)
    We have (minimalPolynomial T)(T) = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)(T)
        using polynomialEvaluation_congr
      := polynomialEvaluation_congr T ‹PolynomialFunction (minimalPolynomial T)› this
        ‹minimalPolynomial T = (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)›
    We have (fun z : F ↦ ((List.ofFn μ).map (fun a ↦ z - a)).prod)(T) = 0, and call this annihilates
      := by rw [← this]; exact ‹(minimalPolynomial T)(T) = 0›
    We have (List.ofFn μ).Nodup using Arta.Almanac.FiniteSets.distinct_enumeration
      := Arta.Almanac.FiniteSets.distinct_enumeration
        ‹Function.Injective μ ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)›.1
    By diagonalizable_of_distinct_factors and annihilates, T is diagonalizable, as desired
      := diagonalizable_of_distinct_factors (l := List.ofFn μ) this
        ‹IsFiniteDimensional V›
        annihilates

Theorem 5.65 diagonalizable_restrict (restriction of diagonalizable operator to invariant subspace)
  Let T be a linear map from V to V.
  Let U ⊆ V.
  Suppose T is diagonalizable.
  Suppose U is a subspace of V.
  Suppose U is invariant under T.
  Then (T|_U) is diagonalizable.
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V,
      v is a basis of V ∧ (ℳ(T, v)) is diagonal
    := ‹Diagonalizable T›
  Choose v : Fin n → V such that v is a basis of V ∧ (ℳ(T, v)) is diagonal
    := this
  We have V is finite-dimensional
    := ⟨n, v, ‹IsBasis v V ∧ diagonal_matrix ℳ(T, v)›.1.2⟩
  By 5.62, choose m ∈ ℕ such that ∃ μ : Fin m → F,
      μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
    := (diagonalizable_iff ‹IsFiniteDimensional V› T).mp ‹Diagonalizable T›
  Choose μ : Fin m → F such that
      μ is injective ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)
    := this
  By 5.31, choose s : F → F such that s is a polynomial ∧
      ∀ z : F, minimalPolynomial T z = minimalPolynomial (T|_U) z ⋅ s z
    := minimalPolynomial_restrict_multiple ‹IsFiniteDimensional V›
      ‹Subspace U› ‹invariant_subspace U T›
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By finite_subspace_carrier, (Set.univ : Set U) is finite-dimensional
    := finite_subspace_carrier ‹Subspace U› ‹IsFiniteDimensional U›
  By minimalPolynomial_monic, (minimalPolynomial (T|_U)) is monic
    := minimalPolynomial_monic ‹IsFiniteDimensional (Set.univ : Set U)› (T|_U)
  We claim that ∀ z : F, (∏ k, (z - μ k)) = minimalPolynomial (T|_U) z ⋅ s z
    Let z ∈ F
    Then (∏ k, (z - μ k)) = minimalPolynomial (T|_U) z ⋅ s z
      := by
        rw [← ‹Function.Injective μ ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)›.2 z]
        exact ‹PolynomialFunction s ∧ ∀ z : F, minimalPolynomial T z = minimalPolynomial (T|_U) z ⋅ s z›.2 z
  By monic_divisor_distinct_linear_factors, ∃ r : ℕ, ∃ ν : Fin r → F,
      ν is injective ∧ ∀ z : F, minimalPolynomial (T|_U) z = ∏ k, (z - ν k)
    := monic_divisor_distinct_linear_factors
      ‹Function.Injective μ ∧ ∀ z : F, minimalPolynomial T z = ∏ k, (z - μ k)›.1
      ‹monic (minimalPolynomial (T|_U))›
      ‹PolynomialFunction s ∧ ∀ z : F, minimalPolynomial T z = minimalPolynomial (T|_U) z ⋅ s z›.1 this
  By 5.62, (T|_U) is diagonalizable, as desired
    := (diagonalizable_iff ‹IsFiniteDimensional (Set.univ : Set U)› (T|_U)).mpr this

Definition 5.66 gershgorinDisk (Gershgorin disks)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and j : Fin n.
  Define gershgorinDisk T v j = {z : F | ‖z - ℳ(T, v) j j‖ ≤
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), ‖ℳ(T, v) j k‖}.

Theorem 5.67 gershgorin (Gershgorin disk theorem)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then ∀ μ : F, μ is an eigenvalue of T → ∃ j, μ ∈ gershgorinDisk T v j.
Proof
  We have v is a basis of V, and call this hv
    := ‹IsBasis v V›
  Let μ ∈ F
  Suppose μ is an eigenvalue of T
  Choose w ∈ V such that w ≠ 0 ∧ T w = μ • w
    := ‹eigenvalue μ T›
  Define c = vectorMatrix w v
  Define A = ℳ(T, v)
  (5.68) By 3.73 and hv, w = ∑ k, c k • v k
    := (vectorMatrix_spec w v).1 hv
  We claim that ∃ k, c k ≠ 0
    Suppose not
    We claim that ∀ k, c k = 0
      Let k ∈ Fin n
      Suppose not
      Then ∃ k, c k ≠ 0
        := ⟨k, this⟩
      This is a contradiction
    We claim that ∀ k, c k • v k = 0
      Let k ∈ Fin n
      By 1.30, c k • v k = 0, as desired
        := by rw [‹∀ k, c k = 0› k, zero_smul (v k)]
    By 5.68, w = ∑ k, c k • v k
                 := «5.68»
               = ∑ _k : Fin n, 0
                 := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, c k • v k = 0› k)
               = 0
                 := Arta.Almanac.FiniteSums.sum_zero Finset.univ
    This is a contradiction
  By nonzero_maximal_coordinate, choose j ∈ Fin n such that
      0 < ‖c j‖ ∧ ∀ k, ‖c k‖ ≤ ‖c j‖
    := nonzero_maximal_coordinate this
  We have 0 < ‖c j‖ ∧ ∀ k, ‖c k‖ ≤ ‖c j‖, and call this hmax
    := ‹0 < ‖c j‖ ∧ ∀ k, ‖c k‖ ≤ ‖c j‖›
  Define b = fun k ↦ μ ⋅ c k
  We claim that ∀ k, μ • (c k • v k) = b k • v k
    Let k ∈ Fin n
    Then μ • (c k • v k) = b k • v k, as desired
      := (VectorSpace.scalar_associativity μ (c k) (v k)).symm
  By 1.31, μ • (0 : V) = 0
    := smul_zero μ
  We have ∀ x y : V, μ • (x + y) = μ • x + μ • y
    := VectorSpace.distributivity_over_vectors μ
  By 5.68, μ • w = μ • ∑ k, c k • v k
                   := by rw [«5.68»]
                 = ∑ k, μ • (c k • v k)
                   := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun x ↦ μ • x) _ ‹μ • (0 : V) = 0› this
                 = ∑ k, b k • v k
                   := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, μ • (c k • v k) = b k • v k› k)
  Then T w = ∑ k, b k • v k, and call this hscaled
    := ‹w ≠ 0 ∧ T w = μ • w›.2.trans this
  By 3.76 and hv, vectorMatrix (T w) v = matrix_vec A c
    := matrixOf_mulVec T w hv hv
  We claim that ∀ k, vectorMatrix (T w) v k • v k = matrix_vec A c k • v k
    Let k ∈ Fin n
    Then vectorMatrix (T w) v k • v k = matrix_vec A c k • v k, as desired
      := by rw [‹vectorMatrix (T w) v = matrix_vec A c›]
  (5.70) By 3.73 and hv, T w = ∑ k, matrix_vec A c k • v k
    := by
      rw [(vectorMatrix_spec (T w) v).1 hv]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By 2.28 and hv, ∃! a : Fin n → F, T w = ∑ k, a k • v k
    := (isBasis_iff_unique v).mp hv (T w)
  By hscaled and 5.70, b = matrix_vec A c
    := Arta.Almanac.Logic.unique_equal this hscaled «5.70»
  Then μ ⋅ c j = ∑ k, A j k ⋅ c k
    := congrFun this j
  Define others = Finset.univ.filter (fun k : Fin n ↦ k ≠ j)
  By scalar_sum_except_index, μ ⋅ c j = (∑ k ∈ others, A j k ⋅ c k) + A j j ⋅ c j
    := by rw [this]; exact (scalar_sum_except_index (fun k ↦ A j k ⋅ c k) j).symm
  We have (μ - A j j) ⋅ c j = μ ⋅ c j - A j j ⋅ c j
    := by ring
  Then (μ - A j j) ⋅ c j = ∑ k ∈ others, A j k ⋅ c k
    := by rw [this, ‹μ ⋅ c j = (∑ k ∈ others, A j k ⋅ c k) + A j j ⋅ c j›]; ring
  By scalar_norm_product,
      ‖μ - A j j‖ ⋅ ‖c j‖ = ‖∑ k ∈ others, A j k ⋅ c k‖
    := by rw [← scalar_norm_product (μ - A j j) (c j), this]
  By scalar_norm_sum, ‖μ - A j j‖ ⋅ ‖c j‖ ≤ ∑ k ∈ others, ‖A j k ⋅ c k‖
    := by rw [this]; exact scalar_norm_sum others (fun k ↦ A j k ⋅ c k)
  We have ‖μ - A j j‖ ⋅ ‖c j‖ ≤ ∑ k ∈ others, ‖A j k ⋅ c k‖, and call this hsum
    := this
  We claim that ∀ k ∈ others, ‖A j k ⋅ c k‖ ≤ ‖c j‖ ⋅ ‖A j k‖
    Let k ∈ others
    By scalar_norm_nonnegative, 0 ≤ ‖A j k‖
      := scalar_norm_nonnegative (A j k)
    By scalar_norm_product, ‖A j k ⋅ c k‖ = ‖A j k‖ ⋅ ‖c k‖
      := scalar_norm_product (A j k) (c k)
    By hmax, ‖A j k ⋅ c k‖ ≤ ‖c j‖ ⋅ ‖A j k‖, as desired
      := by nlinarith [hmax.2 k, ‹0 ≤ ‖A j k‖›]
  By real_finite_sum_monotone,
      (∑ k ∈ others, ‖A j k ⋅ c k‖) ≤ ∑ k ∈ others, ‖c j‖ ⋅ ‖A j k‖
    := real_finite_sum_monotone this
  Define magnitudes = fun k ↦ ‖A j k‖
  By Arta.Almanac.FiniteSums.mul_sum,
      (∑ k ∈ others, ‖A j k ⋅ c k‖) ≤ ‖c j‖ ⋅ ∑ k ∈ others, ‖A j k‖
    := by rw [Arta.Almanac.FiniteSums.mul_sum others magnitudes ‖c j‖]; exact this
  By hmax and hsum, ‖μ - A j j‖ ≤ ∑ k ∈ others, ‖A j k‖
    := by nlinarith [hmax.1]
  Hence ∃ j, μ ∈ gershgorinDisk T v j, as desired
    := ⟨j, this⟩

end Corpus.Axler
