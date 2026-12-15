import Corpus.Axler.Ch7D

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field
open scoped BigOperators Classical

open Arta.Almanac.Identifications

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂";
-- with 1.6, line 731: "Throughout this book, 𝐅 stands for either 𝐑 or 𝐂."
Throughout, we think of ℝ as a subfield of F.
Throughout, let V be an inner product space over F.
Throughout, let W be an inner product space over F.

Theorem 7.64 adjoint_comp_self_properties (properties of the adjoint times the map)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) (adjoint T ⋅ T) is positive;
    (b) null (adjoint T ⋅ T) = null T;
    (c) range (adjoint T ⋅ T) = range (adjoint T);
    (d) dim (range T) = dim (range (adjoint T)) ∧
      dim (range (adjoint T)) = dim (range (adjoint T ⋅ T)).
Proof of (a), (b), (c) and (d)
  (a) We have adjoint (adjoint T) = T using 7.5
    := (adjoint_properties (U := V)
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional V› T).2.2.1
  We have adjoint (adjoint T ⋅ T) = adjoint T ⋅ adjoint (adjoint T)
      using 7.5
    := (adjoint_properties (U := V)
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional V› T).2.2.2.1 (adjoint T)
  Hence adjoint (adjoint T ⋅ T) = adjoint T ⋅ T
    := by rw [this, ‹adjoint (adjoint T) = T›]
  Thus (adjoint T ⋅ T) is self-adjoint
    := this.symm
  We claim that ∀ v : V, ⟪(adjoint T ⋅ T) v, v⟫ = ⟪T v, T v⟫
    Let v ∈ V
    We have ⟪T v, T v⟫ = ⟪v, adjoint T (T v)⟫ using 7.1
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v (T v)
    We have ⟪adjoint T (T v), v⟫ = star ⟪v, adjoint T (T v)⟫
      := InnerProductSpace.inner_product_laws.2.2.2.2 _ _
    Hence ⟪adjoint T (T v), v⟫ = ⟪T v, T v⟫
      := by
        rw [this, ← ‹⟪T v, T v⟫ = ⟪v, adjoint T (T v)⟫›]
        exact (InnerProductSpace.inner_product_laws.2.2.2.2 (T v) (T v)).symm
    Then ⟪(adjoint T ⋅ T) v, v⟫ = ⟪T v, T v⟫ using 3.7
      := by rw [map_comp_spec]; exact this
  We claim that ∀ v : V, im ⟪(adjoint T ⋅ T) v, v⟫ = 0 ∧
      0 ≤ re ⟪(adjoint T ⋅ T) v, v⟫
    Let v ∈ V
    Then im ⟪(adjoint T ⋅ T) v, v⟫ = 0 ∧
        0 ≤ re ⟪(adjoint T ⋅ T) v, v⟫
      := by
        rw [‹∀ v : V, ⟪(adjoint T ⋅ T) v, v⟫ = ⟪T v, T v⟫› v]
        exact InnerProductSpace.inner_product_laws.1 (T v)
  Thus (adjoint T ⋅ T) is positive
    := ⟨‹IsSelfAdjoint (adjoint T ⋅ T)›, this⟩
  (b)
  We claim that null (adjoint T ⋅ T) ⊆ null T
    Let v ∈ null (adjoint T ⋅ T)
    We have ⟪T v, T v⟫ = ⟪(adjoint T ⋅ T) v, v⟫ using 7.1
      := by
        rw [map_comp_spec, inner_conjugate_symmetry (adjoint T (T v)) v,
          ← (adjoint_spec T).1 ‹IsFiniteDimensional V› v (T v)]
        exact InnerProductSpace.inner_product_laws.2.2.2.2 (T v) (T v)
    We have ⟪T v, T v⟫ = 0 using 6.6
      := by rw [this, ‹v ∈ null (adjoint T ⋅ T)›]; exact inner_basic.2.1 v
    Hence T v = 0, as desired
      := (InnerProductSpace.inner_product_laws.2.1 (T v)).mp this
  We claim that null T ⊆ null (adjoint T ⋅ T)
    Let v ∈ null T
    We have (adjoint T ⋅ T) v = adjoint T (T v) using 3.7
      := map_comp_spec (adjoint T) T v
    By 3.10, (adjoint T ⋅ T) v = 0, as desired
      := by rw [this, ‹v ∈ null T›]; exact linear_map_zero (adjoint T)
  Thus null (adjoint T ⋅ T) = null T
    := Arta.Almanac.Sets.subset_antisymm
      ‹null (adjoint T ⋅ T) ⊆ null T› this
  (c) By (a), adjoint T ⋅ T = adjoint (adjoint T ⋅ T)
    := ‹IsPositive (adjoint T ⋅ T)›.1
  We have range (adjoint T ⋅ T) =
      orthogonalComplement (null (adjoint T ⋅ T)) using 7.6
    := by
      rw [← (null_range_adjoint
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        (adjoint T ⋅ T)).2.1]
      exact congrArg range this
  By (b), range (adjoint T ⋅ T) = orthogonalComplement (null T)
    := by rw [this, ‹null (adjoint T ⋅ T) = null T›]
  Hence range (adjoint T ⋅ T) = range (adjoint T) using 7.6
    := by
      rw [this, (null_range_adjoint
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.1]
  (d) We have range T = orthogonalComplement (null (adjoint T)) using 7.6
    := (null_range_adjoint
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.2.2
  We have (null (adjoint T)) is a subspace of W using 3.13
    := null_subspace (adjoint T)
  We have dim (range T) =
      (dim W : ℤ) - dim (null (adjoint T))
      using 6.51
    := by
      rw [‹range T = orthogonalComplement (null (adjoint T))›]
      exact dim_orthogonalComplement ‹IsFiniteDimensional W› this
  We have dim W =
      dim (null (adjoint T)) + dim (range (adjoint T)) using 3.21
    := (fundamental_theorem ‹IsFiniteDimensional W› (adjoint T)).2
  Hence dim (range T) = dim (range (adjoint T))
    := by omega
  By (c), dim (range (adjoint T)) = dim (range (adjoint T ⋅ T))
    := congrArg dim ‹range (adjoint T ⋅ T) = range (adjoint T)›.symm
  Thus dim (range T) = dim (range (adjoint T)) ∧
      dim (range (adjoint T)) = dim (range (adjoint T ⋅ T)), as desired
    := ⟨‹dim (range T) = dim (range (adjoint T))›, this⟩

Theorem singular_diagonal_basis_action
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Suppose (ℳ(T, e)) is diagonal.
  Then ∀ k, T (e k) = ℳ(T, e) k k • e k.
Proof
  Let k ∈ Fin n
  We claim that ∀ j : Fin n,
      ℳ(T, e) j k • e j = if j = k then ℳ(T, e) k k • e k else 0, and call this diagonal
    Let j ∈ Fin n
    We consider the cases of j = k
    Case j = k
      Then ℳ(T, e) j k • e j = ℳ(T, e) k k • e k
        := by rw [this]
    Case j ≠ k
      We have ℳ(T, e) j k = 0
        := ‹diagonal_matrix (ℳ(T, e))› j k this
      Then ℳ(T, e) j k • e j = 0 using 1.30
        := by rw [this]; exact zero_smul (e j)
  We have T (e k) = ∑ j, ℳ(T, e) j k • e j using 3.31
    := (matrixOf_spec T e e).1 ⟨‹IsBasis e V›,
      ‹IsBasis e V›⟩ k
  Hence T (e k) = ∑ j : Fin n, if j = k then ℳ(T, e) k k • e k else 0
      using diagonal and Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [this]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ diagonal j)
  By Arta.Almanac.FiniteSums.sum_single, T (e k) = ℳ(T, e) k k • e k, as desired
    := by rw [this]; exact Arta.Almanac.FiniteSums.sum_single k (ℳ(T, e) k k • e k)

Theorem singular_eigenspace_dimension
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and b ∈ F.
  Suppose IsOrthonormalBasis V e.
  Suppose ∀ k, T (e k) = a k • e k.
  Then dim E(b, T) = (Finset.univ.filter (fun k ↦ a k = b)).card.
Proof
  Define P = fun k : Fin n ↦ a k = b
  Define indices = Finset.univ.filter P
  Define q = indices.equivFin
  Define f = fun j : Fin indices.card ↦ e (q.symm j)
  We claim that f is orthonormal
    Let i, j ∈ Fin indices.card
    We consider the cases of i = j
    Case i = j
      Because IsOrthonormalBasis V e, ⟪f i, f j⟫ = 1
        := by rw [this]; simp only [f]; rw [‹IsOrthonormalBasis V e›.1 (q.symm j) (q.symm j), ite_eq_left rfl]
    Case i ≠ j
      We claim that (q.symm i).val ≠ (q.symm j).val
        Suppose (q.symm i).val = (q.symm j).val
        We have q.symm i = q.symm j
          := Subtype.ext this
        Hence i = j using Arta.Almanac.FiniteSets.equiv_injective
          := Arta.Almanac.FiniteSets.equiv_injective q.symm this
        This is a contradiction
      Because IsOrthonormalBasis V e, ⟪f i, f j⟫ = 0
        := by simp only [f]; rw [‹IsOrthonormalBasis V e›.1 (q.symm i) (q.symm j), ite_eq_right this]
  By 6.25, f is linearly independent
    := orthonormal_linIndep this
  We have E(b, T) = null (T - b • I) using eigenspace_null
    := eigenspace_null b T
  We have E(b, T) is a subspace of V using 3.13
    := by rw [this]; exact null_subspace (T - b • I)
  We claim that ∀ j : Fin indices.card, f j ∈ E(b, T)
    Let j ∈ Fin indices.card
    We have (q.symm j).val ∈ indices
      := (q.symm j).property
    We have a (q.symm j) = b using Arta.Almanac.FiniteSets.member_filter
      := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ)
       (p := P) (x := (q.symm j).val)).mp this).2
    Because ∀ i, T (e i) = a i • e i, T (f j) = b • f j, as desired
        := by simp only [f]; rw [‹∀ k, T (e k) = a k • e k› (q.symm j), this]
  By 2.6, span f ⊆ E(b, T)
    := (span_smallest f).2.2 E(b, T) ‹Subspace E(b, T)› this
  We claim that E(b, T) ⊆ span f
    Let v ∈ E(b, T)
    We have T v = b • v
      := ‹v ∈ E(b, T)›
    We have v ∈ span e
      := by rw [‹IsOrthonormalBasis V e›.2.2]; exact True.intro
    Choose c ∈ Fin n → F such that v = ∑ k, c k • e k
      := ‹v ∈ span e›
    Define d = fun j : Fin indices.card ↦ c (q.symm j)
    We claim that ∀ k, c k • T (e k) = (c k ⋅ a k) • e k
      Let k ∈ Fin n
      Because ∀ j, T (e j) = a j • e j, c k • T (e k) = (c k ⋅ a k) • e k
        := by rw [‹∀ k, T (e k) = a k • e k›]; exact (VectorSpace.scalar_associativity _ _ _).symm
    We have T v = ∑ k, (c k ⋅ a k) • e k using linear_map_combination and
        Arta.Almanac.FiniteSums.sum_equal
      := by
        rw [‹v = ∑ k, c k • e k›, linear_map_combination]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We have T v = ∑ k, (b ⋅ c k) • e k using combination_smul
      := by rw [combination_smul, ← ‹v = ∑ k, c k • e k›]; exact ‹T v = b • v›
    We have ∃! x : Fin n → F, T v = ∑ k, x k • e k using 2.28
      := (isBasis_iff_unique e).mp ‹IsOrthonormalBasis V e›.2 (T v)
    We have (fun k ↦ c k ⋅ a k) = (fun k ↦ b ⋅ c k) using Arta.Almanac.Logic.unique_equal
      := Arta.Almanac.Logic.unique_equal this
        ‹T v = ∑ k, (c k ⋅ a k) • e k› ‹T v = ∑ k, (b ⋅ c k) • e k›
    We have ∀ k, c k ⋅ a k = b ⋅ c k
      := congrFun this
    We claim that ∀ k ∈ Finset.univ, ¬ a k = b → c k • e k = 0
      Let k ∈ (Finset.univ : Finset (Fin n))
      Suppose ¬ a k = b
      We have c k ⋅ a k = b ⋅ c k
        := ‹∀ k, c k ⋅ a k = b ⋅ c k› k
      We have c k ⋅ (a k - b) = c k ⋅ a k - b ⋅ c k
        := by ring
      Hence c k ⋅ (a k - b) = 0
        := by rw [this, ‹c k ⋅ a k = b ⋅ c k›]; ring
      We claim that a k - b ≠ 0
        Suppose for a contradiction that a k - b = 0
        By scalar_difference_zero, a k = b, a contradiction
          := scalar_difference_zero this
      By product_zero, c k = 0 ∨ a k - b = 0
        := (product_zero _ _).mp ‹c k ⋅ (a k - b) = 0›
      Hence c k = 0
        := this.resolve_right ‹a k - b ≠ 0›
      By 1.30, c k • e k = 0, as desired
        := by rw [this]; exact zero_smul (e k)
    We have (∑ k ∈ indices, c k • e k) = ∑ k, c k • e k using Arta.Almanac.FiniteSums.sum_filter_supported
      := Arta.Almanac.FiniteSums.sum_filter_supported (S := Finset.univ)
        (p := P) (f := fun k ↦ c k • e k) this
    We have (∑ j : Fin indices.card, c (q.symm j) • f j) = ∑ k ∈ indices, c k • e k
        using Arta.Almanac.FiniteSums.sum_reindex and Arta.Almanac.FiniteSums.sum_subtype
      := by
        rw [← Arta.Almanac.FiniteSums.sum_subtype indices (fun k ↦ c k • e k)]
        exact Arta.Almanac.FiniteSums.sum_reindex q.symm (fun k : indices ↦ c k • e k)
    Hence v = ∑ j : Fin indices.card, c (q.symm j) • f j
      := by
        rw [this, ‹(∑ k ∈ indices, c k • e k) = ∑ k, c k • e k›]
        exact ‹v = ∑ k, c k • e k›
    Thus v ∈ span f, as desired
      := ⟨d, this⟩
  Hence span f = E(b, T) using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm ‹span f ⊆ E(b, T)› this
  Thus f is a basis of E(b, T)
    := ⟨‹LinIndep f›, this⟩
  By dim_eq_length, dim E(b, T) = indices.card, as desired
    := dim_eq_length (v := f) this

Theorem singular_adjoint_product_inner
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let u, v ∈ V.
  Then ⟪(adjoint T ⋅ T) u, v⟫ = ⟪T u, T v⟫.
Proof
  We have ⟪T v, T u⟫ = ⟪v, adjoint T (T u)⟫ using 7.1
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› v (T u)
  We have ⟪adjoint T (T u), v⟫ = star ⟪v, adjoint T (T u)⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 _ _
  Hence ⟪adjoint T (T u), v⟫ = ⟪T u, T v⟫
    := by
      rw [this, ← ‹⟪T v, T u⟫ = ⟪v, adjoint T (T u)⟫›]
      exact (InnerProductSpace.inner_product_laws.2.2.2.2 (T u) (T v)).symm
  By 3.7, ⟪(adjoint T ⋅ T) u, v⟫ = ⟪T u, T v⟫, as desired
    := by rw [map_comp_spec]; exact this

Theorem singular_adjoint_product_positive
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then (adjoint T ⋅ T) is positive.
Proof
  We claim that ∀ u v : V, ⟪(adjoint T ⋅ T) u, v⟫ = ⟪u, (adjoint T ⋅ T) v⟫
    Let u, v ∈ V
    By singular_adjoint_product_inner, ⟪(adjoint T ⋅ T) u, v⟫ = ⟪T u, T v⟫
      := singular_adjoint_product_inner ‹IsFiniteDimensional V› T u v
    We have ⟪T u, T v⟫ = ⟪u, adjoint T (T v)⟫ using 7.1
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› u (T v)
    By 3.7, ⟪(adjoint T ⋅ T) u, v⟫ = ⟪u, (adjoint T ⋅ T) v⟫, as desired
      := by
        rw [map_comp_spec (adjoint T) T v]
        exact ‹⟪(adjoint T ⋅ T) u, v⟫ = ⟪T u, T v⟫›.trans this
  We claim that ¬ (V is finite-dimensional) → adjoint T ⋅ T = 0
    Suppose ¬ (V is finite-dimensional)
    Then adjoint T ⋅ T = 0, as desired
      := (this ‹IsFiniteDimensional V›).elim
  We have adjoint T ⋅ T = adjoint (adjoint T ⋅ T) using 7.1
    := adjoint_unique (adjoint T ⋅ T) (adjoint T ⋅ T)
      ⟨fun _ ↦ ‹∀ u v : V, ⟪(adjoint T ⋅ T) u, v⟫ = ⟪u, (adjoint T ⋅ T) v⟫›,
        this⟩
  We claim that ∀ v : V, im ⟪(adjoint T ⋅ T) v, v⟫ = 0 ∧
      0 ≤ re ⟪(adjoint T ⋅ T) v, v⟫
    Let v ∈ V
    By singular_adjoint_product_inner, ⟪(adjoint T ⋅ T) v, v⟫ = ⟪T v, T v⟫
      := singular_adjoint_product_inner ‹IsFiniteDimensional V› T v v
    Hence im ⟪(adjoint T ⋅ T) v, v⟫ = 0 ∧
        0 ≤ re ⟪(adjoint T ⋅ T) v, v⟫, as desired
      := by rw [this]; exact InnerProductSpace.inner_product_laws.1 (T v)
  Thus (adjoint T ⋅ T) is positive, as desired
    := ⟨‹adjoint T ⋅ T = adjoint (adjoint T ⋅ T)›, this⟩

Theorem singular_orthonormal_basis_reindex
  Let n, m ∈ ℕ and e : Fin n → V and q : Fin m ≃ Fin n.
  Suppose IsOrthonormalBasis V e.
  Then IsOrthonormalBasis V (e ∘ q).
Proof
  We claim that (e ∘ q) is orthonormal
    Let i, j ∈ Fin m
    We consider the cases of i = j
    Case i = j
      Because IsOrthonormalBasis V e, ⟪(e ∘ q) i, (e ∘ q) j⟫ = 1
        := by rw [this, Function.comp_apply, ‹IsOrthonormalBasis V e›.1 (q j) (q j), ite_eq_left rfl]
    Case i ≠ j
      We claim that q i ≠ q j
        Suppose q i = q j
        We have i = j using Arta.Almanac.FiniteSets.equiv_injective
          := Arta.Almanac.FiniteSets.equiv_injective q this
        This is a contradiction
      Because IsOrthonormalBasis V e, ⟪(e ∘ q) i, (e ∘ q) j⟫ = 0
        := by rw [Function.comp_apply, Function.comp_apply, ‹IsOrthonormalBasis V e›.1 (q i) (q j), ite_eq_right this]
  We have (e ∘ q) is a basis of V using basis_of_eq_comp_equiv
    := basis_of_eq_comp_equiv (e := q) ‹IsOrthonormalBasis V e›.2 rfl
  Thus IsOrthonormalBasis V (e ∘ q), as desired
    := ⟨‹IsOrthonormal (e ∘ q)›, this⟩

Theorem singular_spectral_data
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then ∃ n : ℕ, ∃ s : Fin n → ℝ, ∃ e : Fin n → V,
    IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k.
Proof
  Define A = (adjoint T ⋅ T)
  We consider the cases of V = {0}
  Case V = {0}
    Choose n ∈ ℕ such that ∃ e : Fin n → V, IsOrthonormalBasis V e
        using 6.35
      := exists_orthonormalBasis ‹IsFiniteDimensional V›
    Choose e ∈ Fin n → V such that IsOrthonormalBasis V e
      := ‹∃ e : Fin n → V, IsOrthonormalBasis V e›
    By dimension_zero, dim V = 0
      := by rw [‹V = {0}›]; exact dimension_zero
    By dim_eq_length, dim V = n
      := dim_eq_length (v := e) ‹IsOrthonormalBasis V e›.2
    Hence n = 0
      := by omega
    Substituting 0 for n
      := this
    Define s = fun k : Fin 0 ↦ (0 : ℝ)
    We claim that ∀ k, 0 ≤ s k
      Let k ∈ Fin 0
      Then 0 ≤ s k, as desired
        := by norm_num
    We claim that ∀ i j : Fin 0, i ≤ j → s j ≤ s i
      Let i, j ∈ Fin 0
      Suppose i ≤ j
      Then s j ≤ s i, as desired
        := by norm_num
    We claim that ∀ k : Fin 0, A (e k) = (s k : F) ^ 2 • e k
      Let k ∈ Fin 0
      Then A (e k) = (s k : F) ^ 2 • e k, as desired
        := Fin.elim0 k
    Take 0
    Take s
    Take e
    Then IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, A (e k) = (s k : F) ^ 2 • e k, as desired
      := ⟨‹IsOrthonormalBasis V e›,
        ‹∀ k, 0 ≤ s k›, ‹∀ i j : Fin 0, i ≤ j → s j ≤ s i›, this⟩
  Case V ≠ {0}
    By singular_adjoint_product_positive, A is positive
      := singular_adjoint_product_positive ‹IsFiniteDimensional V› T
    We have ∃ n : ℕ, ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧ (ℳ(A, e)) is diagonal ∧
        ∀ k, im (ℳ(A, e) k k) = 0 ∧ 0 ≤ re (ℳ(A, e) k k) using 7.38
      := by
        rw [(positive_characterizations ‹IsFiniteDimensional V›
          ‹V ≠ {0}› A).1,
          (positive_characterizations ‹IsFiniteDimensional V›
            ‹V ≠ {0}› A).2.1] at this
        exact this
    Choose n ∈ ℕ such that ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧ (ℳ(A, e)) is diagonal ∧
        ∀ k, im (ℳ(A, e) k k) = 0 ∧ 0 ≤ re (ℳ(A, e) k k)
      := this
    Choose e ∈ Fin n → V such that
        IsOrthonormalBasis V e ∧ (ℳ(A, e)) is diagonal ∧
        ∀ k, im (ℳ(A, e) k k) = 0 ∧ 0 ≤ re (ℳ(A, e) k k), and call this basis
      := ‹∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧ diagonal_matrix (ℳ(A, e)) ∧
        ∀ k, RCLike.im (ℳ(A, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(A, e) k k)›
    We claim that ∀ k, 0 ≤ re (ℳ(A, e) k k), and call this positive_diagonal
      Let k ∈ Fin n
      By basis, 0 ≤ re (ℳ(A, e) k k)
        := (basis.2.2 k).2
    We claim that ∀ k : Fin n, ∃ a : ℝ, 0 ≤ a ∧ a ^ 2 = ℳ(A, e) k k
      Let k ∈ Fin n
      By positive_diagonal, 0 ≤ re (ℳ(A, e) k k)
        := positive_diagonal k
      By Arta.Almanac.Reals.sqrt_nonnegative, 0 ≤ √(re (ℳ(A, e) k k))
        := Arta.Almanac.Reals.sqrt_nonnegative this
      Take √(re (ℳ(A, e) k k))
        := by inspection
      By basis, im (ℳ(A, e) k k) = 0
        := (basis.2.2 k).1
      By this and nonnegative_real_square_root,
          (√(re (ℳ(A, e) k k))) ^ 2 = ℳ(A, e) k k
        := nonnegative_real_square_root this ‹0 ≤ RCLike.re (ℳ(A, e) k k)›
    For each k : Fin n, choose a k : ℝ such that 0 ≤ a k ∧ a k ^ 2 = ℳ(A, e) k k
      := this
    We have ∀ k, 0 ≤ a k ∧ (a k) ^ 2 = ℳ(A, e) k k, and call this roots
      := ‹∀ k, 0 ≤ a k ∧ (a k) ^ 2 = ℳ(A, e) k k›
    Choose q ∈ Equiv.Perm (Fin n) such that ∀ i j, i ≤ j → a (q j) ≤ a (q i),
        and call this decreasing using Arta.Almanac.FiniteSets.descending_permutation
      := Arta.Almanac.FiniteSets.descending_permutation a
    Define s = a ∘ q
    Define f = e ∘ q
    We have IsOrthonormalBasis V f
        using basis and singular_orthonormal_basis_reindex
      := singular_orthonormal_basis_reindex (q := q) basis.1
    We claim that ∀ k, 0 ≤ s k
      Let k ∈ Fin n
      By roots, 0 ≤ s k, as desired
        := (roots (q k)).1
    We claim that ∀ k, A (f k) = (s k : F) ^ 2 • f k
      Let k ∈ Fin n
      By roots, (s k) ^ 2 = ℳ(A, e) (q k) (q k)
        := (roots (q k)).2
      By basis and singular_diagonal_basis_action, A (f k) = (s k : F) ^ 2 • f k, as desired
        := by rw [this]; exact singular_diagonal_basis_action basis.1.2 basis.2.1 (q k)
    Take n
    Take s
    Take f
    By decreasing, IsOrthonormalBasis V f ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, A (f k) = (s k : F) ^ 2 • f k, as desired
      := ⟨‹IsOrthonormalBasis V f›,
        ‹∀ k, 0 ≤ s k›, decreasing, this⟩

Definition 7.65 singularValues (singular values)
  Let T be a linear map from V to W.
  Define singularValues T to be the unique s : Fin (dim V) → ℝ such that
    ((V is finite-dimensional) →
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ a : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = a)).card =
        dim E(a, adjoint T ⋅ T)) ∧
    (¬ (V is finite-dimensional) → s = 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    Choose n ∈ ℕ such that ∃ s : Fin n → ℝ, ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k using singular_spectral_data
      := singular_spectral_data ‹IsFiniteDimensional V› T
    Choose s ∈ Fin n → ℝ such that ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
      := ‹∃ s : Fin n → ℝ, ∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k›
    Choose e ∈ Fin n → V such that
        IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k, and call this spectral
      := ‹∃ e : Fin n → V,
        IsOrthonormalBasis V e ∧
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k›
    By spectral and dim_eq_length, n = dim V
      := (dim_eq_length (v := e) spectral.1.2).symm
    Substituting dim V for n
      := this
    Define a = fun k : Fin (dim V) ↦ (s k : F) ^ 2
    We claim that ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
        dim E(b, adjoint T ⋅ T), and call this multiplicities
      Let b ∈ F
      By spectral and singular_eigenspace_dimension,
          (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
          dim E(b, adjoint T ⋅ T), as desired
        := (singular_eigenspace_dimension (T := adjoint T ⋅ T) (a := a)
          (b := b) spectral.1 spectral.2.2.2).symm
    We claim that ¬ (V is finite-dimensional) → s = 0
      Suppose ¬ (V is finite-dimensional)
      Then s = 0, as desired
        := (this ‹IsFiniteDimensional V›).elim
    Take s
    By spectral and multiplicities,
        (((V is finite-dimensional) →
          (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
          ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
            dim E(b, adjoint T ⋅ T)) ∧
          (¬ (V is finite-dimensional) → s = 0)), as desired
      := ⟨fun _ ↦ ⟨spectral.2.1, spectral.2.2.1, multiplicities⟩, this⟩
    Let t ∈ Fin (dim V) → ℝ
      Suppose (((V is finite-dimensional) →
          (∀ k, 0 ≤ t k) ∧ (∀ i j, i ≤ j → t j ≤ t i) ∧
          ∀ b : F, (Finset.univ.filter (fun k ↦ (t k) ^ 2 = b)).card =
            dim E(b, adjoint T ⋅ T)) ∧
          (¬ (V is finite-dimensional) → t = 0)), and call this ht
      We have (∀ k, 0 ≤ t k) ∧ (∀ i j, i ≤ j → t j ≤ t i) ∧
          ∀ b : F, (Finset.univ.filter (fun k ↦ (t k) ^ 2 = b)).card =
            dim E(b, adjoint T ⋅ T), and call this data using ht
        := ht.1 ‹IsFiniteDimensional V›
      We claim that ∀ b : F, (Finset.univ.filter (fun k ↦ (t k) ^ 2 = b)).card =
          (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card
        Let b ∈ F
        By data and multiplicities,
            (Finset.univ.filter (fun k ↦ (t k) ^ 2 = b)).card =
            (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card, as desired
          := by rw [data.2.2 b, multiplicities b]
      By data, spectral and decreasing_nonnegative_square_counts_unique, t = s, as desired
        := decreasing_nonnegative_square_counts_unique data.1 spectral.2.1 data.2.1 spectral.2.2.1 this
  Case ¬ (V is finite-dimensional)
    Define s = (0 : Fin (dim V) → ℝ)
    We claim that (V is finite-dimensional) →
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
          dim E(b, adjoint T ⋅ T)
      Suppose V is finite-dimensional
      Then (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
          ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
            dim E(b, adjoint T ⋅ T), as desired
        := (‹¬ IsFiniteDimensional V›
          ‹IsFiniteDimensional V›).elim
    Take s
    Then (((V is finite-dimensional) →
        (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
        ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
          dim E(b, adjoint T ⋅ T)) ∧
        (¬ (V is finite-dimensional) → s = 0)), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let t ∈ Fin (dim V) → ℝ
      Suppose (((V is finite-dimensional) →
          (∀ k, 0 ≤ t k) ∧ (∀ i j, i ≤ j → t j ≤ t i) ∧
          ∀ b : F, (Finset.univ.filter (fun k ↦ (t k) ^ 2 = b)).card =
            dim E(b, adjoint T ⋅ T)) ∧
          (¬ (V is finite-dimensional) → t = 0)), and call this ht
      By ht, t = s, as desired
        := ht.2 ‹¬ IsFiniteDimensional V›

Theorem singular_values_eigenbasis
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then ∃ e : Fin (dim V) → V,
    IsOrthonormalBasis V e ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k.
Proof
  Choose n ∈ ℕ such that ∃ s : Fin n → ℝ, ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k using singular_spectral_data
    := singular_spectral_data ‹IsFiniteDimensional V› T
  Choose s ∈ Fin n → ℝ such that ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
    := ‹∃ s : Fin n → ℝ, ∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k›
  Choose e ∈ Fin n → V such that
      IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k, and call this spectral
    := ‹∃ e : Fin n → V,
      IsOrthonormalBasis V e ∧
      (∀ k, 0 ≤ s k) ∧ (∀ i j, i ≤ j → s j ≤ s i) ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k›
  By spectral and dim_eq_length, n = dim V
    := (dim_eq_length (v := e) spectral.1.2).symm
  Substituting dim V for n
    := this
  Define a = fun k : Fin (dim V) ↦ (s k : F) ^ 2
  We claim that ∀ b : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
      dim E(b, adjoint T ⋅ T), and call this multiplicities
    Let b ∈ F
    By spectral and singular_eigenspace_dimension,
        (Finset.univ.filter (fun k ↦ (s k) ^ 2 = b)).card =
        dim E(b, adjoint T ⋅ T), as desired
      := (singular_eigenspace_dimension (T := adjoint T ⋅ T) (a := a)
        (b := b) spectral.1 spectral.2.2.2).symm
  We claim that ¬ (V is finite-dimensional) → s = 0
    Suppose ¬ (V is finite-dimensional)
    Then s = 0, as desired
      := (this ‹IsFiniteDimensional V›).elim
  By 7.65, spectral and multiplicities, s = singularValues T
    := singularValues_unique T s
      ⟨fun _ ↦ ⟨spectral.2.1, spectral.2.2.1, multiplicities⟩, this⟩
  Take e
  By spectral, IsOrthonormalBasis V e ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k, as desired
    := by rw [← this]; exact ⟨spectral.1, spectral.2.2.2⟩

Definition positiveSingularValues (7.65 positive singular values)
  Let m ∈ ℕ and s : Fin m → ℝ.
  Let T be a linear map from V to W.
  s lists the positive singular values of T iff
    (∀ k, 0 < s k) ∧
      List.ofFn s = (List.ofFn (singularValues T)).filter (fun a ↦ 0 < a).

Theorem 7.68 positive_singularValues (role of positive singular values)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) T is injective ↔ ∀ k, singularValues T k ≠ 0;
    (b) (Finset.univ.filter (fun k ↦ 0 < singularValues T k)).card = dim (range T);
    (c) T is surjective ↔
      (Finset.univ.filter (fun k ↦ 0 < singularValues T k)).card = dim W.
Proof of (a), (b) and (c)
  By 7.65, (∀ k, 0 ≤ singularValues T k) ∧
      (∀ i j, i ≤ j → singularValues T j ≤ singularValues T i) ∧
      ∀ a : F, (Finset.univ.filter (fun k ↦ (singularValues T k) ^ 2 = a)).card =
        dim E(a, adjoint T ⋅ T), and call this values
    := (singularValues_spec T).1 ‹IsFiniteDimensional V›
  Define positive = fun k : Fin (dim V) ↦ 0 < singularValues T k
  Define Z = fun k : Fin (dim V) ↦ singularValues T k = 0
  Define Q = fun k : Fin (dim V) ↦ (singularValues T k : F) ^ 2 = 0
  We claim that ∀ k ∈ Finset.univ, Z k ↔ Q k
    Let k ∈ (Finset.univ : Finset (Fin (dim V)))
    By real_square_eq_zero, Z k ↔ Q k, as desired
      := (real_square_eq_zero (singularValues T k)).symm
  We have Finset.univ.filter Z = Finset.univ.filter Q using Arta.Almanac.FiniteSets.filter_ext
    := Arta.Almanac.FiniteSets.filter_ext (s := Finset.univ) (p := Z) (q := Q) this
  By values, (Finset.univ.filter Z).card = dim E(0, adjoint T ⋅ T)
    := by rw [this]; exact values.2.2 0
  We claim that ∀ v : V, v ∈ E(0, adjoint T ⋅ T) ↔ v ∈ null (adjoint T ⋅ T)
    Let v ∈ V
    By 1.30, (adjoint T ⋅ T) v = 0 • v ↔ (adjoint T ⋅ T) v = 0, as desired
      := by rw [zero_smul]
  We claim that ∀ v : V, (v ∈ E(0, adjoint T ⋅ T)) = (v ∈ null (adjoint T ⋅ T))
    Let v ∈ V
    We have v ∈ E(0, adjoint T ⋅ T) ↔ v ∈ null (adjoint T ⋅ T)
      := ‹∀ v : V, v ∈ E(0, adjoint T ⋅ T) ↔ v ∈ null (adjoint T ⋅ T)› v
    Then (v ∈ E(0, adjoint T ⋅ T)) = (v ∈ null (adjoint T ⋅ T)), as desired
      := propext this
  We have E(0, adjoint T ⋅ T) = null (adjoint T ⋅ T)
    := Arta.Almanac.Sets.equal_of_membership (fun v ↦ (this v).to_iff)
  Hence E(0, adjoint T ⋅ T) = null T using 7.64
    := by
      rw [this]
      exact (adjoint_comp_self_properties
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.1
  We have (Finset.univ.filter Z).card = dim (null T), and call this zeros
    := by rw [‹(Finset.univ.filter Z).card = dim E(0, adjoint T ⋅ T)›, this]
  We have (null T) is a subspace of V using 3.13
    := null_subspace T
  We have (null T) is finite-dimensional using 2.25
    := subspace_finite_dimensional ‹IsFiniteDimensional V› this
  (a)
  First suppose T is injective
    By 3.15, null T = {0}
      := (injective_iff_null T).mp ‹Injective T›
    By dimension_zero, dim (null T) = 0
      := by rw [this]; exact dimension_zero
    By zeros, (Finset.univ.filter Z).card = 0
      := zeros.trans this
    We have ∀ k ∈ Finset.univ, ¬ Z k using Arta.Almanac.FiniteSets.filter_card_zero
      := (Arta.Almanac.FiniteSets.filter_card_zero (S := Finset.univ) (p := Z)).mp this
    Let k ∈ Fin (dim V)
    By Arta.Almanac.FiniteSets.member_univ, k ∈ Finset.univ
      := Arta.Almanac.FiniteSets.member_univ k
    Then singularValues T k ≠ 0, as desired
      := ‹∀ k ∈ Finset.univ, ¬ Z k› k this
  Conversely, suppose ∀ k, singularValues T k ≠ 0
    We claim that ∀ k ∈ Finset.univ, ¬ Z k
      Let k ∈ (Finset.univ : Finset (Fin (dim V)))
      Then ¬ Z k, as desired
        := ‹∀ k, singularValues T k ≠ 0› k
    We have (Finset.univ.filter Z).card = 0 using Arta.Almanac.FiniteSets.filter_card_zero
      := (Arta.Almanac.FiniteSets.filter_card_zero (S := Finset.univ) (p := Z)).mpr this
    By zeros, dim (null T) = 0
      := zeros.symm.trans this
    By finite_dimension_zero, null T = {0}
      := finite_dimension_zero ‹IsFiniteDimensional (null T)› this
    By 3.15, T is injective, as desired
      := (injective_iff_null T).mpr this
  (b)
  By values and nonnegative_positive_zero_counts,
      (Finset.univ.filter positive).card +
        (Finset.univ.filter Z).card = dim V
    := nonnegative_positive_zero_counts values.1
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  By zeros, (Finset.univ.filter positive).card = dim (range T), as desired
    := by omega
  (c)
  First suppose T is surjective
    We have range T = Set.univ using Arta.Almanac.Sets.eq_univ_of_forall
      := Arta.Almanac.Sets.eq_univ_of_forall ‹Surjective T›
    By (b), (Finset.univ.filter positive).card =
        dim W, as desired
      := by rw [‹(Finset.univ.filter positive).card = dim (range T)›, this]
  Conversely, suppose (Finset.univ.filter positive).card =
      dim W
    By (b), dim (range T) = dim W
      := ‹(Finset.univ.filter positive).card = dim (range T)›.symm.trans this
    By 3.18, (range T) is a subspace of W
      := range_subspace T
    By 2.39, range T = Set.univ
      := eq_univ_of_dim_eq ‹IsFiniteDimensional W› this
        ‹dim (range T) = dim W›
    Let w ∈ W
    Then w ∈ range T, as desired
      := by rw [this]; exact True.intro

Theorem 7.69 isometry_iff_singularValues (isometries have all singular values equal to one)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let S be a linear map from V to W.
  Then S is an isometry ↔ ∀ k, singularValues S k = 1.
Proof of the forward direction and the converse
  Define A = (adjoint S ⋅ S)
  Choose e ∈ Fin (dim V) → V such that
      IsOrthonormalBasis V e ∧
      ∀ k, A (e k) = (singularValues S k : F) ^ 2 • e k,
      and call this spectral using singular_values_eigenbasis
    := singular_values_eigenbasis ‹IsFiniteDimensional V› S
  Choose m ∈ ℕ such that ∃ f : Fin m → W, IsOrthonormalBasis W f
      using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional W›
  Choose f ∈ Fin m → W such that IsOrthonormalBasis W f
    := ‹∃ f : Fin m → W, IsOrthonormalBasis W f›
  We have S is an isometry ↔ A = I, and call this characterization using spectral and 7.49
    := (isometry_characterizations
      ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› S
      spectral.1 ‹IsOrthonormalBasis W f›).1
  We have ∀ k, 0 ≤ singularValues S k using 7.65
    := ((singularValues_spec S).1 ‹IsFiniteDimensional V›).1
  First suppose S is an isometry
    By characterization, A = I
      := characterization.mp ‹IsIsometry S›
    Let k ∈ Fin (dim V)
    By spectral, ⟪e k, e k⟫ = 1
      := by rw [spectral.1.1 k k, ite_eq_left rfl]
    By I, A (e k) = e k
      := by rw [‹A = I›]; exact map_id_spec (e k)
    By spectral, (singularValues S k : F) ^ 2 • e k = e k
      := by rw [← spectral.2 k]; exact this
    Hence ⟪(singularValues S k : F) ^ 2 • e k, e k⟫ = ⟪e k, e k⟫
      := by rw [this]
    We have (singularValues S k) ^ 2 ⋅ ⟪e k, e k⟫ = ⟪e k, e k⟫
      := by
        rw [← inner_smul_first ((singularValues S k) ^ 2) (e k) (e k)]
        exact this
    Hence (singularValues S k : F) ^ 2 ⋅ 1 = 1
      := by rw [‹⟪e k, e k⟫ = 1›] at this; exact this
    We have (singularValues S k : F) ^ 2 = (singularValues S k) ^ 2 ⋅ 1
      := by ring
    Hence (singularValues S k : F) ^ 2 = 1
      := this.trans ‹(singularValues S k : F) ^ 2 ⋅ 1 = 1›
    By real_one_squared, ((1 : ℝ) : F) ^ 2 = 1
      := real_one_squared
    We have 0 ≤ singularValues S k
      := ‹∀ k, 0 ≤ singularValues S k› k
    We have (singularValues S k) ^ 2 = ((1 : ℝ) : F) ^ 2
      := ‹(singularValues S k : F) ^ 2 = 1›.trans ‹((1 : ℝ) : F) ^ 2 = 1›.symm
    By nonnegative_real_square_injective, singularValues S k = 1, as desired
      := nonnegative_real_square_injective ‹0 ≤ singularValues S k› (by norm_num) this
  Conversely, suppose ∀ k, singularValues S k = 1
    We claim that ∀ k, A (e k) = e k
      Let k ∈ Fin (dim V)
      By spectral, A (e k) = (singularValues S k : F) ^ 2 • e k
        := spectral.2 k
      Hence A (e k) = ((1 : ℝ) : F) ^ 2 • e k
        := by rw [‹∀ k, singularValues S k = 1› k] at this; exact this
      By real_one_squared, ((1 : ℝ) : F) ^ 2 = 1
        := real_one_squared
      Thus A (e k) = e k, as desired
        := by
          rw [‹A (e k) = ((1 : ℝ) : F) ^ 2 • e k›, this]
          exact VectorSpace.multiplicative_identity (e k)
    We claim that ∀ k, I (e k) = e k
      Let k ∈ Fin (dim V)
      By I, I (e k) = e k, as desired
        := map_id_spec (e k)
    By spectral and 3.4, ∃! L : LinearMap V V, ∀ k, L (e k) = e k
      := linear_map_lemma (v := e) (w := e) spectral.1.2
    By this and Arta.Almanac.Logic.unique_equal, A = I
      := Arta.Almanac.Logic.unique_equal this
        ‹∀ k, A (e k) = e k› ‹∀ k, I (e k) = e k›
    By characterization, S is an isometry, as desired
      := characterization.mpr this

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem 7.70 singular_value_decomposition (singular value decomposition)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Let m ∈ ℕ and s : Fin m → ℝ.
  Suppose s lists the positive singular values of T.
  Then ∃ e : Fin m → V, ∃ f : Fin m → W,
    e is orthonormal ∧ f is orthonormal ∧
      ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k.
Proof
  Define σ = singularValues T
  Define positive = fun a : ℝ ↦ decide (0 < a)
  We have (∀ k, 0 < s k) ∧ List.ofFn s = (List.ofFn σ).filter positive,
      and call this values
    := ‹positiveSingularValues s T›
  Choose q ∈ Fin m → Fin (dim V) such that
      q is injective ∧ (∀ k, σ (q k) = s k) ∧
        ∀ i, positive (σ i) = true ↔ i ∈ Set.range q,
      and call this selected using values and Arta.Almanac.FiniteSets.filtered_tuple_indices
    := Arta.Almanac.FiniteSets.filtered_tuple_indices values.2
  Choose E ∈ Fin (dim V) → V such that
      IsOrthonormalBasis V E ∧
        ∀ k, (adjoint T ⋅ T) (E k) = (σ k : F) ^ 2 • E k,
      and call this spectral using singular_values_eigenbasis
    := singular_values_eigenbasis ‹IsFiniteDimensional V› T
  Define e = E ∘ q
  Define f = fun k : Fin m ↦ (s k : F)⁻¹ • T (e k)
  We claim that e is orthonormal, and call this he
    Let j, k ∈ Fin m
    By spectral, ⟪e j, e k⟫ = if q j = q k then 1 else 0
      := spectral.1.1 (q j) (q k)
    By selected, ⟪e j, e k⟫ = if j = k then 1 else 0, as desired
      := by simp only [selected.1.eq_iff] at this; exact this
  We claim that ∀ k, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k,
      and call this eigenvectors
    Let k ∈ Fin m
    By spectral and selected, (adjoint T ⋅ T) (e k) = (s k : F) ^ 2 • e k
      := by rw [← selected.2.1 k]; exact spectral.2 (q k)
  We claim that f is orthonormal, and call this hf
    Let j, k ∈ Fin m
    By singular_adjoint_product_inner, ⟪T (e j), T (e k)⟫ =
        ⟪(adjoint T ⋅ T) (e j), e k⟫
      := (singular_adjoint_product_inner ‹IsFiniteDimensional V› T (e j) (e k)).symm
    By eigenvectors, ⟪T (e j), T (e k)⟫ = (s j) ^ 2 ⋅ ⟪e j, e k⟫
      := by rw [this, eigenvectors j]; exact InnerProductSpace.inner_product_laws.2.2.2.1 _ _ _
    By he, ⟪T (e j), T (e k)⟫ = (s j) ^ 2 ⋅ (if j = k then 1 else 0),
        and call this image_inner
      := by rw [this, he j k]
    By values and indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
      := indexed_positive_real_cast_ne_zero values.1 k
    By 6.6, ⟪f j, f k⟫ = (s j : F)⁻¹ ⋅
        (star ((s k : F)⁻¹) ⋅ ⟪T (e j), T (e k)⟫)
      := by simp only [f]; rw [inner_smul_first, inner_basic.2.2.2.2]
    By conjugate_real_inverse, ⟪f j, f k⟫ = (s j : F)⁻¹ ⋅
        ((s k : F)⁻¹ ⋅ ((s j) ^ 2 ⋅ (if j = k then 1 else 0))),
        and call this normalized_inner using image_inner
      := by rw [this, conjugate_real_inverse ‹(s k : F) ≠ 0›, image_inner]
    We consider the cases of j = k
    Case j = k
      By values and indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
        := indexed_positive_real_cast_ne_zero values.1 k
      By inverse_square_normalization and normalized_inner, ⟪f j, f k⟫ = 1, as desired
        := by rw [normalized_inner,
          ‹j = k›]; exact inverse_square_normalization this
    Case j ≠ k
      By normalized_inner, ⟪f j, f k⟫ = 0, as desired
        := by rw [normalized_inner]; ring
  We claim that ∀ i ∉ Set.range q, T (E i) = 0, and call this omitted
    Let i ∈ Fin (dim V)
    Suppose i ∉ Set.range q
    By selected, ¬ positive (σ i) = true
      := by inspection
    Hence ¬ 0 < σ i
      := by simp only [positive, decide_eq_true_eq] at this; exact this
    By 7.65, ∀ k, 0 ≤ σ k
      := ((singularValues_spec T).1 ‹IsFiniteDimensional V›).1
    Hence 0 ≤ σ i
      := this i
    Hence σ i = 0
      := by linarith
    By real_square_eq_zero, (σ i : F) ^ 2 = 0
      := (real_square_eq_zero (σ i)).mpr this
    By spectral and 1.30, (adjoint T ⋅ T) (E i) = 0
      := by rw [spectral.2 i, this]; exact zero_smul (E i)
    By 7.64, null (adjoint T ⋅ T) = null T
      := (adjoint_comp_self_properties
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.1
    Hence E i ∈ null T
      := by rw [← this]; exact ‹(adjoint T ⋅ T) (E i) = 0›
    Then T (E i) = 0, as desired
      := this
  Take e
  Take f
  We claim that ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
    Let v ∈ V
    By spectral and 6.30, v = ∑ i, ⟪v, E i⟫ • E i
      := (orthonormal_expansion v v spectral.1).1
    By linear_map_combination, T v = ∑ i, ⟪v, E i⟫ • T (E i)
      := by
        rw [← linear_map_combination T E (fun i ↦ ⟪v, E i⟫)]
        exact congrArg T this
    Define terms = fun i ↦ ⟪v, E i⟫ • T (E i)
    We claim that ∀ i ∉ Set.range q, terms i = 0
      Let i ∈ Fin (dim V)
      Suppose i ∉ Set.range q
      By omitted and 1.31, terms i = 0
        := by rw [show terms i = ⟪v, E i⟫ • T (E i) from rfl, omitted i ‹i ∉ Set.range q›]; exact smul_zero _
    By selected and Arta.Almanac.FiniteSums.sum_injective_supported,
        (∑ k, terms (q k)) = ∑ i, terms i
      := Arta.Almanac.FiniteSums.sum_injective_supported selected.1 this
    Hence T v = ∑ k, ⟪v, e k⟫ • T (e k)
      := ‹T v = ∑ i, ⟪v, E i⟫ • T (E i)›.trans this.symm
    We claim that ∀ k ∈ Finset.univ,
        ⟪v, e k⟫ • T (e k) = (s k ⋅ ⟪v, e k⟫) • f k
      Let k ∈ (Finset.univ : Finset (Fin m))
      By values and indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
        := indexed_positive_real_cast_ne_zero values.1 k
      By cancel_outer_inverse, (s k ⋅ ⟪v, e k⟫) ⋅ (s k : F)⁻¹ = ⟪v, e k⟫
        := cancel_outer_inverse ⟪v, e k⟫ this
      Then ⟪v, e k⟫ • T (e k) = (s k ⋅ ⟪v, e k⟫) • f k
        := by rw [show f k = (s k : F)⁻¹ • T (e k) from rfl,
          ← VectorSpace.scalar_associativity, this]
    By Arta.Almanac.FiniteSums.sum_equal, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k
      := by
        rw [‹T v = ∑ k, ⟪v, e k⟫ • T (e k)›]
        exact Arta.Almanac.FiniteSums.sum_equal this
  By he and hf, e is orthonormal ∧ f is orthonormal ∧
      ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k, as desired
    := ⟨he, hf, this⟩

end

Definition 7.74 rectangular_diagonal (diagonal matrix)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  A is rectangular diagonal iff ∀ j k, j.val ≠ k.val → A j k = 0.

Theorem singular_inner_combination
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and v ∈ V.
  Then ⟪∑ k, a k • e k, v⟫ = ∑ k, a k ⋅ ⟪e k, v⟫.
Proof
  Choose L ∈ LinearMap V F such that ∀ u : V, L u = ⟪u, v⟫,
      and call this evaluation using 6.6
    := inner_basic.1 v
  By evaluation, ⟪∑ k, a k • e k, v⟫ = L (∑ k, a k • e k)
    := (evaluation _).symm
  By linear_map_combination, ⟪∑ k, a k • e k, v⟫ = ∑ k, a k ⋅ L (e k)
    := by rw [this]; exact linear_map_combination L e a
  We claim that ∀ k ∈ Finset.univ, a k ⋅ L (e k) = a k ⋅ ⟪e k, v⟫
    Let k ∈ (Finset.univ : Finset (Fin n))
    By evaluation, a k ⋅ L (e k) = a k ⋅ ⟪e k, v⟫
      := by rw [evaluation (e k)]
  By Arta.Almanac.FiniteSums.sum_equal, ⟪∑ k, a k • e k, v⟫ = ∑ k, a k ⋅ ⟪e k, v⟫, as desired
    := by
      rw [‹⟪∑ k, a k • e k, v⟫ = ∑ k, a k ⋅ L (e k)›]
      exact Arta.Almanac.FiniteSums.sum_equal this

Theorem singular_inner_combination_second
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and v ∈ V.
  Then ⟪v, ∑ k, a k • e k⟫ = ∑ k, star (a k) ⋅ ⟪v, e k⟫.
Proof
  We have ⟪v, ∑ k, a k • e k⟫ = star ⟪∑ k, a k • e k, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 _ _
  By singular_inner_combination and conjugate_sum,
      ⟪v, ∑ k, a k • e k⟫ = ∑ k, star (a k ⋅ ⟪e k, v⟫)
    := by rw [this, singular_inner_combination, conjugate_sum]
  We claim that ∀ k ∈ Finset.univ,
      star (a k ⋅ ⟪e k, v⟫) = star (a k) ⋅ ⟪v, e k⟫
    Let k ∈ (Finset.univ : Finset (Fin n))
    By conjugate_mul, star (a k ⋅ ⟪e k, v⟫) = star (a k) ⋅ ⟪v, e k⟫
      := by rw [conjugate_mul, ← InnerProductSpace.inner_product_laws.2.2.2.2 v (e k)]
  By Arta.Almanac.FiniteSums.sum_equal, ⟪v, ∑ k, a k • e k⟫ =
      ∑ k, star (a k) ⋅ ⟪v, e k⟫, as desired
    := by
      rw [‹⟪v, ∑ k, a k • e k⟫ = ∑ k, star (a k ⋅ ⟪e k, v⟫)›]
      exact Arta.Almanac.FiniteSums.sum_equal this

Theorem singular_inner_separates
  Suppose V is finite-dimensional.
  Let x, y ∈ V.
  Suppose ∀ v : V, ⟪v, x⟫ = ⟪v, y⟫.
  Then x = y.
Proof
  We claim that ∀ v : V, rieszFunctional x v = rieszFunctional y v
    Let v ∈ V
    By rieszFunctional, rieszFunctional x v = rieszFunctional y v
      := by rw [rieszFunctional_spec x v, rieszFunctional_spec y v]; exact ‹∀ v : V, ⟪v, x⟫ = ⟪v, y⟫› v
  By linear_map_ext, rieszFunctional x = rieszFunctional y
    := linear_map_ext this
  By 6.58, x = y, as desired
    := (riesz_bijection ‹IsFiniteDimensional V›).1 this

Theorem singular_orthonormal_coordinate
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and j ∈ Fin n.
  Suppose e is orthonormal.
  Then ⟪∑ k, a k • e k, e j⟫ = a j.
Proof
  Define terms = fun k ↦ a k ⋅ ⟪e k, e j⟫
  Define indicator = fun k ↦ if k = j then a j else 0
  By singular_inner_combination, ⟪∑ k, a k • e k, e j⟫ = ∑ k, terms k
    := singular_inner_combination e a (e j)
  We claim that ∀ k ∈ Finset.univ, terms k = indicator k
    Let k ∈ (Finset.univ : Finset (Fin n))
    We consider the cases of k = j
    Case k = j
      Because e is orthonormal, ⟪e k, e j⟫ = 1
        := by rw [‹IsOrthonormal e› k j, ite_eq_left ‹k = j›]
      Then terms k = indicator k
        := by simp only [terms, indicator]; rw [this, ite_eq_left ‹k = j›, ‹k = j›]; ring
    Case k ≠ j
      Because e is orthonormal, ⟪e k, e j⟫ = 0
        := by rw [‹IsOrthonormal e› k j, ite_eq_right ‹k ≠ j›]
      Then terms k = indicator k
        := by simp only [terms, indicator, this, ite_eq_right ‹k ≠ j›]; ring
  By Arta.Almanac.FiniteSums.sum_equal, (∑ k, terms k) = ∑ k, indicator k
    := Arta.Almanac.FiniteSums.sum_equal this
  By Arta.Almanac.FiniteSums.sum_single, ⟪∑ k, a k • e k, e j⟫ = a j, as desired
    := by
      rw [‹⟪∑ k, a k • e k, e j⟫ = ∑ k, terms k›, this]
      exact Arta.Almanac.FiniteSums.sum_single j (a j)

Theorem singular_decomposition_basis_image
  Let T be a linear map from V to W.
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W.
  Suppose e is orthonormal.
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k.
  Then ∀ j, T (e j) = (s j : F) • f j.
Proof
  Let j ∈ Fin m
  Define terms = fun k ↦ (s k ⋅ ⟪e j, e k⟫) • f k
  Define indicator = fun k ↦ if k = j then (s j : F) • f j else 0
  We claim that ∀ k ∈ Finset.univ, terms k = indicator k
    Let k ∈ (Finset.univ : Finset (Fin m))
    We consider the cases of k = j
    Case k = j
      Because e is orthonormal, ⟪e j, e k⟫ = 1
        := by rw [‹IsOrthonormal e› j k, ite_eq_left ‹k = j›.symm]
      We have s k ⋅ ⟪e j, e k⟫ = s k
        := by rw [this]; ring
      Then terms k = indicator k
        := by simp only [terms, indicator]; rw [this, ite_eq_left ‹k = j›, ‹k = j›]
    Case k ≠ j
      Because e is orthonormal, ⟪e j, e k⟫ = 0
        := by rw [‹IsOrthonormal e› j k, ite_eq_right ‹k ≠ j›.symm]
      We have s k ⋅ ⟪e j, e k⟫ = 0
        := by rw [this]; ring
      By 1.30, terms k = indicator k
        := by simp only [terms, indicator, this, ite_eq_right ‹k ≠ j›]; exact zero_smul (f k)
  By Arta.Almanac.FiniteSums.sum_equal, (∑ k, terms k) = ∑ k, indicator k
    := Arta.Almanac.FiniteSums.sum_equal this
  By Arta.Almanac.FiniteSums.sum_single, T (e j) = (s j : F) • f j, as desired
    := by
      rw [‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k› (e j), ← Arta.Almanac.FiniteSums.sum_single j ((s j : F) • f j)]
      exact this

Theorem 7.75 svd_adjoint_pseudoinverse (singular value decomposition of adjoint and pseudoinverse)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Let m ∈ ℕ and s : Fin m → ℝ and e : Fin m → V and f : Fin m → W.
  Suppose s lists the positive singular values of T.
  Suppose ∀ k, 0 < s k.
  Suppose e is orthonormal and f is orthonormal.
  Suppose ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k.
  Then (∀ w : W, adjoint T w = ∑ k, (s k ⋅ ⟪w, f k⟫) • e k) ∧
    ∀ w : W, pseudoinverse T w = ∑ k, (⟪w, f k⟫ / s k) • e k.
Proof
  We have e is orthonormal, and call this he
    := ‹IsOrthonormal e›
  We have f is orthonormal, and call this hf
    := ‹IsOrthonormal f›
  We have ∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition
    := ‹∀ v : V, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k›
  We claim that ∀ w : W, adjoint T w = ∑ k, (s k ⋅ ⟪w, f k⟫) • e k,
      and call this adjoint_formula
    Let w ∈ W
    Define a = fun k : Fin m ↦ s k ⋅ ⟪w, f k⟫
    We claim that ∀ v : V, ⟪v, adjoint T w⟫ = ⟪v, ∑ k, a k • e k⟫
      Let v ∈ V
      By decomposition and singular_inner_combination, ⟪T v, w⟫ =
          ∑ k, (s k ⋅ ⟪v, e k⟫) ⋅ ⟪f k, w⟫
        := by rw [decomposition v, singular_inner_combination]
      By singular_inner_combination_second, ⟪v, ∑ k, a k • e k⟫ =
          ∑ k, star (a k) ⋅ ⟪v, e k⟫
        := singular_inner_combination_second e a v
      We claim that ∀ k ∈ Finset.univ,
          (s k ⋅ ⟪v, e k⟫) ⋅ ⟪f k, w⟫ = star (a k) ⋅ ⟪v, e k⟫
        Let k ∈ (Finset.univ : Finset (Fin m))
        By conjugate_mul and conjugate_real, star (a k) = s k ⋅ ⟪f k, w⟫
          := by rw [show a k = s k ⋅ ⟪w, f k⟫ from rfl,
            conjugate_mul, conjugate_real, ← InnerProductSpace.inner_product_laws.2.2.2.2 (f k) w]
        Then (s k ⋅ ⟪v, e k⟫) ⋅ ⟪f k, w⟫ = star (a k) ⋅ ⟪v, e k⟫
          := by rw [this]; ring
      By Arta.Almanac.FiniteSums.sum_equal, ⟪T v, w⟫ = ⟪v, ∑ k, a k • e k⟫
        := by
          rw [‹⟪T v, w⟫ = ∑ k, (s k ⋅ ⟪v, e k⟫) ⋅ ⟪f k, w⟫›,
            ‹⟪v, ∑ k, a k • e k⟫ = ∑ k, star (a k) ⋅ ⟪v, e k⟫›]
          exact Arta.Almanac.FiniteSums.sum_equal this
      By 7.1, ⟪v, adjoint T w⟫ = ⟪v, ∑ k, a k • e k⟫
        := by rw [← (adjoint_spec T).1 ‹IsFiniteDimensional V› v w]; exact this
    By singular_inner_separates, adjoint T w = ∑ k, a k • e k, as desired
      := singular_inner_separates ‹IsFiniteDimensional V› this
  We claim that ∀ w : W, pseudoinverse T w = ∑ k, (⟪w, f k⟫ / s k) • e k,
      and call this pseudoinverse_formula
    By he, decomposition and singular_decomposition_basis_image,
        ∀ k, T (e k) = (s k : F) • f k, and call this images
      := singular_decomposition_basis_image he decomposition
    We claim that ∀ b : Fin m → F, T (∑ k, (b k / s k) • e k) =
        ∑ k, b k • f k, and call this reciprocal
      Let b ∈ Fin m → F
      By linear_map_combination, T (∑ k, (b k / s k) • e k) =
          ∑ k, (b k / s k) • T (e k)
        := linear_map_combination T e _
      We claim that ∀ k ∈ Finset.univ,
          (b k / s k) • T (e k) = b k • f k
        Let k ∈ (Finset.univ : Finset (Fin m))
        By indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
          := indexed_positive_real_cast_ne_zero ‹∀ k, 0 < s k› k
        By quotient_multiply_cancel, (b k / s k) ⋅ s k = b k
          := quotient_multiply_cancel (b k) this
        By images, (b k / s k) • T (e k) = b k • f k
          := by rw [images k, ← VectorSpace.scalar_associativity, this]
      By Arta.Almanac.FiniteSums.sum_equal,
          T (∑ k, (b k / s k) • e k) = ∑ k, b k • f k
        := by
          rw [‹T (∑ k, (b k / s k) • e k) = ∑ k, (b k / s k) • T (e k)›]
          exact Arta.Almanac.FiniteSums.sum_equal this
    We claim that span f ⊆ range T
      Let y ∈ span f
      Choose b ∈ Fin m → F such that y = ∑ k, b k • f k
        := ‹y ∈ span f›
      By reciprocal, T (∑ k, (b k / s k) • e k) = y
        := by rw [this]; exact reciprocal b
      Then y ∈ range T
        := ⟨_, this⟩
    We claim that range T ⊆ span f
      Let y ∈ range T
      Choose x ∈ V such that T x = y
        := ‹y ∈ range T›
      By decomposition, y = ∑ k, (s k ⋅ ⟪x, e k⟫) • f k
        := by rw [← this]; exact decomposition x
      Then y ∈ span f
        := ⟨_, this⟩
    By Arta.Almanac.Sets.subset_antisymm, span f = range T
      := Arta.Almanac.Sets.subset_antisymm ‹span f ⊆ range T› this
    By hf and 6.25, IsOrthonormalBasis (range T) f, and call this range_basis
      := ⟨hf, orthonormal_linIndep hf, this⟩
    We claim that ∀ z ∈ null T, ∀ k, ⟪z, e k⟫ = 0, and call this kernel_coordinates
      Let z ∈ null T
      Let k ∈ Fin m
      Define coefficients = fun j : Fin m ↦ s j ⋅ ⟪z, e j⟫
      By decomposition, (∑ j, (s j ⋅ ⟪z, e j⟫) • f j) = 0
        := by rw [← decomposition z]; exact ‹z ∈ null T›
      By hf and singular_orthonormal_coordinate, s k ⋅ ⟪z, e k⟫ =
          ⟪∑ j, (s j ⋅ ⟪z, e j⟫) • f j, f k⟫
        := (singular_orthonormal_coordinate coefficients k hf).symm
      By 6.6, s k ⋅ ⟪z, e k⟫ = 0
        := by rw [this, ‹(∑ j, (s j ⋅ ⟪z, e j⟫) • f j) = 0›]; exact inner_basic.2.1 (f k)
      By indexed_positive_real_cast_ne_zero, (s k : F) ≠ 0
        := indexed_positive_real_cast_ne_zero ‹∀ k, 0 < s k› k
      By nonzero_mul_eq_zero, ⟪z, e k⟫ = 0
        := nonzero_mul_eq_zero this ‹s k ⋅ ⟪z, e k⟫ = 0›
    Let w ∈ W
    Define b = fun k : Fin m ↦ ⟪w, f k⟫
    Define x = ∑ k, (b k / s k) • e k
    We claim that x ∈ orthogonalComplement (null T), and call this orthogonal
      Let z ∈ null T
      By singular_inner_combination_second, ⟪z, x⟫ =
          ∑ k, star (b k / s k) ⋅ ⟪z, e k⟫
        := singular_inner_combination_second e _ z
      We claim that ∀ k ∈ Finset.univ,
          star (b k / s k) ⋅ ⟪z, e k⟫ = 0
        Let k ∈ (Finset.univ : Finset (Fin m))
        By kernel_coordinates, star (b k / s k) ⋅ ⟪z, e k⟫ = 0
          := by rw [kernel_coordinates z ‹z ∈ null T› k]; ring
      By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero,
          ⟪z, x⟫ = 0, as desired
        := by
          rw [‹⟪z, x⟫ = ∑ k, star (b k / s k) ⋅ ⟪z, e k⟫›,
            Arta.Almanac.FiniteSums.sum_equal this]
          exact Arta.Almanac.FiniteSums.sum_zero _
    By 3.21, (range T) is finite-dimensional
      := (fundamental_theorem ‹IsFiniteDimensional V› T).1
    By 3.18, (range T) is a subspace of W
      := range_subspace T
    By range_basis and 6.57,
        orthogonalProjection (range T) w = ∑ k, b k • f k
      := (orthogonalProjection_properties this
        ‹IsFiniteDimensional (range T)›).2.2.2.2.2.2.2.2 m f range_basis w
    By reciprocal, T x = orthogonalProjection (range T) w, and call this projected
      := by rw [this]; exact reciprocal b
    By 6.68, pseudoinverse T w ∈ orthogonalComplement (null T) ∧
        T (pseudoinverse T w) = orthogonalProjection (range T) w,
        and call this specified
      := (pseudoinverse_spec T).1 ‹IsFiniteDimensional V› w
    By projected and specified, T x = T (pseudoinverse T w)
      := projected.trans specified.2.symm
    By orthogonal, specified and 6.67, pseudoinverse T w = x, as desired
      := ((restriction_bijection ‹IsFiniteDimensional V› T).1
        x orthogonal (pseudoinverse T w) specified.1 this).symm
  By adjoint_formula and pseudoinverse_formula,
      (∀ w : W, adjoint T w = ∑ k, (s k ⋅ ⟪w, f k⟫) • e k) ∧
        ∀ w : W, pseudoinverse T w = ∑ k, (⟪w, f k⟫ / s k) • e k, as desired
    := ⟨adjoint_formula, pseudoinverse_formula⟩

Theorem singular_positive_list
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Then ∃ s : Fin (dim (range T)) → ℝ, s lists the positive singular values of T.
Proof
  Define positive = fun a : ℝ ↦ decide (0 < a)
  Choose m ∈ ℕ such that ∃ s : Fin m → ℝ, (∀ k, positive (s k) = true) ∧
      List.ofFn s = (List.ofFn (singularValues T)).filter positive ∧
        m = (Finset.univ.filter (fun k ↦ positive (singularValues T k) = true)).card,
      and call this exists_values using Arta.Almanac.FiniteSets.filtered_tuple_exists
    := Arta.Almanac.FiniteSets.filtered_tuple_exists (singularValues T) positive
  Choose s ∈ Fin m → ℝ such that (∀ k, positive (s k) = true) ∧
      List.ofFn s = (List.ofFn (singularValues T)).filter positive ∧
        m = (Finset.univ.filter (fun k ↦ positive (singularValues T k) = true)).card,
      and call this filtered using exists_values
    := exists_values
  By filtered, ∀ k, positive (s k) = true
    := filtered.1
  Hence ∀ k, 0 < s k
    := by simp only [positive, decide_eq_true_eq] at this; exact this
  Define accepted = fun k ↦ positive (singularValues T k) = true
  Define nonzero = fun k ↦ 0 < singularValues T k
  We claim that ∀ k ∈ Finset.univ,
      accepted k ↔ nonzero k
    Let k ∈ (Finset.univ : Finset (Fin (dim V)))
    Then accepted k ↔ nonzero k
      := by simp only [accepted, nonzero, positive, decide_eq_true_eq]
  By Arta.Almanac.FiniteSets.filter_ext, Finset.univ.filter accepted = Finset.univ.filter nonzero
    := Arta.Almanac.FiniteSets.filter_ext this
  Hence (Finset.univ.filter accepted).card = (Finset.univ.filter nonzero).card
    := congrArg Finset.card this
  By filtered, m = (Finset.univ.filter nonzero).card
    := filtered.2.2.trans this
  By 7.68, m = dim (range T)
    := by
      rw [this]
      exact (positive_singularValues
        ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsFiniteDimensional W› ‹W ≠ {0}› T).2.1
  Substituting dim (range T) for m
    := this
  Take s
  By filtered, s lists the positive singular values of T, as desired
    := ⟨‹∀ k, 0 < s k›, filtered.2.1⟩

Theorem 7.80 matrix_svd (matrix version of singular value decomposition)
  Let p, n, m ∈ ℕ and A : Fin p → Fin n → F.
  Suppose rank A = m and 1 ≤ m.
  Then ∃ B : Fin p → Fin m → F, ∃ D : Fin m → Fin m → F, ∃ C : Fin n → Fin m → F,
    (col B) is orthonormal ∧ D is diagonal ∧
      (∀ k, im (D k k) = 0 ∧ 0 < re (D k k)) ∧
      (col C) is orthonormal ∧ A = matrix_product (matrix_product B D) (conjTranspose C).
Proof
  Define standard_domain = fun k : Fin n ↦ fun j : Fin n ↦ if j = k then (1 : F) else 0
  Define standard_codomain = fun k : Fin p ↦ fun j : Fin p ↦ if j = k then (1 : F) else 0
  We have standard_domain is a basis of (Set.univ : Set (Fin n → F)), and call this domain_basis
      using coordinate_basis
    := coordinate_basis n
  We have standard_codomain is a basis of (Set.univ : Set (Fin p → F)), and call this codomain_basis
      using coordinate_basis
    := coordinate_basis p
  By domain_basis and 3.4,
      ∃! L : LinearMap (Fin n → F) (Fin p → F), ∀ k, L (standard_domain k) = col A k
    := linear_map_lemma (col A) domain_basis
  Choose T ∈ LinearMap (Fin n → F) (Fin p → F) such that ∀ k, T (standard_domain k) = col A k,
      and call this columns using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  We claim that ∀ k, T (standard_domain k) = ∑ j, A j k • standard_codomain j
    Let k ∈ Fin n
    By columns and Arta.Almanac.FiniteSums.coordinate_sum, T (standard_domain k) = ∑ j, A j k • standard_codomain j
      := by rw [columns k]; exact (Arta.Almanac.FiniteSums.coordinate_sum (col A k)).symm
  By domain_basis, codomain_basis and matrixOf_characterization, A = matrixOf T standard_domain standard_codomain,
      and call this matrix
    := matrixOf_characterization domain_basis codomain_basis this
  We have (Set.univ : Set (Fin n → F)) is finite-dimensional,
      and call this finite_domain using coordinate_dimension
    := (coordinate_dimension n).1
  We have (Set.univ : Set (Fin p → F)) is finite-dimensional,
      and call this finite_codomain using coordinate_dimension
    := (coordinate_dimension p).1
  By domain_basis, codomain_basis, finite_domain, finite_codomain and 3.78,
      dim (range T) = colRank (matrixOf T standard_domain standard_codomain)
    := dim_range_eq_colRank finite_domain finite_codomain T domain_basis codomain_basis
  We have dim (range T) = m, and call this rank_dimension using matrix
    := by rw [← matrix] at this; exact this.trans ‹rank A = m›
  We claim that (Set.univ : Set (Fin n → F)) ≠ {0}, and call this nonzero_domain
    Suppose (Set.univ : Set (Fin n → F)) = {0}
    By dimension_zero, dim (Set.univ : Set (Fin n → F)) = 0
      := by rw [this]; exact dimension_zero
    By finite_domain and 3.21, dim (Set.univ : Set (Fin n → F)) =
        dim (null T) + dim (range T)
      := (fundamental_theorem finite_domain T).2
    By rank_dimension, m = 0, a contradiction
      := by rw [rank_dimension, ‹dim (Set.univ : Set (Fin n → F)) = 0›] at this; omega
  We claim that (Set.univ : Set (Fin p → F)) ≠ {0}, and call this nonzero_codomain
    Suppose (Set.univ : Set (Fin p → F)) = {0}
    By dimension_zero, dim (Set.univ : Set (Fin p → F)) = 0
      := by rw [this]; exact dimension_zero
    By 3.18, (range T) is a subspace of (Fin p → F)
      := range_subspace T
    By finite_codomain and 2.37, dim (range T) ≤ dim (Set.univ : Set (Fin p → F))
      := dim_le finite_codomain this
    By rank_dimension, m = 0, a contradiction
      := by rw [rank_dimension, ‹dim (Set.univ : Set (Fin p → F)) = 0›] at this; omega
  Choose s ∈ Fin (dim (range T)) → ℝ such that s lists the positive singular values of T,
      and call this values using finite_domain, nonzero_domain, finite_codomain, nonzero_codomain and
      singular_positive_list
    := singular_positive_list finite_domain nonzero_domain finite_codomain nonzero_codomain T
  By rank_dimension, m = dim (range T)
    := rank_dimension.symm
  Substituting dim (range T) for m
    := this
  Define pairing = fun u v : Fin n → F ↦ ∑ j, u j ⋅ star (v j)
  Choose e ∈ Fin (dim (range T)) → (Fin n → F) such that
      ∃ f : Fin (dim (range T)) → (Fin p → F),
        e is orthonormal ∧ f is orthonormal ∧
          ∀ v : Fin n → F, T v = ∑ k, (s k ⋅ pairing v (e k)) • f k
      using finite_domain, nonzero_domain, finite_codomain, nonzero_codomain, values and 7.70
    := singular_value_decomposition (V := Fin n → F) (W := Fin p → F)
      finite_domain nonzero_domain finite_codomain nonzero_codomain
      (m := dim (range T)) values
  Choose f ∈ Fin (dim (range T)) → (Fin p → F) such that
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : Fin n → F, T v = ∑ k, (s k ⋅ pairing v (e k)) • f k,
      and call this decomposition
    := ‹∃ f : Fin (dim (range T)) → (Fin p → F),
      e is orthonormal ∧ f is orthonormal ∧
        ∀ v : Fin n → F, T v = ∑ k, (s k ⋅ pairing v (e k)) • f k›
  Define B = fun j : Fin p ↦ fun k ↦ f k j
  Define D = fun j k : Fin (dim (range T)) ↦ if j = k then (s k : F) else 0
  Define C = fun j : Fin n ↦ fun k ↦ e k j
  We claim that D is diagonal, and call this diagonal
    Let j, k ∈ Fin (dim (range T))
    Suppose j ≠ k
    Then D j k = 0
      := ite_eq_right ‹j ≠ k›
  We claim that ∀ k, im (D k k) = 0 ∧ 0 < re (D k k),
      and call this positive_diagonal
    Let k ∈ Fin (dim (range T))
    We have D k k = s k
      := ite_eq_left rfl
    By real_cast_parts, re (s k : F) = s k ∧ im (s k : F) = 0
      := real_cast_parts (s k)
    By values, im (D k k) = 0 ∧ 0 < re (D k k)
      := by rw [‹D k k = s k›, this.1, this.2]; exact ⟨rfl, values.1 k⟩
  We claim that ∀ i k, matrix_product B D i k = f k i ⋅ s k, and call this right_scaling
    Let i ∈ Fin p
    Let k ∈ Fin (dim (range T))
    By Arta.Almanac.FiniteSums.sum_coordinate_product,
        matrix_product B D i k = f k i ⋅ s k
      := Arta.Almanac.FiniteSums.sum_coordinate_product (B i) (s k) k
  We claim that ∀ j k, pairing (standard_domain j) (e k) = star (e k j), and call this coordinates
    Let j ∈ Fin n
    Let k ∈ Fin (dim (range T))
    Define conjugated = fun i : Fin n ↦ star (e k i)
    By Arta.Almanac.FiniteSums.sum_coordinate_left, pairing (standard_domain j) (e k) = star (e k j)
      := Arta.Almanac.FiniteSums.sum_coordinate_left conjugated j
  We claim that ∀ i j, A i j = matrix_product (matrix_product B D) (conjTranspose C) i j
    Let i ∈ Fin p
    Let j ∈ Fin n
    By columns and decomposition, col A j = ∑ k, (s k ⋅ pairing (standard_domain j) (e k)) • f k
      := by rw [← columns j]; exact decomposition.2.2 (standard_domain j)
    Hence A i j = (∑ k, (s k ⋅ pairing (standard_domain j) (e k)) • f k) i
      := congrFun this i
    By Arta.Almanac.FiniteSums.sum_function_apply,
        A i j = ∑ k, ((s k ⋅ pairing (standard_domain j) (e k)) • f k) i
      := by rw [this]; exact Arta.Almanac.FiniteSums.sum_function_apply Finset.univ _ i
    We claim that ∀ k ∈ Finset.univ,
        ((s k ⋅ pairing (standard_domain j) (e k)) • f k) i =
          matrix_product B D i k ⋅ conjTranspose C k j
      Let k ∈ (Finset.univ : Finset (Fin (dim (range T))))
      We have ((s k ⋅ pairing (standard_domain j) (e k)) • f k) i =
          (s k ⋅ pairing (standard_domain j) (e k)) ⋅ f k i
        := rfl
      We have conjTranspose C k j = star (e k j)
        := rfl
      By coordinates and right_scaling,
          ((s k ⋅ pairing (standard_domain j) (e k)) • f k) i =
            matrix_product B D i k ⋅ conjTranspose C k j
        := by rw [‹((s k ⋅ pairing (standard_domain j) (e k)) • f k) i =
          (s k ⋅ pairing (standard_domain j) (e k)) ⋅ f k i›,
          this, right_scaling i k, coordinates j k]; ring
    By Arta.Almanac.FiniteSums.sum_equal,
        A i j = matrix_product (matrix_product B D) (conjTranspose C) i j
      := by
        rw [‹A i j = ∑ k, ((s k ⋅ pairing (standard_domain j) (e k)) • f k) i›]
        exact Arta.Almanac.FiniteSums.sum_equal this
  Hence A = matrix_product (matrix_product B D) (conjTranspose C)
    := Arta.Almanac.Functions.equal_two_variables this
  Take B
  Take D
  Take C
  By decomposition, diagonal and positive_diagonal,
      (col B) is orthonormal ∧ D is diagonal ∧
        (∀ k, im (D k k) = 0 ∧ 0 < re (D k k)) ∧
        (col C) is orthonormal ∧ A = matrix_product (matrix_product B D) (conjTranspose C), as desired
    := ⟨decomposition.2.1, diagonal, positive_diagonal, decomposition.1, this⟩

end Corpus.Axler
