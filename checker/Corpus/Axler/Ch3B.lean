import Corpus.Axler.Ch3A


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteFamilies (exists_append)
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

Definition 3.11 null (null space)
  Let T be a linear map from V to W.
  Define null T = {v : V | T v = 0}.

Theorem 3.13 null_subspace (the null space is a subspace)
  Let T be a linear map from V to W.
  Then (null T) is a subspace of V.
Proof
  By 3.10, 0 ∈ null T
    := linear_map_zero T
  We claim that (∀ u ∈ null T, ∀ v ∈ null T, u + v ∈ null T)
    Let u, v ∈ null T
    We have T (u + v) = T u + T v
      := LinearMap.additivity T u v
    We have T (u + v) = 0
      := by rw [this, ‹u ∈ null T›, ‹v ∈ null T›, VectorSpace.additive_identity]
    Then u + v ∈ null T
      := this
  We claim that (∀ a : F, ∀ u ∈ null T, a • u ∈ null T)
    Let a ∈ F
    Let u ∈ null T
    We have T (a • u) = a • T u
      := LinearMap.homogeneity T a u
    We have T (a • u) = 0
      := by rw [this, ‹u ∈ null T›, smul_zero]
    Then a • u ∈ null T
      := this
  By 1.34, (null T) is a subspace of V, as desired
    := (subspace_iff (null T)).mpr ⟨‹0 ∈ null T›,
      ‹∀ u ∈ null T, ∀ v ∈ null T, u + v ∈ null T›, this⟩

Definition 3.14 Injective (injective)
  Let T : V → W.
  T is injective iff ∀ u v : V, T u = T v → u = v.

Theorem 3.15 injective_iff_null (injectivity iff null space equals {0})
  Let T be a linear map from V to W.
  Then (T is injective) ↔ null T = {0}.
Proof
  First suppose T is injective
    We have 0 ∈ null T using 3.10
      := linear_map_zero T
    We claim that (∀ v ∈ null T, v = 0)
      Let v ∈ null T
      We have T v = T 0 using 3.10
        := by rw [‹v ∈ null T›, linear_map_zero T]
      Hence v = 0
        := ‹Injective (T : V → W)› v 0 this
    By Arta.Almanac.Sets.equal_singleton, null T = {0}, as desired
      := (Arta.Almanac.Sets.equal_singleton (null T) 0).mpr ⟨‹0 ∈ null T›, this⟩
  Conversely, suppose null T = {0}
    Let u, v ∈ V
    Suppose T u = T v
    We have T (u - v) = T u - T v using linear_map_sub
      := linear_map_sub T u v
    Hence u - v ∈ null T using sub_eq_zero
      := by rw [(sub_eq_zero (T u) (T v)).mpr ‹T u = T v›] at this; exact this
    We have u - v = 0
      := by rw [‹null T = {0}›] at this; exact this
    Hence u = v, as desired
      := (sub_eq_zero u v).mp this

Definition 3.16 range (range)
  Let T be a linear map from V to W.
  Define range T = {w : W | ∃ v : V, T v = w}.

Theorem 3.18 range_subspace (the range is a subspace)
  Let T be a linear map from V to W.
  Then (range T) is a subspace of W.
Proof
  We have T 0 = 0 using 3.10
    := linear_map_zero T
  We have 0 ∈ range T
    := ⟨0, this⟩
  We claim that (∀ x ∈ range T, ∀ y ∈ range T, x + y ∈ range T)
    Let x, y ∈ range T
    Choose u ∈ V such that T u = x
      := ‹x ∈ range T›
    Choose v ∈ V such that T v = y
      := ‹y ∈ range T›
    We have T (u + v) = x + y
      := by rw [LinearMap.additivity, ‹T u = x›, ‹T v = y›]
    Then x + y ∈ range T
      := ⟨u + v, this⟩
  We claim that (∀ a : F, ∀ y ∈ range T, a • y ∈ range T)
    Let a ∈ F
    Let y ∈ range T
    Choose v ∈ V such that T v = y
      := ‹y ∈ range T›
    We have T (a • v) = a • y
      := by rw [LinearMap.homogeneity, ‹T v = y›]
    Then a • y ∈ range T
      := ⟨a • v, this⟩
  By 1.34, (range T) is a subspace of W, as desired
    := (subspace_iff (range T)).mpr ⟨‹0 ∈ range T›,
      ‹∀ x ∈ range T, ∀ y ∈ range T, x + y ∈ range T›, this⟩

Definition 3.19 Surjective (surjective)
  Let T : V → W.
  T is surjective iff ∀ w : W, ∃ v : V, T v = w.

Theorem 3.21 fundamental_theorem (fundamental theorem of linear maps)
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then (range T) is finite-dimensional ∧
    dim V = dim (null T) + dim (range T).
Proof
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V›
      (U := null T) this
  Choose m ∈ ℕ such that ∃ u : Fin m → V, u is a basis of (null T) using finite_basis
    := finite_basis (U := null T) this
  Choose u ∈ Fin m → V such that u is a basis of (null T)
    := ‹∃ u : Fin m → V, IsBasis u (null T)›
  We have dim (null T) = m using dim_eq_length
    := dim_eq_length ‹IsBasis u (null T)›
  Choose n ∈ ℕ such that ∃ v : Fin n → V,
      (the list u 0, …, u (m - 1), v 0, …, v (n - 1)) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› ‹IsBasis u (null T)›.1
  Choose v ∈ Fin n → V such that (the list u 0, …, u (m - 1), v 0, …, v (n - 1)) is a basis of V
    := ‹∃ v : Fin n → V, IsBasis (Fin.append u v) Set.univ›
  Define w = fun k : Fin n ↦ T (v k)
  We have dim V = m + n using dim_eq_length
    := dim_eq_length ‹IsBasis (Fin.append u v) Set.univ›
  We claim that (∀ k : Fin m, T (u k) = 0)
    Let k ∈ Fin m
    By basis_vectors_mem, u k ∈ null T
      := basis_vectors_mem ‹IsBasis u (null T)› k
    Then T (u k) = 0
      := this
  We claim that (∀ a : Fin m → F, T (∑ k, a k • u k) = 0)
    Let a ∈ Fin m → F
    We claim that (∀ k : Fin m, a k • T (u k) = 0)
      Let k ∈ Fin m
      Then a k • T (u k) = 0
        := by rw [‹∀ k : Fin m, T (u k) = 0› k, smul_zero]
    Then T (∑ k, a k • u k) = 0 using linear_map_combination, sum_equal and sum_zero
      := by rw [linear_map_combination T u a, sum_equal (S := Finset.univ) (fun k _ ↦ this k),
        sum_zero Finset.univ]
  We claim that (∀ x : V, ∃ b : Fin n → F, T x = ∑ k, b k • T (v k))
    Let x ∈ V
    By 2.28, ∃! c : Fin (m + n) → F, x = ∑ k, c k • (the list u 0, …, u (m - 1), v 0, …, v (n - 1)) k
      := (isBasis_iff_unique (Fin.append u v)).mp ‹IsBasis (Fin.append u v) Set.univ› x
    Choose c ∈ Fin (m + n) → F such that x = ∑ k, c k • (the list u 0, …, u (m - 1), v 0, …, v (n - 1)) k
      := Arta.Almanac.Logic.unique_exists this
    By exists_append, choose a ∈ Fin m → F and b ∈ Fin n → F such that
        c = the list a 0, …, a (m - 1), b 0, …, b (n - 1)
      := exists_append c
    We have x = (∑ k, a k • u k) + ∑ k, b k • v k using sum_append_coefficients
      := by
        rw [‹x = ∑ k, c k • Fin.append u v k›, ‹c = Fin.append a b›]
        exact sum_append_coefficients u v a b
    We have T x = ∑ k, b k • T (v k)
      := by rw [this, LinearMap.additivity,
        ‹∀ a : Fin m → F, T (∑ k, a k • u k) = 0›,
        linear_map_combination, VectorSpace.commutativity, VectorSpace.additive_identity]
    Take b
    Then T x = ∑ k, b k • T (v k), as desired
      := this
  We claim that (span w ⊆ range T)
    Let y ∈ span w
    Choose b ∈ Fin n → F such that y = ∑ k, b k • T (v k)
      := ‹y ∈ span w›
    We have T (∑ k, b k • v k) = y using linear_map_combination
      := by rw [linear_map_combination T v b, ‹y = ∑ k, b k • T (v k)›]
    Take ∑ k, b k • v k
    Then T (∑ k, b k • v k) = y, as desired
      := this
  We claim that (range T ⊆ span w)
    Let y ∈ range T
    Choose x ∈ V such that T x = y
      := ‹y ∈ range T›
    Choose b ∈ Fin n → F such that T x = ∑ k, b k • T (v k)
      := ‹∀ x : V, ∃ b : Fin n → F, T x = ∑ k, b k • T (v k)› x
    We have y = ∑ k, b k • T (v k)
      := ‹T x = y›.symm.trans ‹T x = ∑ k, b k • T (v k)›
    Then y ∈ span w
      := ⟨b, this⟩
  We have w spans (range T) using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm
      ‹span w ⊆ range T› this
  We have (range T) is finite-dimensional
    := ⟨n, w, this⟩
  We claim that (w is linearly independent)
    Let c ∈ Fin n → F
    Suppose (∑ k, c k • T (v k)) = 0
    We have T (∑ k, c k • v k) = 0 using linear_map_combination
      := by rw [linear_map_combination T v c, this]
    We have (∑ k, c k • v k) ∈ span u
      := by rw [‹IsBasis u (null T)›.2]; exact this
    Choose d ∈ Fin m → F such that (∑ k, c k • v k) = ∑ k, d k • u k
      := this
    We have (∑ k, (-d k) • u k) + ∑ k, c k • v k = 0 using combination_neg
      := by rw [combination_neg, ‹(∑ k, c k • v k) = ∑ k, d k • u k›, VectorSpace.commutativity, inverse_equation]
    By linIndep_append_coefficients, (∀ k, -d k = 0) ∧ (∀ k, c k = 0)
      := linIndep_append_coefficients ‹IsBasis (Fin.append u v) Set.univ›.1 this
    Thus ∀ k, c k = 0
      := this.2
  We have w is a basis of (range T)
    := ⟨this, ‹Spans w (range T)›⟩
  We have dim (range T) = n using dim_eq_length
    := dim_eq_length this
  Thus (range T) is finite-dimensional ∧
      dim V = dim (null T) + dim (range T), as desired
    := ⟨‹IsFiniteDimensional (range T)›,
      by rw [‹dim (null T) = m›, this, ‹dim V = m + n›]⟩

Theorem dimension_zero
  dim ({0} : Set V) = 0.
Proof
  Define e = fun i : Fin 0 ↦ (Fin.elim0 i : V)
  We claim that (e is linearly independent)
    Let a ∈ Fin 0 → F
    Suppose (∑ k, a k • e k) = 0
    Let k ∈ Fin 0
    Then a k = 0
      := Fin.elim0 k
  We claim that (∀ x ∈ span e, x = 0)
    Let x ∈ span e
    Choose a ∈ Fin 0 → F such that x = ∑ k, a k • e k
      := ‹x ∈ span e›
    Then x = 0 using sum_fin_zero
      := by rw [‹x = ∑ k, a k • e k›]; exact sum_fin_zero _
  We have 0 ∈ span e using 2.6
    := (span_smallest e).1.2.2.1
  We have e spans {0} using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton (span e) 0).mpr ⟨this, ‹∀ x ∈ span e, x = 0›⟩
  By dim_eq_length, dim ({0} : Set V) = 0
    := dim_eq_length (v := e) ⟨‹LinIndep e›, this⟩

Theorem 3.22 not_injective_of_lt (linear map to a lower-dimensional space is not injective)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose dim W < dim V.
  Let T be a linear map from V to W.
  Then ¬ (T is injective).
Proof
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 2.37, dim (range T) ≤ dim W
    := dim_le ‹IsFiniteDimensional W› this
  Hence 0 < dim (null T)
    := by omega
  Suppose for a contradiction that T is injective
  By 3.15, null T = {0}
    := (injective_iff_null T).mp this
  Hence dim (null T) = 0 using dimension_zero
    := by rw [this]; exact dimension_zero
  This is a contradiction

Theorem 3.24 not_surjective_of_lt (linear map to a higher-dimensional space is not surjective)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose dim V < dim W.
  Let T be a linear map from V to W.
  Then ¬ (T is surjective).
Proof
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  Hence dim (range T) < dim W
    := by omega
  Suppose for a contradiction that T is surjective
  We claim that (∀ w : W, w ∈ range T)
    Let w ∈ W
    Then w ∈ range T
      := ‹Surjective (T : V → W)› w
  We have range T = Set.univ using Arta.Almanac.Sets.eq_univ_of_forall
    := Arta.Almanac.Sets.eq_univ_of_forall this
  This is a contradiction

Theorem coordinate_basis
  Let n ∈ ℕ.
  Then (fun k : Fin n ↦ fun j : Fin n ↦ if j = k then 1 else 0)
    is a basis of (Set.univ : Set (Fin n → F)).
Proof
  By 2.28, it suffices to show that ∀ x : Fin n → F,
      ∃! a : Fin n → F, x = ∑ k, a k • (fun j : Fin n ↦ if j = k then 1 else 0)
    := (isBasis_iff_unique _).mpr
  Let x ∈ Fin n → F
  Take x
  Then x = ∑ k, x k • (fun j : Fin n ↦ if j = k then 1 else 0), as desired
    := (coordinate_sum x).symm
  Let a ∈ Fin n → F
    Suppose x = ∑ k, a k • (fun j : Fin n ↦ if j = k then 1 else 0)
    Hence a = x using coordinate_sum
      := by rw [this]; exact (coordinate_sum a).symm

Theorem coordinate_dimension
  Let n ∈ ℕ.
  Then (Set.univ : Set (Fin n → F)) is finite-dimensional ∧
    dim (Set.univ : Set (Fin n → F)) = n.
Proof
  By coordinate_basis, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := ⟨n, _, (coordinate_basis n).2⟩
  By coordinate_basis, (fun k : Fin n ↦ fun j : Fin n ↦ if j = k then 1 else 0)
      is a basis of (Set.univ : Set (Fin n → F))
    := coordinate_basis n
  We have dim (Set.univ : Set (Fin n → F)) = n using dim_eq_length
    := dim_eq_length this
  Then (Set.univ : Set (Fin n → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin n → F)) = n
    := ⟨‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›, this⟩

Theorem system_map
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Then ∃ T : LinearMap (Fin n → F) (Fin m → F),
    ∀ x j, T x j = ∑ k, A j k ⋅ x k.
Proof
  Define f = fun x : Fin n → F ↦ fun j : Fin m ↦ ∑ k, A j k ⋅ x k
  We claim that (∀ x y : Fin n → F, f (x + y) = f x + f y)
    Let x, y ∈ Fin n → F
    We claim that (∀ j : Fin m, f (x + y) j = (f x + f y) j)
      Let j ∈ Fin m
      We claim that (∀ k : Fin n, A j k ⋅ (x k + y k) = A j k ⋅ x k + A j k ⋅ y k)
        Let k ∈ Fin n
        Then A j k ⋅ (x k + y k) = A j k ⋅ x k + A j k ⋅ y k
          := by ring
      Then f (x + y) j = ∑ k, (A j k ⋅ x k + A j k ⋅ y k) using sum_equal
                         := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
                       = (f x + f y) j using sum_add_distrib
                         := sum_add_distrib _ _ _
    Then f (x + y) = f x + f y
      := funext this
  We claim that (∀ a : F, ∀ x : Fin n → F, f (a • x) = a • f x)
    Let a ∈ F
    Let x ∈ Fin n → F
    We claim that (∀ j : Fin m, f (a • x) j = (a • f x) j)
      Let j ∈ Fin m
      We claim that (∀ k : Fin n, A j k ⋅ (a ⋅ x k) = a ⋅ (A j k ⋅ x k))
        Let k ∈ Fin n
        Then A j k ⋅ (a ⋅ x k) = a ⋅ (A j k ⋅ x k)
          := by ring
      Then f (a • x) j = ∑ k, a ⋅ (A j k ⋅ x k) using sum_equal
                         := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
                       = (a • f x) j using mul_sum
                         := (mul_sum _ _ _).symm
    Then f (a • x) = a • f x
      := funext this
  Choose T ∈ LinearMap (Fin n → F) (Fin m → F) such that ∀ x j, T x j = f x j
    := ⟨⟨f, ‹∀ x y : Fin n → F, f (x + y) = f x + f y›, this⟩, fun _ _ ↦ rfl⟩
  Take T
  Then ∀ x j, T x j = ∑ k, A j k ⋅ x k, as desired
    := ‹∀ x j, T x j = f x j›

Theorem 3.26 homogeneous_system (homogeneous system of linear equations)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Suppose 0 < m and 0 < n and m < n.
  Then ∃ x : Fin n → F, x ≠ 0 ∧ ∀ j, ∑ k, A j k ⋅ x k = 0.
Proof
  Choose T ∈ LinearMap (Fin n → F) (Fin m → F) such that
      ∀ x j, T x j = ∑ k, A j k ⋅ x k using system_map
    := system_map A
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := (coordinate_dimension n).1
  By coordinate_dimension, (Set.univ : Set (Fin m → F)) is finite-dimensional
    := (coordinate_dimension m).1
  We have dim (Set.univ : Set (Fin m → F)) < dim (Set.univ : Set (Fin n → F))
      using coordinate_dimension
    := by rw [(coordinate_dimension m).2, (coordinate_dimension n).2]; omega
  By 3.22, ¬ (T is injective)
    := not_injective_of_lt ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
      ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› this T
  We claim that (null T ≠ {0})
    Suppose null T = {0}
    By 3.15, T is injective
      := (injective_iff_null T).mpr this
    This is a contradiction
  We have 0 ∈ null T using 3.10
    := linear_map_zero T
  We have null T = {0} ↔ 0 ∈ null T ∧ ∀ x ∈ null T, x = 0 using Arta.Almanac.Sets.equal_singleton
    := Arta.Almanac.Sets.equal_singleton (null T) 0
  Hence ∃ x ∈ null T, x ≠ 0
    := by inspection
  Choose x ∈ null T such that x ≠ 0
    := this
  Take x
    := ‹x ∈ null T ∧ x ≠ 0›.2
  Let j ∈ Fin m
  We have T x j = 0
    := congrFun ‹x ∈ null T ∧ x ≠ 0›.1 j
  Hence ∑ k, A j k ⋅ x k = 0, as desired
    := by rw [← ‹∀ x j, T x j = ∑ k, A j k ⋅ x k› x j, this]

Theorem 3.28 overdetermined_system (system with more equations than variables)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Suppose 0 < m and 0 < n and n < m.
  Then ∃ c : Fin m → F, ¬ ∃ x : Fin n → F, ∀ j, ∑ k, A j k ⋅ x k = c j.
Proof
  Choose T ∈ LinearMap (Fin n → F) (Fin m → F) such that
      ∀ x j, T x j = ∑ k, A j k ⋅ x k using system_map
    := system_map A
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := (coordinate_dimension n).1
  By coordinate_dimension, (Set.univ : Set (Fin m → F)) is finite-dimensional
    := (coordinate_dimension m).1
  We have dim (Set.univ : Set (Fin n → F)) < dim (Set.univ : Set (Fin m → F))
      using coordinate_dimension
    := by rw [(coordinate_dimension n).2, (coordinate_dimension m).2]; omega
  By 3.24, ¬ (T is surjective)
    := not_surjective_of_lt ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
      ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› this T
  We have ∃ c : Fin m → F, ¬ ∃ x : Fin n → F, T x = c
    := Classical.not_forall.mp this
  Choose c ∈ Fin m → F such that ¬ ∃ x : Fin n → F, T x = c
    := this
  Take c
  Suppose for a contradiction that ∃ x : Fin n → F, ∀ j, ∑ k, A j k ⋅ x k = c j
  Choose x ∈ Fin n → F such that ∀ j, ∑ k, A j k ⋅ x k = c j
    := this
  We claim that (∀ j, T x j = c j)
    Let j ∈ Fin m
    Then T x j = c j
      := by rw [‹∀ x j, T x j = ∑ k, A j k ⋅ x k› x j, ‹∀ j, ∑ k, A j k ⋅ x k = c j› j]
  We have T x = c
    := funext this
  This is a contradiction

end Corpus.Axler
