import Corpus.Axler.Ch3C


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ

Definition 3.59 IsInvertible (invertible linear map)
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  T is invertible iff
    ∃ S : LinearMap (F := F) W V,
      S ⋅ T = I ∧ T ⋅ S = I (V := W)

Definition 3.59(b) IsInverse (inverse of a linear map)
  Let V be a vector space over F
  Let W be a vector space over F
  Let S be a linear map from W to V
  Let T be a linear map from V to W
  S is an inverse of T iff S ⋅ T = I ∧ T ⋅ S = I (V := W)

Theorem 3.60 unique_inverse (inverse is unique)
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  Suppose T is invertible
  Then ∃! S : LinearMap (F := F) W V, S is an inverse of T
Proof
  Choose S ∈ LinearMap W V such that
      S ⋅ T = I ∧ T ⋅ S = I (V := W)
    := ‹IsInvertible T›
  Take S
  Then S is an inverse of T, as desired
    := ‹S ⋅ T = I ∧ T ⋅ S = I (V := W)›
  Let R ∈ LinearMap W V
    Suppose R is an inverse of T
    We claim that (∀ w : W, R w = S w)
      Let w ∈ W
      We have R w = R (T (S w))
        := by rw [← map_comp_spec T S w,
          ‹S ⋅ T = I ∧ T ⋅ S = I (V := W)›.2, map_id_spec w]
      We have R w = (R ⋅ T) (S w)
        := by rw [map_comp_spec R T (S w)]; exact this
      Thus R w = S w
        := by rw [this, ‹IsInverse R T›.1, map_id_spec (S w)]
    By linear_map_ext, R = S, as desired
      := linear_map_ext this

Definition 3.61 inverse (inverse)
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  Define inverse T to be the unique S ∈ LinearMap (F := F) W V such that
    ((T is invertible) → S is an inverse of T) ∧ (¬ (T is invertible) → S = 0)
Proof of existence and uniqueness
  We consider the cases T is invertible and ¬ (T is invertible)
  Case T is invertible
    By 3.60, ∃! S : LinearMap W V, S is an inverse of T
      := unique_inverse ‹IsInvertible T›
    Choose S ∈ LinearMap W V such that S is an inverse of T
      := Arta.Almanac.Logic.unique_exists this
    We claim that (¬ (T is invertible) → S = 0)
      Suppose ¬ (T is invertible)
      Then S = 0
        := (this ‹IsInvertible T›).elim
    Take S
    Then ((T is invertible) → S is an inverse of T) ∧ (¬ (T is invertible) → S = 0), as desired
      := ⟨fun _ ↦ ‹IsInverse S T›, this⟩
    Let R ∈ LinearMap W V
      Suppose ((T is invertible) → R is an inverse of T) ∧ (¬ (T is invertible) → R = 0)
      We have R is an inverse of T
        := this.1 ‹IsInvertible T›
      Hence R = S, as desired using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal ‹∃! S : LinearMap (F := F) W V, IsInverse S T› this
          ‹IsInverse S T›
  Case ¬ (T is invertible)
    We claim that ((T is invertible) → (0 : LinearMap W V) is an inverse of T)
      Suppose T is invertible
      Then (0 : LinearMap W V) is an inverse of T
        := (‹¬ IsInvertible T› this).elim
    Take 0
    Then ((T is invertible) → (0 : LinearMap W V) is an inverse of T) ∧
        (¬ (T is invertible) → (0 : LinearMap W V) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let R ∈ LinearMap W V
      Suppose ((T is invertible) → R is an inverse of T) ∧ (¬ (T is invertible) → R = 0)
      Then R = 0, as desired
        := this.2 ‹¬ IsInvertible T›

Theorem 3.63 invertible_iff (invertibility iff injectivity and surjectivity)
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  Then (T is invertible) ↔ (T : V → W) is injective ∧ (T : V → W) is surjective
Proof
  First suppose T is invertible
    We have (inverse T) is an inverse of T using 3.61
      := (inverse_spec T).1 ‹IsInvertible T›
    We claim that (T is injective)
      Let u, v ∈ V
      Suppose T u = T v
      We have inverse T (T u) = inverse T (T v)
        := congrArg (fun w ↦ inverse T w) this
      Hence u = v
        := by rw [← map_comp_spec, ← map_comp_spec,
          ‹IsInverse (inverse T) T›.1, map_id_spec, map_id_spec] at this; exact this
    We claim that (T is surjective)
      Let w ∈ W
      Take inverse T w
      We have (T ⋅ inverse T) w = w
        := by rw [‹IsInverse (inverse T) T›.2, map_id_spec w]
      Thus T (inverse T w) = w, as desired
        := by rw [← map_comp_spec T (inverse T) w]; exact this
    Then T is injective ∧ T is surjective, as desired
      := ⟨‹Function.Injective (fun v ↦ T v)›, this⟩
  Conversely, suppose T is injective ∧ T is surjective
    We have T is injective
      := this.1
    We have T is surjective
      := ‹Function.Injective (fun v ↦ T v) ∧ Function.Surjective (fun v ↦ T v)›.2
    Choose s ∈ W → V such that ∀ w, T (s w) = w
      := Classical.axiomOfChoice ‹Function.Surjective (fun v ↦ T v)›
    We claim that (∀ v : V, s (T v) = v)
      Let v ∈ V
      We have T (s (T v)) = T v
        := ‹∀ w, T (s w) = w› (T v)
      Hence s (T v) = v
        := ‹Function.Injective (fun v ↦ T v)› this
    We claim that (∀ w₁ w₂ : W, s (w₁ + w₂) = s w₁ + s w₂)
      Let w₁, w₂ ∈ W
      We have T (s w₁ + s w₂) = w₁ + w₂
        := by rw [LinearMap.additivity, ‹∀ w, T (s w) = w›, ‹∀ w, T (s w) = w›]
      Hence T (s (w₁ + w₂)) = T (s w₁ + s w₂)
        := by rw [‹∀ w, T (s w) = w›, this]
      Hence s (w₁ + w₂) = s w₁ + s w₂
        := ‹Function.Injective (fun v ↦ T v)› this
    We claim that (∀ a : F, ∀ w : W, s (a • w) = a • s w)
      Let a ∈ F
      Let w ∈ W
      We have T (a • s w) = a • w
        := by rw [LinearMap.homogeneity, ‹∀ w, T (s w) = w›]
      Hence T (s (a • w)) = T (a • s w)
        := by rw [‹∀ w, T (s w) = w›, this]
      Hence s (a • w) = a • s w
        := ‹Function.Injective (fun v ↦ T v)› this
    Choose S ∈ LinearMap W V such that ∀ w, S w = s w
      := ⟨⟨s, ‹∀ w₁ w₂ : W, s (w₁ + w₂) = s w₁ + s w₂›, this⟩, fun _ ↦ rfl⟩
    We claim that (∀ v : V, (S ⋅ T) v = I v)
      Let v ∈ V
      Then (S ⋅ T) v = I v
        := by rw [map_comp_spec, ‹∀ w, S w = s w›, ‹∀ v : V, s (T v) = v›, map_id_spec]
    We have S ⋅ T = I using linear_map_ext
      := linear_map_ext this
    We claim that (∀ w : W, (T ⋅ S) w = I (V := W) w)
      Let w ∈ W
      Then (T ⋅ S) w = I (V := W) w
        := by rw [map_comp_spec, ‹∀ w, S w = s w›, ‹∀ w, T (s w) = w›, map_id_spec]
    We have T ⋅ S = I (V := W) using linear_map_ext
      := linear_map_ext this
    Take S
    Then S ⋅ T = I ∧ T ⋅ S = I (V := W), as desired
      := ⟨‹S ⋅ T = I›, this⟩

Theorem dimension_zero_iff
  Let V be a vector space over F
  Let U ⊆ V
  Suppose U is a subspace of V and U is finite-dimensional
  Then dim U = 0 ↔ U = {0}
Proof
  First suppose dim U = 0
    Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
      := finite_basis (U := U) ‹IsFiniteDimensional U›
    Choose u ∈ Fin n → V such that u is a basis of U
      := ‹∃ u : Fin n → V, IsBasis u U›
    By dim_eq_length, n = 0
      := by rw [← dim_eq_length ‹IsBasis u U›]; exact ‹dim U = 0›
    We claim that (∀ x ∈ U, x = 0)
      Let x ∈ U
      We have x ∈ span u
        := by rw [‹IsBasis u U›.2]; exact ‹x ∈ U›
      Choose a ∈ Fin n → F such that x = ∑ j, a j • u j
        := this
      We claim that (∀ j : Fin n, a j • u j = 0)
        Let j ∈ Fin n
        We have j.val < n
          := j.isLt
        Then a j • u j = 0
          := by omega
      Then x = 0 using sum_equal and sum_zero
        := by rw [‹x = ∑ j, a j • u j›, sum_equal (S := Finset.univ) (fun j _ ↦ this j),
          sum_zero Finset.univ]
    Then U = {0}, as desired using Arta.Almanac.Sets.equal_singleton
      := (Arta.Almanac.Sets.equal_singleton U 0).mpr ⟨‹Subspace U›.2.2.1, this⟩
  Conversely, suppose U = {0}
    By dimension_zero, dim U = 0, as desired
      := by rw [this]; exact dimension_zero

Theorem range_eq_univ
  Let V and W be vector spaces over F
  Let T be a linear map from V to W
  Then (T : V → W) is surjective ↔ range T = Set.univ
Proof
  First suppose T is surjective
    Then range T = Set.univ, as desired using Arta.Almanac.Sets.eq_univ_of_forall
      := Arta.Almanac.Sets.eq_univ_of_forall ‹Function.Surjective (fun v ↦ T v)›
  Conversely, suppose range T = Set.univ
    Let w ∈ W
    We have w ∈ range T
      := by rw [‹range T = Set.univ›]; exact trivial
    Then ∃ v : V, T v = w, as desired
      := this

Theorem injective_iff_surjective
  Let V and W be vector spaces over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Suppose dim V = dim W
  Let T be a linear map from V to W
  Then (T : V → W) is injective ↔ (T : V → W) is surjective
Proof
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  First suppose T is injective
    By 3.15, null T = {0}
      := (injective_iff_null T).mp ‹Function.Injective (fun v ↦ T v)›
    By dimension_zero, dim (null T) = 0
      := by rw [this]; exact dimension_zero
    Hence dim (range T) = dim W
      := by omega
    By 3.18, (range T) is a subspace of W
      := range_subspace T
    By this and 2.39, range T = Set.univ
      := eq_univ_of_dim_eq ‹IsFiniteDimensional W› this
        ‹dim (range T) = dim W›
    By range_eq_univ, T is surjective, as desired
      := (range_eq_univ T).mpr this
  Conversely, suppose T is surjective
    By range_eq_univ, range T = Set.univ
      := (range_eq_univ T).mp ‹Function.Surjective (fun v ↦ T v)›
    We have dim (range T) = dim W
      := congrArg dim this
    Hence dim (null T) = 0
      := by omega
    By 3.13, (null T) is a subspace of V
      := null_subspace T
    By 2.25, (null T) is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional V› this
    By this and dimension_zero_iff, null T = {0}
      := (dimension_zero_iff ‹Subspace (null T)› this).mp ‹dim (null T) = 0›
    By 3.15, T is injective, as desired
      := (injective_iff_null T).mpr this

Theorem 3.65 invertible_injective_surjective (injectivity is equivalent to surjectivity)
  Let V be a vector space over F
  Let W be a vector space over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Suppose dim V = dim W
  Let T be a linear map from V to W
  Then the following are equivalent:
    (a) T is invertible;
    (b) (T : V → W) is injective;
    (c) (T : V → W) is surjective
Proof
  We have T is injective ↔ T is surjective using injective_iff_surjective
    := injective_iff_surjective ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› ‹dim V = dim W› T
  By 3.63, (T is invertible) ↔ T is injective ∧ T is surjective
    := invertible_iff T
  We claim that ((T is invertible) ↔ T is injective)
    First suppose T is invertible
      Then T is injective, as desired
        := (‹IsInvertible T ↔ Function.Injective (fun v ↦ T v) ∧ Function.Surjective (fun v ↦ T v)›.mp this).1
    Conversely, suppose T is injective
      We have T is surjective
        := ‹Function.Injective (fun v ↦ T v) ↔ Function.Surjective (fun v ↦ T v)›.mp this
      By 3.63, T is invertible, as desired
        := (invertible_iff T).mpr ⟨‹Function.Injective (fun v ↦ T v)›, this⟩
  Then (a), (b), and (c) are equivalent, as desired
    := ⟨this, ‹Function.Injective (fun v ↦ T v) ↔ Function.Surjective (fun v ↦ T v)›, trivial⟩

Theorem right_inverse_of_left_inverse
  Let V and W be vector spaces over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Suppose dim V = dim W
  Let S be a linear map from W to V
  Let T be a linear map from V to W
  Suppose S ⋅ T = I (V := V)
  Then T ⋅ S = I (V := W)
Proof
  We claim that (T is injective)
    Let u, v ∈ V
    Suppose T u = T v
    We have S (T u) = S (T v)
      := congrArg S this
    Then u = v
      := by rw [← map_comp_spec, ← map_comp_spec, ‹S ⋅ T = I›,
        map_id_spec, map_id_spec] at this; exact this
  By injective_iff_surjective, T is surjective
    := (injective_iff_surjective ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› ‹dim V = dim W› T).mp this
  By 3.63, T is invertible
    := (invertible_iff T).mpr ⟨‹Function.Injective (fun v ↦ T v)›, this⟩
  By 3.61, (inverse T) is an inverse of T
    := (inverse_spec T).1 this
  We claim that (∀ w : W, S w = inverse T w)
    Let w ∈ W
    We have T (inverse T w) = w
      := by rw [← map_comp_spec T (inverse T) w, ‹IsInverse (inverse T) T›.2, map_id_spec w]
    We have S w = S (T (inverse T w))
      := congrArg S this.symm
    Then S w = inverse T w
      := by rw [← map_comp_spec, ‹S ⋅ T = I›, map_id_spec] at this; exact this
  By linear_map_ext, S = inverse T
    := linear_map_ext this
  Then T ⋅ S = I (V := W)
    := by rw [this]; exact ‹IsInverse (inverse T) T›.2

Theorem 3.68 comp_eq_id_iff (ST = I iff TS = I on vector spaces of the same dimension)
  Let V be a vector space over F
  Let W be a vector space over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Suppose dim V = dim W
  Let S be a linear map from W to V
  Let T be a linear map from V to W
  Then S ⋅ T = I (V := V) ↔ T ⋅ S = I (V := W)
Proof
  First suppose S ⋅ T = I
    By right_inverse_of_left_inverse, T ⋅ S = I (V := W), as desired
      := right_inverse_of_left_inverse ‹IsFiniteDimensional V›
        ‹IsFiniteDimensional W› ‹dim V = dim W› this
  Conversely, suppose T ⋅ S = I (V := W)
    By right_inverse_of_left_inverse, S ⋅ T = I, as desired
      := right_inverse_of_left_inverse ‹IsFiniteDimensional W›
        ‹IsFiniteDimensional V› ‹dim V = dim W›.symm (S := T) (T := S) this

Definition 3.69 Isomorphism (isomorphism)
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  T is an isomorphism iff T is invertible

Definition 3.69(b) Isomorphic (isomorphic vector spaces)
  Let V be a vector space over F
  Let W be a vector space over F
  Define Isomorphic = ∃ T : LinearMap (F := F) V W, T is an isomorphism

Theorem invertible_dimension
  Let V and W be vector spaces over F
  Suppose V is finite-dimensional
  Let T be a linear map from V to W
  Suppose T is invertible
  Then W is finite-dimensional ∧ dim V = dim W
Proof
  By 3.63, T is injective ∧ T is surjective
    := (invertible_iff T).mp ‹IsInvertible T›
  By 3.15, null T = {0}
    := (injective_iff_null T).mp this.1
  By range_eq_univ, range T = Set.univ
    := (range_eq_univ T).mp ‹Function.Injective (fun v ↦ T v) ∧ Function.Surjective (fun v ↦ T v)›.2
  By 3.21, (range T) is finite-dimensional ∧
      dim V = dim (null T) + dim (range T)
    := fundamental_theorem ‹IsFiniteDimensional V› T
  Then W is finite-dimensional ∧ dim V = dim W
    := by rw [‹null T = {0}›, dimension_zero, Nat.zero_add, ‹range T = Set.univ›] at this; exact this

Theorem basis_of_dimension
  Let V be a vector space over F
  Suppose V is finite-dimensional
  Then ∃ v : Fin (dim V) → V, v is a basis of V
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V using finite_basis
    := finite_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v Set.univ›
  By dim_eq_length, dim V = n
    := dim_eq_length ‹IsBasis v Set.univ›
  Then ∃ v : Fin (dim V) → V, v is a basis of V
    := by rw [this]; exact ⟨v, ‹IsBasis v Set.univ›⟩

Theorem 3.70 isomorphic_iff (dimension shows whether vector spaces are isomorphic)
  Let V be a vector space over F
  Let W be a vector space over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Then Isomorphic (V := V) (W := W) ↔ dim V = dim W
Proof
  First suppose Isomorphic (V := V) (W := W)
    Choose T ∈ LinearMap V W such that T is an isomorphism
      := this
    By invertible_dimension, dim V = dim W, as desired
      := (invertible_dimension ‹IsFiniteDimensional V› ‹Isomorphism T›).2
  Conversely, suppose dim V = dim W
    Choose v ∈ Fin (dim V) → V such that v is a basis of V
        using basis_of_dimension
      := basis_of_dimension ‹IsFiniteDimensional V›
    Choose w ∈ Fin (dim V) → W such that w is a basis of W
        using basis_of_dimension
      := by
        rw [‹dim V = dim W›]
        exact basis_of_dimension ‹IsFiniteDimensional W›
    By 3.4, ∃! T : LinearMap V W, ∀ j, T (v j) = w j
      := linear_map_lemma (w := w) ‹IsBasis v Set.univ›
    Choose T ∈ LinearMap V W such that ∀ j, T (v j) = w j
      := Arta.Almanac.Logic.unique_exists this
    We claim that (∀ a : Fin (dim V) → F, T (∑ j, a j • v j) = ∑ j, a j • w j)
      Let a ∈ Fin (dim V) → F
      We claim that (∀ j, a j • T (v j) = a j • w j)
        Let j ∈ Fin (dim V)
        Then a j • T (v j) = a j • w j
          := by rw [‹∀ j, T (v j) = w j› j]
      By linear_map_combination and sum_equal, T (∑ j, a j • v j) = ∑ j, a j • w j
        := by rw [linear_map_combination T v a, sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
    We claim that (T is surjective)
      Let y ∈ W
      By 2.28, ∃! a : Fin (dim V) → F, y = ∑ j, a j • w j
        := (isBasis_iff_unique w).mp ‹IsBasis w Set.univ› y
      Choose a ∈ Fin (dim V) → F such that y = ∑ j, a j • w j
        := Arta.Almanac.Logic.unique_exists this
      We have T (∑ j, a j • v j) = ∑ j, a j • w j
        := ‹∀ a : Fin (dim V) → F, T (∑ j, a j • v j) = ∑ j, a j • w j› a
      Take ∑ j, a j • v j
      Then T (∑ j, a j • v j) = y, as desired
        := by rw [this, ‹y = ∑ j, a j • w j›]
    We claim that (T is injective)
      Let x, y ∈ V
      Suppose T x = T y
      By 2.28, ∃! a : Fin (dim V) → F, x = ∑ j, a j • v j
        := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› x
      Choose a ∈ Fin (dim V) → F such that x = ∑ j, a j • v j
        := Arta.Almanac.Logic.unique_exists this
      By 2.28, ∃! b : Fin (dim V) → F, y = ∑ j, b j • v j
        := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› y
      Choose b ∈ Fin (dim V) → F such that y = ∑ j, b j • v j
        := Arta.Almanac.Logic.unique_exists this
      We have T x = ∑ j, a j • w j
        := by rw [‹x = ∑ j, a j • v j›,
          ‹∀ a : Fin (dim V) → F, T (∑ j, a j • v j) = ∑ j, a j • w j› a]
      We have T x = ∑ j, b j • w j
        := by rw [‹T x = T y›, ‹y = ∑ j, b j • v j›,
          ‹∀ a : Fin (dim V) → F, T (∑ j, a j • v j) = ∑ j, a j • w j› b]
      By 2.28, ∃! c : Fin (dim V) → F, T x = ∑ j, c j • w j
        := (isBasis_iff_unique w).mp ‹IsBasis w Set.univ› (T x)
      Hence a = b using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal this ‹T x = ∑ j, a j • w j› ‹T x = ∑ j, b j • w j›
      Then x = y
        := by rw [‹x = ∑ j, a j • v j›, this, ← ‹y = ∑ j, b j • v j›]
    Take T
    By 3.63, T is an isomorphism, as desired
      := (invertible_iff T).mpr ⟨this, ‹Function.Surjective (fun v ↦ T v)›⟩

Definition matrix_map (3.71 the map taking each linear map to its matrix)
  Let V be a vector space over F
  Let W be a vector space over F
  Let m, n ∈ ℕ and v : Fin n → V and w : Fin m → W
  Define matrix_map v w to be the unique R ∈
    LinearMap (F := F) (LinearMap (F := F) V W) (Fin m → Fin n → F) such that
      ∀ T : LinearMap (F := F) V W, R T = matrixOf T v w
Proof of existence and uniqueness
  We claim that (∀ S T : LinearMap V W, matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w)
    Let S, T ∈ LinearMap V W
    We consider the cases (v is a basis of V) ∧ (w is a basis of W)
        and ¬ ((v is a basis of V) ∧ (w is a basis of W))
    Case (v is a basis of V) ∧ (w is a basis of W)
      By 3.35, matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w
        := matrixOf_add S T this.1 this.2
    Case ¬ ((v is a basis of V) ∧ (w is a basis of W))
      By 3.31, matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w
        := by rw [(matrixOf_spec (S + T) v w).2 this, (matrixOf_spec S v w).2 this,
          (matrixOf_spec T v w).2 this]; exact
          (VectorSpace.additive_identity (F := F) (V := Fin m → Fin n → F) 0).symm
  We claim that (∀ a : F, ∀ T : LinearMap V W, matrixOf (a • T) v w = a • matrixOf T v w)
    Let a ∈ F
    Let T ∈ LinearMap V W
    We consider the cases (v is a basis of V) ∧ (w is a basis of W)
        and ¬ ((v is a basis of V) ∧ (w is a basis of W))
    Case (v is a basis of V) ∧ (w is a basis of W)
      By 3.38, matrixOf (a • T) v w = a • matrixOf T v w
        := matrixOf_smul a T this.1 this.2
    Case ¬ ((v is a basis of V) ∧ (w is a basis of W))
      By 3.31, matrixOf (a • T) v w = a • matrixOf T v w
        := by rw [(matrixOf_spec (a • T) v w).2 this, (matrixOf_spec T v w).2 this, smul_zero]
  Choose R ∈ LinearMap (LinearMap V W) (Fin m → Fin n → F) such that
      ∀ T : LinearMap V W, R T = matrixOf T v w
    := ⟨⟨fun T ↦ matrixOf T v w,
      ‹∀ S T : LinearMap (F := F) V W, matrixOf (S + T) v w = matrixOf S v w + matrixOf T v w›,
      this⟩, fun _ ↦ rfl⟩
  Take R
  Then ∀ T : LinearMap V W, R T = matrixOf T v w, as desired
    := ‹∀ T : LinearMap (F := F) V W, R T = matrixOf T v w›
  Let Q ∈ LinearMap (LinearMap V W) (Fin m → Fin n → F)
    Suppose ∀ T : LinearMap V W, Q T = matrixOf T v w
    We claim that (∀ T : LinearMap V W, Q T = R T)
      Let T ∈ LinearMap V W
      Then Q T = R T
        := by rw [‹∀ T : LinearMap (F := F) V W, Q T = matrixOf T v w› T,
          ‹∀ T : LinearMap (F := F) V W, R T = matrixOf T v w› T]
    By linear_map_ext, Q = R, as desired
      := linear_map_ext this

Theorem 3.71 matrix_isomorphism (ℒ(V, W) and 𝐅ᵐ˒ⁿ are isomorphic)
  Let V be a vector space over F
  Let W be a vector space over F
  Let m, n ∈ ℕ and v : Fin n → V and w : Fin m → W
  Suppose v is a basis of V and w is a basis of W
  Then (matrix_map v w) is an isomorphism
Proof
  We claim that ((matrix_map v w) is injective)
    Let S, T ∈ LinearMap V W
    Suppose matrix_map v w S = matrix_map v w T
    We have matrixOf S v w = matrixOf T v w using matrix_map
      := by rw [matrix_map_spec, matrix_map_spec] at this; exact this
    We claim that (∀ k, S (v k) = T (v k))
      Let k ∈ Fin n
      By matrixOf_equation, S (v k) = T (v k)
        := by rw [matrixOf_equation S ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k,
          ‹matrixOf S v w = matrixOf T v w›,
          ← matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k]
    Define images = fun k ↦ T (v k)
    By 3.4, ∃! R : LinearMap V W, ∀ k, R (v k) = images k
      := linear_map_lemma (w := images) ‹IsBasis v Set.univ›
    Hence S = T using Arta.Almanac.Logic.unique_equal
      := Arta.Almanac.Logic.unique_equal this ‹∀ k, S (v k) = T (v k)› (fun _ ↦ rfl)
  We claim that ((matrix_map v w) is surjective)
    Let A ∈ Fin m → Fin n → F
    Define images = fun k ↦ ∑ j, A j k • w j
    By 3.4, ∃! T : LinearMap V W, ∀ k, T (v k) = images k
      := linear_map_lemma (w := images) ‹IsBasis v Set.univ›
    Choose T ∈ LinearMap V W such that ∀ k, T (v k) = ∑ j, A j k • w j
      := Arta.Almanac.Logic.unique_exists this
    By matrixOf_characterization, A = matrixOf T v w
      := matrixOf_characterization ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› ‹∀ k, T (v k) = ∑ j, A j k • w j›
    Take T
    Then matrix_map v w T = A, as desired
      := by rw [matrix_map_spec v w T]; exact this.symm
  By 3.63, (matrix_map v w) is an isomorphism, as desired
    := (invertible_iff (matrix_map v w)).mpr
      ⟨‹Function.Injective (fun T ↦ matrix_map v w T)›, this⟩

Theorem zero_space_dimension
  Let V be a vector space over F
  Suppose ∀ x : V, x = 0
  Then V is finite-dimensional ∧ dim V = 0
Proof
  Define e = fun i : Fin 0 ↦ (Fin.elim0 i : V)
  We claim that (e is linearly independent)
    Let a ∈ Fin 0 → F
    Suppose (∑ j, a j • e j) = 0
    Let j ∈ Fin 0
    Then a j = 0
      := Fin.elim0 j
  We claim that (∀ x : V, x ∈ span e)
    Let x ∈ V
    Take fun _ ↦ 0
    Then x = ∑ j, 0 • e j, as desired using sum_fin_zero
      := by rw [sum_fin_zero]; exact ‹∀ x : V, x = 0› x
  We have e spans V using Arta.Almanac.Sets.eq_univ_of_forall
    := Arta.Almanac.Sets.eq_univ_of_forall this
  We have e is a basis of V
    := ⟨‹LinIndep e›, this⟩
  Then V is finite-dimensional ∧ dim V = 0 using dim_eq_length
    := ⟨⟨0, e, this.2⟩, dim_eq_length this⟩

Theorem matrix_dimension
  Let m, n ∈ ℕ
  Then (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional ∧
    dim (Set.univ : Set (Fin m → Fin n → F)) = m ⋅ n
Proof
  We consider the cases m = 0 ∨ n = 0 and ¬ (m = 0 ∨ n = 0)
  Case m = 0 ∨ n = 0
    We claim that (∀ A : Fin m → Fin n → F, A = 0)
      Let A ∈ Fin m → Fin n → F
      We claim that (∀ j k, A j k = 0)
        Let j ∈ Fin m
        Let k ∈ Fin n
        We have j.val < m ∧ k.val < n
          := ⟨j.isLt, k.isLt⟩
        Then A j k = 0
          := by omega
      Then A = 0
        := Arta.Almanac.Functions.equal_two_variables this
    By zero_space_dimension, (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional ∧
        dim (Set.univ : Set (Fin m → Fin n → F)) = 0
      := zero_space_dimension this
    We have m ⋅ n = 0
      := Nat.mul_eq_zero.mpr ‹m = 0 ∨ n = 0›
    Then (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional ∧
        dim (Set.univ : Set (Fin m → Fin n → F)) = m ⋅ n
      := by rw [this]; exact ‹IsFiniteDimensional (Set.univ : Set (Fin m → Fin n → F)) ∧
        dim (Set.univ : Set (Fin m → Fin n → F)) = 0›
  Case ¬ (m = 0 ∨ n = 0)
    By 3.40, (Set.univ : Set (Fin m → Fin n → F)) is finite-dimensional ∧
        dim (Set.univ : Set (Fin m → Fin n → F)) = m ⋅ n
      := (dim_matrix (by omega) (by omega)).2

Theorem 3.72 dim_linear_maps (dim ℒ(V, W) = (dim V)(dim W))
  Let V be a vector space over F
  Let W be a vector space over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Then (Set.univ : Set (LinearMap (F := F) V W)) is finite-dimensional ∧
    dim (Set.univ : Set (LinearMap (F := F) V W)) =
      dim V ⋅ dim W
Proof
  Choose v ∈ Fin (dim V) → V such that v is a basis of V
      using basis_of_dimension
    := basis_of_dimension ‹IsFiniteDimensional V›
  Choose w ∈ Fin (dim W) → W such that w is a basis of W
      using basis_of_dimension
    := basis_of_dimension ‹IsFiniteDimensional W›
  By 3.71, (matrix_map v w) is invertible
    := matrix_isomorphism ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›
  By 3.61, (inverse (matrix_map v w)) is an inverse of (matrix_map v w)
    := (inverse_spec (matrix_map v w)).1 this
  We have (inverse (matrix_map v w)) is invertible
    := ⟨matrix_map v w, this.2, this.1⟩
  By matrix_dimension, (Set.univ : Set (Fin (dim W) →
      Fin (dim V) → F)) is finite-dimensional
    := (matrix_dimension _ _).1
  By invertible_dimension, (Set.univ : Set (LinearMap V W)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin (dim W) →
        Fin (dim V) → F)) = dim (Set.univ : Set (LinearMap V W))
    := invertible_dimension this ‹IsInvertible (inverse (matrix_map v w))›
  We have (Set.univ : Set (LinearMap V W)) is finite-dimensional
    := this.1
  We have dim (Set.univ : Set (LinearMap V W)) =
      dim V ⋅ dim W
    := by rw [← ‹IsFiniteDimensional (Set.univ : Set (LinearMap (F := F) V W)) ∧
      dim (Set.univ : Set (Fin (dim W) →
        Fin (dim V) → F)) = dim (Set.univ : Set (LinearMap (F := F) V W))›.2,
      (matrix_dimension (F := F) _ _).2]; exact Nat.mul_comm _ _
  Then (Set.univ : Set (LinearMap V W)) is finite-dimensional ∧
      dim (Set.univ : Set (LinearMap V W)) =
        dim V ⋅ dim W, as desired
    := ⟨‹IsFiniteDimensional (Set.univ : Set (LinearMap (F := F) V W))›, this⟩

Definition 3.73 vectorMatrix (matrix of a vector)
  Let V be a vector space over F
  Let n ∈ ℕ and x ∈ V and v : Fin n → V
  Define vectorMatrix x v to be the unique b ∈ (Fin n → F) such that
    ((v is a basis of V) → x = ∑ k, b k • v k) ∧
    (¬ (v is a basis of V) → b = 0)
Proof of existence and uniqueness
  We consider the cases v is a basis of V and ¬ (v is a basis of V)
  Case v is a basis of V
    We have ∃! b : Fin n → F, x = ∑ k, b k • v k using 2.28
      := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› x
    Choose b ∈ Fin n → F such that x = ∑ k, b k • v k
      := Arta.Almanac.Logic.unique_exists this
    We claim that (¬ (v is a basis of V) → b = 0)
      Suppose ¬ (v is a basis of V)
      Then b = 0
        := (this ‹IsBasis v Set.univ›).elim
    Take b
    Then ((v is a basis of V) → x = ∑ k, b k • v k) ∧
        (¬ (v is a basis of V) → b = 0), as desired
      := ⟨fun _ ↦ ‹x = ∑ k, b k • v k›, this⟩
    Let c ∈ Fin n → F
      Suppose ((v is a basis of V) → x = ∑ k, c k • v k) ∧
        (¬ (v is a basis of V) → c = 0)
      We have x = ∑ k, c k • v k
        := this.1 ‹IsBasis v Set.univ›
      Hence c = b, as desired using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal ‹∃! b : Fin n → F, x = ∑ k, b k • v k›
          this ‹x = ∑ k, b k • v k›
  Case ¬ (v is a basis of V)
    We claim that ((v is a basis of V) → x = ∑ k, (0 : Fin n → F) k • v k)
      Suppose v is a basis of V
      Then x = ∑ k, (0 : Fin n → F) k • v k
        := (‹¬ IsBasis v Set.univ› this).elim
    Take 0
    Then ((v is a basis of V) → x = ∑ k, (0 : Fin n → F) k • v k) ∧
        (¬ (v is a basis of V) → (0 : Fin n → F) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let c ∈ Fin n → F
      Suppose ((v is a basis of V) → x = ∑ k, c k • v k) ∧
        (¬ (v is a basis of V) → c = 0)
      Then c = 0, as desired
        := this.2 ‹¬ IsBasis v Set.univ›

Theorem vectorMatrix_equation
  Let V be a vector space over F
  Let n ∈ ℕ and x ∈ V and v : Fin n → V
  Suppose v is a basis of V
  Then x = ∑ k, vectorMatrix x v k • v k
Proof
  By 3.73, x = ∑ k, vectorMatrix x v k • v k
    := (vectorMatrix_spec x v).1 ‹IsBasis v Set.univ›

Theorem vectorMatrix_characterization
  Let V be a vector space over F
  Let n ∈ ℕ and x ∈ V and v : Fin n → V and b : Fin n → F
  Suppose v is a basis of V
  Suppose x = ∑ k, b k • v k
  Then b = vectorMatrix x v
Proof
  We have x = ∑ k, vectorMatrix x v k • v k using vectorMatrix_equation
    := vectorMatrix_equation (x := x) ‹IsBasis v Set.univ›
  By 2.28, ∃! c : Fin n → F, x = ∑ k, c k • v k
    := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› x
  Hence b = vectorMatrix x v using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this ‹x = ∑ k, b k • v k›
      ‹x = ∑ k, vectorMatrix x v k • v k›

Theorem 3.75 col_matrixOf (column k of ℳ(T) equals ℳ(Tvₖ))
  Let V be a vector space over F
  Let W be a vector space over F
  Let m, n ∈ ℕ
  Let T be a linear map from V to W
  Let v : Fin n → V and w : Fin m → W
  Suppose v is a basis of V and w is a basis of W
  Let k ∈ Fin n
  Then col (matrixOf T v w) k = vectorMatrix (T (v k)) w
Proof
  We have T (v k) = ∑ j, matrixOf T v w j k • w j using matrixOf_equation
    := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k
  By vectorMatrix_characterization, col (matrixOf T v w) k = vectorMatrix (T (v k)) w
    := vectorMatrix_characterization (x := T (v k)) (v := w) ‹IsBasis w Set.univ› this

Theorem 3.76 matrixOf_mulVec (linear maps act like matrix multiplication)
  Let V be a vector space over F
  Let W be a vector space over F
  Let m, n ∈ ℕ
  Let T be a linear map from V to W
  Let x ∈ V
  Let v : Fin n → V and w : Fin m → W
  Suppose v is a basis of V and w is a basis of W
  Then vectorMatrix (T x) w =
    matrix_vec (matrixOf T v w) (vectorMatrix x v)
Proof
  We have x = ∑ k, vectorMatrix x v k • v k using vectorMatrix_equation
    := vectorMatrix_equation (x := x) (v := v) ‹IsBasis v Set.univ›
  Hence T x = ∑ k, vectorMatrix x v k • T (v k) using linear_map_combination
    := by rw [← linear_map_combination T v (vectorMatrix x v), ← this]
  We claim that (∀ k, vectorMatrix x v k • T (v k) =
      vectorMatrix x v k • ∑ j, matrixOf T v w j k • w j)
    Let k ∈ Fin n
    By matrixOf_equation, vectorMatrix x v k • T (v k) =
        vectorMatrix x v k • ∑ j, matrixOf T v w j k • w j
      := by rw [matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k]
  We have T x = ∑ k, vectorMatrix x v k • ∑ j, matrixOf T v w j k • w j using sum_equal
    := by rw [‹T x = ∑ k, vectorMatrix x v k • T (v k)›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
  Hence T x = ∑ j, matrix_vec (matrixOf T v w) (vectorMatrix x v) j • w j
      using combination_of_combinations
    := by rw [this]; exact combination_of_combinations w (matrixOf T v w) (vectorMatrix x v)
  By vectorMatrix_characterization, vectorMatrix (T x) w =
      matrix_vec (matrixOf T v w) (vectorMatrix x v), as desired
    := (vectorMatrix_characterization (x := T x) (v := w) ‹IsBasis w Set.univ› this).symm

Theorem basis_image_injective
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  Let U ⊆ V and n ∈ ℕ and b : Fin n → V
  Suppose b is a basis of U
  Suppose (T : V → W) is injective
  Then (fun k ↦ T (b k)) is a basis of {y : W | ∃ x ∈ U, y = T x}
Proof
  Define c = fun k ↦ T (b k)
  We claim that (c is linearly independent)
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • T (b k)) = 0
    We have T (∑ k, a k • b k) = 0 using linear_map_combination
      := by rw [linear_map_combination T b a]; exact this
    Hence T (∑ k, a k • b k) = T 0 using 3.10
      := by rw [linear_map_zero T]; exact this
    Hence (∑ k, a k • b k) = 0
      := ‹Function.Injective (fun x ↦ T x)› this
    Hence ∀ k, a k = 0
      := ‹IsBasis b U›.1 a this
  We claim that (span c = {y : W | ∃ x ∈ U, y = T x})
    It suffices to show that ∀ z : W,
        (z ∈ span c) = (z ∈ {y : W | ∃ x ∈ U, y = T x})
      := Arta.Almanac.Sets.equal_of_membership_eq
    Let y ∈ W
    It suffices to show that y ∈ span c ↔ y ∈ {y : W | ∃ x ∈ U, y = T x}
      := propext
    First suppose y ∈ span c
      Choose a ∈ Fin n → F such that y = ∑ k, a k • T (b k)
        := ‹y ∈ span c›
      We have (∑ k, a k • b k) ∈ span b
        := ⟨a, rfl⟩
      Hence (∑ k, a k • b k) ∈ U
        := by rw [← ‹IsBasis b U›.2]; exact this
      We have y = T (∑ k, a k • b k) using linear_map_combination
        := by rw [linear_map_combination T b a]; exact ‹y = ∑ k, a k • T (b k)›
      Take ∑ k, a k • b k
      Then (∑ k, a k • b k) ∈ U ∧ y = T (∑ k, a k • b k), as desired
        := ⟨‹(∑ k, a k • b k) ∈ U›, this⟩
    Conversely, suppose y ∈ {y : W | ∃ x ∈ U, y = T x}
      Choose x ∈ V such that x ∈ U ∧ y = T x
        := ‹y ∈ {y : W | ∃ x ∈ U, y = T x}›
      We have x ∈ span b
        := by rw [‹IsBasis b U›.2]; exact ‹x ∈ U ∧ y = T x›.1
      Choose a ∈ Fin n → F such that x = ∑ k, a k • b k
        := ‹x ∈ span b›
      We have y = ∑ k, a k • T (b k) using linear_map_combination
        := by rw [‹x ∈ U ∧ y = T x›.2, ‹x = ∑ k, a k • b k›, linear_map_combination T b a]
      Then y ∈ span c, as desired
        := ⟨a, this⟩
  Then c is a basis of {y : W | ∃ x ∈ U, y = T x}
    := ⟨‹LinIndep c›, this⟩

Theorem dimension_image_injective
  Let V be a vector space over F
  Let W be a vector space over F
  Let T be a linear map from V to W
  Let U ⊆ V
  Suppose U is finite-dimensional
  Suppose (T : V → W) is injective
  Then dim U = dim {y : W | ∃ x ∈ U, y = T x}
Proof
  Choose n ∈ ℕ such that ∃ b : Fin n → V, b is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose b ∈ Fin n → V such that b is a basis of U
    := ‹∃ b : Fin n → V, IsBasis b U›
  We have (fun k ↦ T (b k)) is a basis of {y : W | ∃ x ∈ U, y = T x} using basis_image_injective
    := basis_image_injective (T := T) ‹IsBasis b U› ‹Function.Injective (fun x ↦ T x)›
  We have dim {y : W | ∃ x ∈ U, y = T x} = n using dim_eq_length
    := dim_eq_length this
  Hence dim U = dim {y : W | ∃ x ∈ U, y = T x} using dim_eq_length
    := by rw [dim_eq_length ‹IsBasis b U›, this]

Theorem 3.78 dim_range_eq_colRank (dimension of range T equals column rank of ℳ(T))
  Let V be a vector space over F
  Let W be a vector space over F
  Suppose V is finite-dimensional and W is finite-dimensional
  Let m, n ∈ ℕ
  Let T be a linear map from V to W
  Let v : Fin n → V and w : Fin m → W
  Suppose v is a basis of V and w is a basis of W
  Then dim (range T) = colRank (matrixOf T v w)
Proof
  Define e = fun j : Fin m ↦ fun i : Fin m ↦ if i = j then (1 : F) else 0
  Define reconstruct = fun a : Fin m → F ↦ ∑ j, a j • w j
  Define t = fun k ↦ T (v k)
  By 3.4, ∃! C : LinearMap W (Fin m → F), ∀ j, C (w j) = e j
    := linear_map_lemma (v := w) (w := e) ‹IsBasis w Set.univ›
  Choose C ∈ LinearMap W (Fin m → F) such that ∀ j, C (w j) = e j
    := Arta.Almanac.Logic.unique_exists this
  We claim that (∀ x : W, C x = vectorMatrix x w)
    Let x ∈ W
    We have x = ∑ j, vectorMatrix x w j • w j using vectorMatrix_equation
      := vectorMatrix_equation (x := x) (v := w) ‹IsBasis w Set.univ›
    Hence C x = ∑ j, vectorMatrix x w j • C (w j) using linear_map_combination
      := by rw [congrArg C this]; exact linear_map_combination C w (vectorMatrix x w)
    We claim that (∀ j, vectorMatrix x w j • C (w j) = vectorMatrix x w j • e j)
      Let j ∈ Fin m
      Then vectorMatrix x w j • C (w j) = vectorMatrix x w j • e j
        := by rw [‹∀ j, C (w j) = e j› j]
    We have C x = ∑ j, vectorMatrix x w j • e j using sum_equal
      := by rw [‹C x = ∑ j, vectorMatrix x w j • C (w j)›,
        sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
    Hence C x = vectorMatrix x w using coordinate_sum
      := by rw [this]; exact coordinate_sum (vectorMatrix x w)
  We claim that (C is injective)
    Let x, y ∈ W
    Suppose C x = C y
    We have vectorMatrix x w = vectorMatrix y w
      := by rw [← ‹∀ x : W, C x = vectorMatrix x w› x,
        ← ‹∀ x : W, C x = vectorMatrix x w› y]; exact this
    We have (∑ j, vectorMatrix x w j • w j) = ∑ j, vectorMatrix y w j • w j
      := congrArg reconstruct this
    Hence x = y using vectorMatrix_equation
      := by rw [vectorMatrix_equation (x := x) (v := w) ‹IsBasis w Set.univ›, this]; exact
        (vectorMatrix_equation (x := y) (v := w) ‹IsBasis w Set.univ›).symm
  We claim that (C is surjective)
    Let a ∈ Fin m → F
    We claim that (∀ j, a j • C (w j) = a j • e j)
      Let j ∈ Fin m
      Then a j • C (w j) = a j • e j
        := by rw [‹∀ j, C (w j) = e j› j]
    We have (∑ j, a j • C (w j)) = ∑ j, a j • e j using sum_equal
      := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We have C (∑ j, a j • w j) = ∑ j, a j • C (w j) using linear_map_combination
      := linear_map_combination C w a
    Hence C (∑ j, a j • w j) = ∑ j, a j • e j
      := by rw [this, ‹(∑ j, a j • C (w j)) = ∑ j, a j • e j›]
    Hence C (∑ j, a j • w j) = a using coordinate_sum
      := by rw [this]; exact coordinate_sum a
    Take ∑ j, a j • w j
    Then C (∑ j, a j • w j) = a
      := this
  We have C is an isomorphism using 3.63
    := (invertible_iff C).mpr ⟨‹Function.Injective (fun x ↦ C x)›, this⟩
  We claim that ({y : Fin m → F | ∃ x ∈ range T, y = C x} = span (col (matrixOf T v w)))
    It suffices to show that ∀ z : Fin m → F,
        (z ∈ {y : Fin m → F | ∃ x ∈ range T, y = C x}) = (z ∈ span (col (matrixOf T v w)))
      := Arta.Almanac.Sets.equal_of_membership_eq
    Let y ∈ Fin m → F
    It suffices to show that
        y ∈ {y : Fin m → F | ∃ x ∈ range T, y = C x} ↔ y ∈ span (col (matrixOf T v w))
      := propext
    First suppose y ∈ {y : Fin m → F | ∃ x ∈ range T, y = C x}
      Choose x ∈ W such that x ∈ range T ∧ y = C x
        := ‹y ∈ {y : Fin m → F | ∃ x ∈ range T, y = C x}›
      Choose z ∈ V such that T z = x
        := ‹x ∈ range T ∧ y = C x›.1
      We have y = vectorMatrix (T z) w
        := by rw [‹x ∈ range T ∧ y = C x›.2, ← ‹T z = x›, ‹∀ x : W, C x = vectorMatrix x w› (T z)]
      Hence y = matrix_vec (matrixOf T v w) (vectorMatrix z v) using 3.76
        := by rw [this]; exact matrixOf_mulVec (T := T) (x := z) ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›
      Hence y = ∑ k, vectorMatrix z v k • col (matrixOf T v w) k using 3.50
        := by rw [this]; exact mulVec_eq_sum_col (matrixOf T v w) (vectorMatrix z v)
      Then y ∈ span (col (matrixOf T v w)), as desired
        := ⟨vectorMatrix z v, this⟩
    Conversely, suppose y ∈ span (col (matrixOf T v w))
      Choose a ∈ Fin n → F such that y = ∑ k, a k • col (matrixOf T v w) k
        := ‹y ∈ span (col (matrixOf T v w))›
      We claim that (∀ k, C (T (v k)) = col (matrixOf T v w) k)
        Let k ∈ Fin n
        By 3.75, C (T (v k)) = col (matrixOf T v w) k
          := by rw [‹∀ x : W, C x = vectorMatrix x w› (T (v k)),
            col_matrixOf (T := T) (k := k) ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›]
      We claim that (∀ k, a k • C (T (v k)) = a k • col (matrixOf T v w) k)
        Let k ∈ Fin n
        Then a k • C (T (v k)) = a k • col (matrixOf T v w) k
          := by rw [‹∀ k, C (T (v k)) = col (matrixOf T v w) k› k]
      We have (∑ k, a k • C (T (v k))) = ∑ k, a k • col (matrixOf T v w) k using sum_equal
        := sum_equal (S := Finset.univ) (fun k _ ↦ this k)
      We have C (∑ k, a k • t k) = ∑ k, a k • C (T (v k)) using linear_map_combination
        := linear_map_combination C t a
      Hence C (∑ k, a k • t k) = ∑ k, a k • col (matrixOf T v w) k
        := by rw [this, ‹(∑ k, a k • C (T (v k))) = ∑ k, a k • col (matrixOf T v w) k›]
      We have C (T (∑ k, a k • v k)) = ∑ k, a k • col (matrixOf T v w) k
          using linear_map_combination
        := by rw [linear_map_combination T v a]; exact this
      We have y = C (T (∑ k, a k • v k))
        := by rw [this]; exact ‹y = ∑ k, a k • col (matrixOf T v w) k›
      We claim that (T (∑ k, a k • v k) ∈ range T)
        Take ∑ k, a k • v k
        Then T (∑ k, a k • v k) = T (∑ k, a k • v k)
          := rfl
      Take T (∑ k, a k • v k)
      Then T (∑ k, a k • v k) ∈ range T ∧ y = C (T (∑ k, a k • v k)), as desired
        := ⟨this, ‹y = C (T (∑ k, a k • v k))›⟩
  By 3.63, C is injective
    := ((invertible_iff C).mp ‹Isomorphism C›).1
  We have (range T) is a subspace of W using 3.18
    := range_subspace T
  We have (range T) is finite-dimensional using 2.25
    := subspace_finite_dimensional ‹IsFiniteDimensional W› this
  We have dim (range T) = dim {y : Fin m → F | ∃ x ∈ range T, y = C x}
      using dimension_image_injective
    := dimension_image_injective (T := C) this ‹Function.Injective (fun x ↦ C x)›
  Hence dim (range T) = colRank (matrixOf T v w), as desired
    := by rw [this]; exact
      congrArg dim ‹{y : Fin m → F | ∃ x ∈ range T, y = C x} = span (col (matrixOf T v w))›

Definition 3.79 identity_matrix (identity matrix)
  Let n ∈ ℕ
  Define identity_matrix n = fun j k : Fin n ↦ if j = k then (1 : F) else 0

Theorem matrixOf_identity
  Let V be a vector space over F
  Let n ∈ ℕ and v : Fin n → V
  Suppose v is a basis of V
  Then matrixOf (I (V := V)) v v = identity_matrix n
Proof
  We claim that (∀ k, I (v k) = ∑ j, identity_matrix n j k • v j)
    Let k ∈ Fin n
    Then I (v k) = ∑ j, identity_matrix n j k • v j using combination_coordinate
      := by rw [map_id_spec (v k)]; exact (combination_coordinate v k).symm
  By matrixOf_characterization, matrixOf I v v = identity_matrix n
    := (matrixOf_characterization (T := I (V := V))
      ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› this).symm

Theorem matrix_product_identity
  Let n ∈ ℕ and A : Fin n → Fin n → F
  Then matrix_product A (identity_matrix n) = A ∧ matrix_product (identity_matrix n) A = A
Proof
  We claim that (∀ j k : Fin n, matrix_product A (identity_matrix n) j k = A j k)
    Let j, k ∈ Fin n
    We claim that (∀ r, A j r ⋅ identity_matrix n r k = (if r = k then 1 else 0) • A j r)
      Let r ∈ Fin n
      Then A j r ⋅ identity_matrix n r k = (if r = k then 1 else 0) • A j r
        := ScalarField.multiplicative_commutativity (A j r) (identity_matrix n r k)
    We have matrix_product A (identity_matrix n) j k = ∑ r, (if r = k then 1 else 0) • A j r
        using sum_equal
      := sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    Then matrix_product A (identity_matrix n) j k = A j k using combination_coordinate
      := by rw [this]; exact combination_coordinate (A j) k
  We have matrix_product A (identity_matrix n) = A using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this
  We claim that (∀ j k : Fin n, matrix_product (identity_matrix n) A j k = A j k)
    Let j, k ∈ Fin n
    We claim that (∀ r, identity_matrix n j r ⋅ A r k = A r k ⋅ identity_matrix n j r)
      Let r ∈ Fin n
      Then identity_matrix n j r ⋅ A r k = A r k ⋅ identity_matrix n j r
        := ScalarField.multiplicative_commutativity (identity_matrix n j r) (A r k)
    We have matrix_product (identity_matrix n) A j k = ∑ r, A r k ⋅ identity_matrix n j r using sum_equal
      := sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    Then matrix_product (identity_matrix n) A j k = A j k using sum_coordinate_entry
      := by rw [this]; exact sum_coordinate_entry (fun r ↦ A r k) j
  We have matrix_product (identity_matrix n) A = A using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this
  Then matrix_product A (identity_matrix n) = A ∧ matrix_product (identity_matrix n) A = A
    := ⟨‹matrix_product A (identity_matrix n) = A›, this⟩

Theorem matrix_product_associativity
  Let m, n, p, q ∈ ℕ
  Let A : Fin m → Fin n → F and B : Fin n → Fin p → F and C : Fin p → Fin q → F
  Then matrix_product (matrix_product A B) C = matrix_product A (matrix_product B C)
Proof
  We claim that (∀ j : Fin m, ∀ k : Fin q,
      matrix_product (matrix_product A B) C j k = matrix_product A (matrix_product B C) j k)
    Let j ∈ Fin m
    Let k ∈ Fin q
    We claim that (∀ r, matrix_product A B j r ⋅ C r k = C r k • ∑ s, B s r • A j s)
      Let r ∈ Fin p
      We claim that (∀ s, A j s ⋅ B s r = B s r • A j s)
        Let s ∈ Fin n
        Then A j s ⋅ B s r = B s r • A j s
          := ScalarField.multiplicative_commutativity (A j s) (B s r)
      We have matrix_product A B j r = ∑ s, B s r • A j s using sum_equal
        := sum_equal (S := Finset.univ) (fun s _ ↦ this s)
      Hence matrix_product A B j r ⋅ C r k = C r k • ∑ s, B s r • A j s
        := by rw [this]; exact ScalarField.multiplicative_commutativity _ _
    We have matrix_product (matrix_product A B) C j k = ∑ r, C r k • ∑ s, B s r • A j s
        using sum_equal
      := sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    Hence matrix_product (matrix_product A B) C j k = ∑ s, (∑ r, B s r ⋅ C r k) • A j s
        using combination_of_combinations
      := by rw [this]; exact combination_of_combinations (W := F) (A j) B (fun r ↦ C r k)
    We claim that (∀ s, (∑ r, B s r ⋅ C r k) • A j s = A j s ⋅ matrix_product B C s k)
      Let s ∈ Fin n
      Then (∑ r, B s r ⋅ C r k) • A j s = A j s ⋅ matrix_product B C s k
        := ScalarField.multiplicative_commutativity (matrix_product B C s k) (A j s)
    Then matrix_product (matrix_product A B) C j k = matrix_product A (matrix_product B C) j k
        using sum_equal
      := by rw [‹matrix_product (matrix_product A B) C j k = ∑ s, (∑ r, B s r ⋅ C r k) • A j s›]; exact
        sum_equal (S := Finset.univ) (fun s _ ↦ this s)
  Then matrix_product (matrix_product A B) C = matrix_product A (matrix_product B C)
      using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this

Definition 3.80 IsInvertibleMatrix (invertible matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F
  A is an invertible matrix iff
    ∃ B : Fin n → Fin n → F,
      matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n

Theorem matrix_inverse_pair_unique
  Let n ∈ ℕ and A, B, C : Fin n → Fin n → F
  Suppose matrix_product B A = identity_matrix n
  Suppose matrix_product A C = identity_matrix n
  Then B = C
Proof
  We have B = matrix_product B (identity_matrix n) using matrix_product_identity
    := (matrix_product_identity B).1.symm
  Hence B = matrix_product B (matrix_product A C)
    := by rw [‹matrix_product A C = identity_matrix n›]; exact this
  Hence B = matrix_product (matrix_product B A) C using matrix_product_associativity
    := by rw [matrix_product_associativity B A C]; exact this
  Hence B = matrix_product (identity_matrix n) C
    := by rw [← ‹matrix_product B A = identity_matrix n›]; exact this
  Hence B = C using matrix_product_identity
    := by rw [this]; exact (matrix_product_identity C).2

Definition 3.80(b) matrixInverse (inverse of a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F
  Define matrixInverse A to be the unique B ∈ (Fin n → Fin n → F) such that
    ((A is an invertible matrix) →
      matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n) ∧
    (¬ (A is an invertible matrix) → B = 0)
Proof of existence and uniqueness
  We consider the cases A is an invertible matrix and ¬ (A is an invertible matrix)
  Case A is an invertible matrix
    Choose B ∈ Fin n → Fin n → F such that
        matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n
      := ‹IsInvertibleMatrix A›
    We claim that (¬ (A is an invertible matrix) → B = 0)
      Suppose ¬ (A is an invertible matrix)
      Then B = 0
        := (this ‹IsInvertibleMatrix A›).elim
    Take B
    Then ((A is an invertible matrix) →
        matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n) ∧
        (¬ (A is an invertible matrix) → B = 0), as desired
      := ⟨fun _ ↦ ‹matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n›,
        this⟩
    Let C ∈ Fin n → Fin n → F
      Suppose ((A is an invertible matrix) →
          matrix_product A C = identity_matrix n ∧ matrix_product C A = identity_matrix n) ∧
        (¬ (A is an invertible matrix) → C = 0)
      We have matrix_product A C = identity_matrix n ∧ matrix_product C A = identity_matrix n
        := this.1 ‹IsInvertibleMatrix A›
      By matrix_inverse_pair_unique, C = B, as desired
        := matrix_inverse_pair_unique this.2
          ‹matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n›.1
  Case ¬ (A is an invertible matrix)
    We claim that ((A is an invertible matrix) →
        matrix_product A 0 = identity_matrix n ∧
        matrix_product 0 A = identity_matrix n)
      Suppose A is an invertible matrix
      Then matrix_product A 0 = identity_matrix n ∧
          matrix_product 0 A = identity_matrix n
        := (‹¬ IsInvertibleMatrix A› this).elim
    Take 0
    Then ((A is an invertible matrix) →
        matrix_product A 0 = identity_matrix n ∧
        matrix_product 0 A = identity_matrix n) ∧
        (¬ (A is an invertible matrix) → (0 : Fin n → Fin n → F) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let C ∈ Fin n → Fin n → F
      Suppose ((A is an invertible matrix) →
          matrix_product A C = identity_matrix n ∧ matrix_product C A = identity_matrix n) ∧
        (¬ (A is an invertible matrix) → C = 0)
      Then C = 0, as desired
        := this.2 ‹¬ IsInvertibleMatrix A›

Theorem matrixInverse_characterization
  Let n ∈ ℕ and A, B : Fin n → Fin n → F
  Suppose matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n
  Then matrixInverse A = B
Proof
  We have A is an invertible matrix
    := ⟨B, ‹matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n›⟩
  We have matrix_product A (matrixInverse A) = identity_matrix n ∧
      matrix_product (matrixInverse A) A = identity_matrix n using matrixInverse
    := (matrixInverse_spec A).1 this
  By matrix_inverse_pair_unique, matrixInverse A = B
    := matrix_inverse_pair_unique this.2
      ‹matrix_product A B = identity_matrix n ∧ matrix_product B A = identity_matrix n›.1

Theorem 3.81 matrixOf_comp_bases (matrix of product of linear maps)
  Let U be a vector space over F
  Let V be a vector space over F
  Let W be a vector space over F
  Let m, n, p ∈ ℕ
  Let T be a linear map from U to V
  Let S be a linear map from V to W
  Let u : Fin m → U and v : Fin n → V and w : Fin p → W
  Suppose u is a basis of U, v is a basis of V,
    and w is a basis of W
  Then matrixOf (S ⋅ T) u w = matrix_product (matrixOf S v w) (matrixOf T u v)
Proof
  By 3.43, matrixOf (S ⋅ T) u w =
      matrix_product (matrixOf S v w) (matrixOf T u v), as desired
    := matrixOf_comp T S ‹IsBasis u Set.univ› ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›

Theorem 3.82 matrixOf_id_inverse (matrix of identity operator with respect to two bases)
  Let V be a vector space over F
  Let n ∈ ℕ and u, v : Fin n → V
  Suppose u is a basis of V and v is a basis of V
  Then (matrixOf (I (V := V)) u v) is an invertible matrix ∧
    (matrixOf (I (V := V)) v u) is an invertible matrix ∧
    matrixInverse (matrixOf (I (V := V)) u v) = matrixOf (I (V := V)) v u ∧
    matrixInverse (matrixOf (I (V := V)) v u) = matrixOf (I (V := V)) u v
Proof
  We have I (V := V) ⋅ I (V := V) = I
    := rfl
  We have matrix_product (matrixOf I v u) (matrixOf I u v) =
      matrixOf (I (V := V) ⋅ I (V := V)) u u using 3.81
    := (matrixOf_comp_bases (I (V := V)) (I (V := V))
      ‹IsBasis u Set.univ› ‹IsBasis v Set.univ› ‹IsBasis u Set.univ›).symm
  Hence matrix_product (matrixOf I v u) (matrixOf I u v) =
      identity_matrix n using matrixOf_identity
    := by rw [this, ‹I (V := V) ⋅ I (V := V) = I (V := V)›,
      matrixOf_identity ‹IsBasis u Set.univ›]
  We have matrix_product (matrixOf I u v) (matrixOf I v u) =
      matrixOf (I (V := V) ⋅ I (V := V)) v v using 3.81
    := (matrixOf_comp_bases (I (V := V)) (I (V := V))
      ‹IsBasis v Set.univ› ‹IsBasis u Set.univ› ‹IsBasis v Set.univ›).symm
  Hence matrix_product (matrixOf I u v) (matrixOf I v u) =
      identity_matrix n using matrixOf_identity
    := by rw [this, ‹I (V := V) ⋅ I (V := V) = I (V := V)›,
      matrixOf_identity ‹IsBasis v Set.univ›]
  We claim that ((matrixOf I u v) is an invertible matrix)
    Take matrixOf I v u
    Then matrix_product (matrixOf I u v) (matrixOf I v u) =
        identity_matrix n ∧
        matrix_product (matrixOf I v u) (matrixOf I u v) =
        identity_matrix n
      := ⟨‹matrix_product (matrixOf (I (V := V)) u v) (matrixOf (I (V := V)) v u) =
          identity_matrix n›,
        ‹matrix_product (matrixOf (I (V := V)) v u) (matrixOf (I (V := V)) u v) =
          identity_matrix n›⟩
  We claim that ((matrixOf I v u) is an invertible matrix)
    Take matrixOf I u v
    Then matrix_product (matrixOf I v u) (matrixOf I u v) =
        identity_matrix n ∧
        matrix_product (matrixOf I u v) (matrixOf I v u) =
        identity_matrix n
      := ⟨‹matrix_product (matrixOf (I (V := V)) v u) (matrixOf (I (V := V)) u v) =
          identity_matrix n›,
        ‹matrix_product (matrixOf (I (V := V)) u v) (matrixOf (I (V := V)) v u) =
          identity_matrix n›⟩
  We have matrixInverse (matrixOf I u v) = matrixOf I v u
      using matrixInverse_characterization
    := matrixInverse_characterization
      ⟨‹matrix_product (matrixOf (I (V := V)) u v) (matrixOf (I (V := V)) v u) =
          identity_matrix n›,
        ‹matrix_product (matrixOf (I (V := V)) v u) (matrixOf (I (V := V)) u v) =
          identity_matrix n›⟩
  By matrixInverse_characterization, matrixInverse (matrixOf I v u) = matrixOf I u v, as desired
    := matrixInverse_characterization
      ⟨‹matrix_product (matrixOf (I (V := V)) v u) (matrixOf (I (V := V)) u v) =
          identity_matrix n›,
        ‹matrix_product (matrixOf (I (V := V)) u v) (matrixOf (I (V := V)) v u) =
          identity_matrix n›⟩

Theorem 3.84 change_of_basis (change-of-basis formula)
  Let V be a vector space over F
  Let n ∈ ℕ
  Let T be a linear map from V to V
  Let u, v : Fin n → V
  Suppose u is a basis of V and v is a basis of V
  Then matrixOf T u u = matrix_product
    (matrix_product (matrixInverse (matrixOf (I (V := V)) u v)) (matrixOf T v v))
    (matrixOf (I (V := V)) u v)
Proof
  We have matrixOf T u u =
      matrix_product (matrixOf I v u) (matrixOf T u v) using 3.81
    := (matrixOf_comp_bases T (I (V := V))
      ‹IsBasis u Set.univ› ‹IsBasis v Set.univ› ‹IsBasis u Set.univ›)
  We have matrixInverse (matrixOf I u v) = matrixOf I v u using 3.82
    := (matrixOf_id_inverse ‹IsBasis u Set.univ› ‹IsBasis v Set.univ›).2.2.1
  We have matrixOf T u u =
      matrix_product (matrixInverse (matrixOf I u v)) (matrixOf T u v)
    := by rw [this]; exact ‹matrixOf T u u =
      matrix_product (matrixOf (I (V := V)) v u) (matrixOf T u v)›
  We have matrixOf T u v =
      matrix_product (matrixOf T v v) (matrixOf I u v) using 3.81
    := (matrixOf_comp_bases (I (V := V)) T
      ‹IsBasis u Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›)
  Hence matrixOf T u u = matrix_product (matrixInverse (matrixOf I u v))
      (matrix_product (matrixOf T v v) (matrixOf I u v))
    := by rw [‹matrixOf T u u =
      matrix_product (matrixInverse (matrixOf (I (V := V)) u v)) (matrixOf T u v)›, this]
  Hence matrixOf T u u = matrix_product
      (matrix_product (matrixInverse (matrixOf I u v)) (matrixOf T v v))
      (matrixOf I u v), as desired using matrix_product_associativity
    := by rw [matrix_product_associativity
      (matrixInverse (matrixOf (I (V := V)) u v)) (matrixOf T v v)
      (matrixOf (I (V := V)) u v)]; exact this

Theorem 3.86 matrixOf_inverse (matrix of inverse equals inverse of matrix)
  Let V be a vector space over F
  Let n ∈ ℕ
  Let T be a linear map from V to V
  Let v : Fin n → V
  Suppose v is a basis of V and T is invertible
  Then matrixOf (inverse T) v v = matrixInverse (matrixOf T v v)
Proof
  We have inverse T ⋅ T = I ∧ T ⋅ inverse T = I using 3.61
    := (inverse_spec T).1 ‹IsInvertible T›
  We have matrix_product (matrixOf T v v) (matrixOf (inverse T) v v) =
      matrixOf (T ⋅ inverse T) v v using 3.81
    := (matrixOf_comp_bases (inverse T) T
      ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›).symm
  Hence matrix_product (matrixOf T v v) (matrixOf (inverse T) v v) = identity_matrix n
      using matrixOf_identity
    := by rw [this, ‹inverse T ⋅ T = I ∧ T ⋅ inverse T = I›.2, matrixOf_identity ‹IsBasis v Set.univ›]
  We have matrix_product (matrixOf (inverse T) v v) (matrixOf T v v) =
      matrixOf (inverse T ⋅ T) v v using 3.81
    := (matrixOf_comp_bases T (inverse T)
      ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› ‹IsBasis v Set.univ›).symm
  Hence matrix_product (matrixOf (inverse T) v v) (matrixOf T v v) = identity_matrix n
      using matrixOf_identity
    := by rw [this, ‹inverse T ⋅ T = I ∧ T ⋅ inverse T = I›.1, matrixOf_identity ‹IsBasis v Set.univ›]
  By matrixInverse_characterization, matrixOf (inverse T) v v = matrixInverse (matrixOf T v v), as desired
    := (matrixInverse_characterization
      ⟨‹matrix_product (matrixOf T v v) (matrixOf (inverse T) v v) = identity_matrix n›, this⟩).symm

end Corpus.Axler
