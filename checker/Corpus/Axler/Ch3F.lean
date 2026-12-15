import Corpus.Axler.Ch3E
import ArtaReader.Almanac.LeanLibrary.List

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
section Duality

Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

Definition 3.108 linear_functionals (linear functional)
  Define linear_functionals = LinearMap V F.

Definition 3.110 Dual (dual space)
  Define Dual = LinearMap V F.

attribute [reducible] linear_functionals Dual

section DualOperations

Theorem scalar_dimension
  F is finite-dimensional ∧ dim F = 1.
Proof
  Define e = fun _ : Fin 1 ↦ (1 : F)
  We claim that (∀ a : Fin 1 → F, (∑ j, a j • e j) = a 0)
    Let a ∈ Fin 1 → F
    We claim that (∀ j : Fin 1, a j • e j = if j = 0 then a 0 else 0)
      Let j ∈ Fin 1
      We have j = 0
        := Subsingleton.elim _ _
      Then a j • e j = if j = 0 then a 0 else 0
        := by rw [this, ite_eq_left rfl]; ring
    Then (∑ j, a j • e j) = a 0 using sum_equal and sum_single
      := by rw [sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_single 0 (a 0)]
  We claim that (∀ x : F, ∃! a : Fin 1 → F, x = ∑ j, a j • e j)
    Let x ∈ F
    Take fun _ ↦ x
    Then x = ∑ j, x • e j, as desired
      := (‹∀ a : Fin 1 → F, (∑ j, a j • e j) = a 0› (fun _ ↦ x)).symm
    Let a ∈ Fin 1 → F
      Suppose x = ∑ j, a j • e j
      We have x = a 0
        := by rw [this, ‹∀ a : Fin 1 → F, (∑ j, a j • e j) = a 0› a]
      We claim that (∀ j : Fin 1, a j = x)
        Let j ∈ Fin 1
        Then a j = x
          := by rw [Subsingleton.elim j 0]; exact ‹x = a 0›.symm
      Then a = fun _ ↦ x
        := funext this
  By 2.28, e is a basis of F
    := (isBasis_iff_unique e).mpr this
  Then F is finite-dimensional ∧ dim F = 1
    := ⟨⟨1, e, this.2⟩, dim_eq_length this⟩

Theorem linear_map_sum_apply
  Let X be a vector space over F.
  Let Y be a vector space over F.
  Let n ∈ ℕ and T : Fin n → LinearMap X Y and a : Fin n → F and x ∈ X.
  Then (∑ j, a j • T j) x = ∑ j, a j • T j x.
Proof
  By map_zero_apply, (0 : LinearMap X Y) x = 0
    := map_zero_apply x
  We have (∑ j, a j • T j) x = ∑ j, (a j • T j) x using sum_map
    := sum_map Finset.univ (f := fun R : LinearMap X Y ↦ R x)
      (fun j ↦ a j • T j) this (fun R S ↦ map_add_apply R S x)
  We claim that (∀ j, (a j • T j) x = a j • T j x)
    Let j ∈ Fin n
    Then (a j • T j) x = a j • T j x
      := map_smul_apply (a j) (T j) x
  Then (∑ j, a j • T j) x = ∑ j, a j • T j x using sum_equal
    := by rw [‹(∑ j, a j • T j) x = ∑ j, (a j • T j) x›,
      sum_equal (S := Finset.univ) (fun j _ ↦ this j)]

Theorem maps_agree_on_basis
  Let X be a vector space over F.
  Let Y be a vector space over F.
  Let n ∈ ℕ and v : Fin n → X.
  Suppose v is a basis of X.
  Let S and T be linear maps from X to Y.
  Suppose ∀ j, S (v j) = T (v j).
  Then S = T.
Proof
  Define image = fun j ↦ T (v j)
  By 3.4, ∃! R : LinearMap X Y, ∀ j, R (v j) = T (v j)
    := linear_map_lemma (w := image) ‹IsBasis v Set.univ›
  Then S = T using Arta.Almanac.Logic.unique_equal
    := Arta.Almanac.Logic.unique_equal this ‹∀ j, S (v j) = T (v j)› (fun _ ↦ rfl)

Theorem 3.111 dim_dual (dimension of the dual space)
  Suppose V is finite-dimensional.
  Then (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
    dim (Set.univ : Set (Dual (V := V))) = dim V.
Proof
  By scalar_dimension, F is finite-dimensional
    := scalar_dimension.1
  By 3.72, (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := V))) =
        dim V ⋅ dim F
    := dim_linear_maps ‹IsFiniteDimensional V› this
  By scalar_dimension, dim F = 1
    := scalar_dimension.2
  We have dim V ⋅ dim F = dim V
    := by rw [this]; omega
  We have dim (Set.univ : Set (Dual (V := V))) = dim V
    := ‹IsFiniteDimensional (Set.univ : Set Dual) ∧
      dim (Set.univ : Set Dual) = dim V ⋅ dim F›.2.trans this
  Then (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := V))) = dim V, as desired
    := ⟨‹IsFiniteDimensional (Set.univ : Set Dual) ∧
      dim (Set.univ : Set Dual) = dim V ⋅ dim F›.1, this⟩

Definition 3.112 dualBasis (dual basis)
  Let n ∈ ℕ and v : Fin n → V.
  Define dualBasis v to be the unique φ ∈ Fin n → Dual (V := V) such that
    ((v is a basis of V) → ∀ j k, φ j (v k) = if k = j then 1 else 0) ∧
    (¬ (v is a basis of V) → φ = 0).
Proof of existence and uniqueness
  Define coordinates = fun j k : Fin n ↦ if k = j then (1 : F) else 0
  We consider the cases of v is a basis of V
  Case v is a basis of V
    We claim that (∀ j : Fin n, ∃ φ : Dual, ∀ k, φ (v k) = coordinates j k)
      Let j ∈ Fin n
      Define δ = fun k : Fin n ↦ if k = j then (1 : F) else 0
      By 3.4, ∃! φ : Dual, ∀ k, φ (v k) = coordinates j k
        := linear_map_lemma (w := δ) ‹IsBasis v Set.univ›
      Then ∃ φ : Dual, ∀ k, φ (v k) = coordinates j k
        := Arta.Almanac.Logic.unique_exists this
    Choose φ ∈ Fin n → Dual (V := V) such that ∀ j k, φ j (v k) = coordinates j k
      := Classical.axiomOfChoice this
    We claim that (¬ (v is a basis of V) → φ = 0)
      Suppose ¬ (v is a basis of V)
      Then φ = 0
        := (this ‹IsBasis v Set.univ›).elim
    Take φ
    Then ((v is a basis of V) → ∀ j k, φ j (v k) = coordinates j k) ∧
        (¬ (v is a basis of V) → φ = 0), as desired
      := ⟨fun _ ↦ ‹∀ j k, φ j (v k) = coordinates j k›, this⟩
    Let ψ ∈ Fin n → Dual (V := V)
      Suppose ((v is a basis of V) → ∀ j k, ψ j (v k) = coordinates j k) ∧
        (¬ (v is a basis of V) → ψ = 0)
      We have ∀ j k, ψ j (v k) = coordinates j k
        := this.1 ‹IsBasis v Set.univ›
      We claim that (∀ j, ψ j = φ j)
        Let j ∈ Fin n
        We claim that (∀ k, ψ j (v k) = φ j (v k))
          Let k ∈ Fin n
          Then ψ j (v k) = φ j (v k)
            := by rw [‹∀ j k, ψ j (v k) = coordinates j k› j k,
              ‹∀ j k, φ j (v k) = coordinates j k› j k]
        By maps_agree_on_basis, ψ j = φ j
          := maps_agree_on_basis (S := ψ j) (T := φ j) ‹IsBasis v Set.univ› this
      Then ψ = φ, as desired
        := funext this
  Case ¬ (v is a basis of V)
    We claim that ((v is a basis of V) →
        ∀ j k, (0 : Fin n → Dual (V := V)) j (v k) = coordinates j k)
      Suppose v is a basis of V
      Then ∀ j k, (0 : Fin n → Dual (V := V)) j (v k) = coordinates j k
        := (‹¬ IsBasis v Set.univ› this).elim
    Take 0
    Then ((v is a basis of V) → ∀ j k, (0 : Fin n → Dual (V := V)) j (v k) = coordinates j k) ∧
        (¬ (v is a basis of V) → (0 : Fin n → Dual (V := V)) = 0), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let φ ∈ Fin n → Dual (V := V)
      Suppose ((v is a basis of V) → ∀ j k, φ j (v k) = coordinates j k) ∧
        (¬ (v is a basis of V) → φ = 0)
      Then φ = 0, as desired
        := this.2 ‹¬ IsBasis v Set.univ›

Theorem dualBasis_apply
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Let j, k ∈ Fin n.
  Then dualBasis v j (v k) = if k = j then 1 else 0.
Proof
  By 3.112, dualBasis v j (v k) = if k = j then 1 else 0
    := (dualBasis_spec v).1 ‹IsBasis v Set.univ› j k

Theorem 3.114 dualBasis_coefficients (dual basis gives coefficients for linear combination)
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then ∀ x : V, x = ∑ j, (dualBasis v j) x • v j.
Proof
  Let x ∈ V
  By 2.28, ∃! a : Fin n → F, x = ∑ k, a k • v k
    := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ› x
  Choose a ∈ Fin n → F such that x = ∑ k, a k • v k
    := Arta.Almanac.Logic.unique_exists this
  We claim that (∀ j, dualBasis v j x = a j)
    Let j ∈ Fin n
    We have dualBasis v j x = ∑ k, a k • dualBasis v j (v k) using linear_map_combination
      := by rw [‹x = ∑ k, a k • v k›]; exact linear_map_combination _ _ _
    We claim that (∀ k, a k • dualBasis v j (v k) = if k = j then a j else 0)
      Let k ∈ Fin n
      We consider the cases of k = j
      Case k = j
        Then a k • dualBasis v j (v k) = a j using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, this, ite_eq_left rfl]; ring
      Case k ≠ j
        Then a k • dualBasis v j (v k) = 0 using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, ite_eq_right this]; ring
    Hence dualBasis v j x = a j using sum_equal and sum_single
      := by rw [‹dualBasis v j x = ∑ k, a k • dualBasis v j (v k)›,
        sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_single j (a j)]
  We have ∀ j, a j • v j = dualBasis v j x • v j
    := fun j ↦ by rw [this j]
  We have (∑ j, a j • v j) = ∑ j, dualBasis v j x • v j using sum_equal
    := sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then x = ∑ j, dualBasis v j x • v j, as desired
    := ‹x = ∑ k, a k • v k›.trans this

Theorem 3.116 dualBasis_isBasis (dual basis is a basis of the dual space)
  Suppose V is finite-dimensional.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a basis of V.
  Then (dualBasis v) is a basis of (Set.univ : Set Dual).
Proof
  We claim that ((dualBasis v) is linearly independent)
    Let a ∈ Fin n → F
    Suppose (∑ j, a j • dualBasis v j) = 0
    Let k ∈ Fin n
    We have (∑ j, a j • dualBasis v j) (v k) = ∑ j, a j • dualBasis v j (v k)
        using linear_map_sum_apply
      := linear_map_sum_apply (T := dualBasis v) (a := a) (x := v k)
    We claim that (∀ j, a j • dualBasis v j (v k) = if j = k then a k else 0)
      Let j ∈ Fin n
      We consider the cases of j = k
      Case j = k
        Then a j • dualBasis v j (v k) = a k using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, this, ite_eq_left rfl]; ring
      Case j ≠ k
        Then a j • dualBasis v j (v k) = 0 using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, ite_eq_right (by omega)]; ring
    We have (∑ j, a j • dualBasis v j) (v k) = a k using sum_equal and sum_single
      := by rw [‹(∑ j, a j • dualBasis v j) (v k) = ∑ j, a j • dualBasis v j (v k)›,
        sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_single k (a k)]
    Hence a k = 0
      := by rw [← this, ‹(∑ j, a j • dualBasis v j) = 0›, map_zero_apply]
  By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := V))) = dim V
    := dim_dual ‹IsFiniteDimensional V›
  By dim_eq_length, n = dim (Set.univ : Set (Dual (V := V)))
    := by rw [this.2, dim_eq_length ‹IsBasis v Set.univ›]
  By 2.38, (dualBasis v) is a basis of (Set.univ : Set Dual), as desired
    := isBasis_of_linIndep ‹IsFiniteDimensional (Set.univ : Set Dual) ∧
        dim (Set.univ : Set Dual) = dim V›.1
      this ‹LinIndep (dualBasis v)›

Definition 3.118 dualMap (dual map)
  Let T be a linear map from V to W.
  Define dualMap T to be the unique S ∈ LinearMap (Dual (V := W)) (Dual (V := V)) such that
    ∀ φ : Dual (V := W), S φ = φ ⋅ T.
Proof of existence and uniqueness
  We claim that (∀ φ ψ : Dual (V := W), (φ + ψ) ⋅ T = φ ⋅ T + ψ ⋅ T)
    Let φ, ψ ∈ Dual (V := W)
    We claim that (∀ v : V, ((φ + ψ) ⋅ T) v = (φ ⋅ T + ψ ⋅ T) v)
      Let v ∈ V
      Then ((φ + ψ) ⋅ T) v = (φ ⋅ T + ψ ⋅ T) v
        := by rw [map_comp_spec, map_add_apply, map_add_apply, map_comp_spec, map_comp_spec]
    By linear_map_ext, (φ + ψ) ⋅ T = φ ⋅ T + ψ ⋅ T
      := linear_map_ext this
  We claim that (∀ a : F, ∀ φ : Dual (V := W), (a • φ) ⋅ T = a • (φ ⋅ T))
    Let a ∈ F
    Let φ ∈ Dual (V := W)
    We claim that (∀ v : V, ((a • φ) ⋅ T) v = (a • (φ ⋅ T)) v)
      Let v ∈ V
      Then ((a • φ) ⋅ T) v = (a • (φ ⋅ T)) v
        := by rw [map_comp_spec, map_smul_apply, map_smul_apply, map_comp_spec]
    By linear_map_ext, (a • φ) ⋅ T = a • (φ ⋅ T)
      := linear_map_ext this
  Choose S ∈ LinearMap (Dual (V := W)) (Dual (V := V)) such that
      ∀ φ : Dual (V := W), S φ = φ ⋅ T
    := ⟨⟨fun φ ↦ φ ⋅ T,
      ‹∀ φ ψ : Dual (V := W), (φ + ψ) ⋅ T = φ ⋅ T + ψ ⋅ T›, this⟩,
      fun _ ↦ rfl⟩
  Take S
  Then ∀ φ : Dual (V := W), S φ = φ ⋅ T, as desired
    := ‹∀ φ : Dual (V := W), S φ = φ ⋅ T›
  Let R ∈ LinearMap (Dual (V := W)) (Dual (V := V))
    Suppose ∀ φ : Dual (V := W), R φ = φ ⋅ T
    We claim that (∀ φ : Dual (V := W), R φ = S φ)
      Let φ ∈ Dual (V := W)
      Then R φ = S φ
        := by rw [‹∀ φ : Dual (V := W), R φ = φ ⋅ T› φ,
          ‹∀ φ : Dual (V := W), S φ = φ ⋅ T› φ]
    By linear_map_ext, R = S, as desired
      := linear_map_ext this

Theorem 3.120 dualMap_algebraic (algebraic properties of dual maps)
  Let U be a vector space over F.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) ∀ S : LinearMap V W, dualMap (S + T) = dualMap S + dualMap T;
    (b) ∀ a : F, dualMap (a • T) = a • dualMap T;
    (c) ∀ S : LinearMap W U,
      dualMap (S ⋅ T) = dualMap T ⋅ dualMap S.
Proof
  We claim that (∀ S : LinearMap V W, dualMap (S + T) = dualMap S + dualMap T)
    Let S ∈ LinearMap V W
    We claim that (∀ φ : Dual (V := W), dualMap (S + T) φ = (dualMap S + dualMap T) φ)
      Let φ ∈ Dual (V := W)
      We claim that (∀ v : V, dualMap (S + T) φ v = (dualMap S + dualMap T) φ v)
        Let v ∈ V
        Then dualMap (S + T) φ v = (dualMap S + dualMap T) φ v using 3.118
          := by rw [dualMap_spec, map_comp_spec, map_add_apply, LinearMap.additivity,
            map_add_apply, map_add_apply, dualMap_spec, dualMap_spec, map_comp_spec, map_comp_spec]
      By linear_map_ext, dualMap (S + T) φ = (dualMap S + dualMap T) φ
        := linear_map_ext this
    By linear_map_ext, dualMap (S + T) = dualMap S + dualMap T
      := linear_map_ext this
  We claim that (∀ a : F, dualMap (a • T) = a • dualMap T)
    Let a ∈ F
    We claim that (∀ φ : Dual (V := W), dualMap (a • T) φ = (a • dualMap T) φ)
      Let φ ∈ Dual (V := W)
      We claim that (∀ v : V, dualMap (a • T) φ v = (a • dualMap T) φ v)
        Let v ∈ V
        Then dualMap (a • T) φ v = (a • dualMap T) φ v using 3.118
          := by rw [dualMap_spec, map_comp_spec, map_smul_apply, LinearMap.homogeneity,
            map_smul_apply, map_smul_apply, dualMap_spec, map_comp_spec]
      By linear_map_ext, dualMap (a • T) φ = (a • dualMap T) φ
        := linear_map_ext this
    By linear_map_ext, dualMap (a • T) = a • dualMap T
      := linear_map_ext this
  It suffices to show ∀ S : LinearMap W U,
      dualMap (S ⋅ T) = dualMap T ⋅ dualMap S
    := fun h ↦ ⟨‹∀ S : LinearMap V W, dualMap (S + T) = dualMap S + dualMap T›,
      ‹∀ a : F, dualMap (a • T) = a • dualMap T›, h⟩
  Let S ∈ LinearMap W U
  We claim that (∀ φ : Dual (V := U), dualMap (S ⋅ T) φ = (dualMap T ⋅ dualMap S) φ)
    Let φ ∈ Dual (V := U)
    By 3.118, dualMap (S ⋅ T) φ = φ ⋅ (S ⋅ T)
      := dualMap_spec _ _
    We have φ ⋅ (S ⋅ T) = (φ ⋅ S) ⋅ T using 3.8
      := ((map_product_laws (U := V) (V := W) (W := U) (X := F)).1 φ S T).symm
    We have (φ ⋅ S) ⋅ T = dualMap T (φ ⋅ S) using 3.118
      := (dualMap_spec _ _).symm
    We have dualMap T (φ ⋅ S) = dualMap T (dualMap S φ) using 3.118
      := by rw [dualMap_spec S φ]
    We have dualMap T (dualMap S φ) = (dualMap T ⋅ dualMap S) φ
      := (map_comp_spec _ _ _).symm
    Then dualMap (S ⋅ T) φ = (dualMap T ⋅ dualMap S) φ
      := by rw [‹dualMap (S ⋅ T) φ = φ ⋅ (S ⋅ T)›,
        ‹φ ⋅ (S ⋅ T) = (φ ⋅ S) ⋅ T›,
        ‹(φ ⋅ S) ⋅ T = dualMap T (φ ⋅ S)›,
        ‹dualMap T (φ ⋅ S) = dualMap T (dualMap S φ)›, this]
  By linear_map_ext, dualMap (S ⋅ T) = dualMap T ⋅ dualMap S, as desired
    := linear_map_ext this

Definition 3.121 annihilator (annihilator)
  Let U ⊆ V.
  Define annihilator U = {φ : Dual (V := V) | ∀ u ∈ U, φ u = 0}.

Theorem 3.124 annihilator_subspace (the annihilator is a subspace)
  Let U ⊆ V.
  Then (annihilator U) is a subspace of Dual.
Proof
  We claim that (∀ u ∈ U, (0 : Dual) u = 0)
    Let u ∈ U
    Then (0 : Dual) u = 0
      := map_zero_apply u
  Then 0 ∈ annihilator U
    := this
  We claim that (∀ φ ∈ annihilator U, ∀ ψ ∈ annihilator U, φ + ψ ∈ annihilator U)
    Let φ, ψ ∈ annihilator U
    Let u ∈ U
    We have (φ + ψ) u = φ u + ψ u
      := map_add_apply _ _ _
    Then (φ + ψ) u = 0
      := by rw [this, ‹φ ∈ annihilator U› u ‹u ∈ U›, ‹ψ ∈ annihilator U› u ‹u ∈ U›,
        VectorSpace.additive_identity]
  We claim that (∀ a : F, ∀ φ ∈ annihilator U, a • φ ∈ annihilator U)
    Let a ∈ F
    Let φ ∈ annihilator U
    Let u ∈ U
    We have (a • φ) u = a • φ u
      := map_smul_apply _ _ _
    Then (a • φ) u = 0 using 1.31
      := by rw [this, ‹φ ∈ annihilator U› u ‹u ∈ U›, smul_zero]
  By 1.34, (annihilator U) is a subspace of Dual, as desired
    := (subspace_iff (annihilator U)).mpr ⟨‹0 ∈ annihilator U›,
      ‹∀ φ ∈ annihilator U, ∀ ψ ∈ annihilator U, φ + ψ ∈ annihilator U›, this⟩

Theorem extend_linear_map
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let S be a linear map from U to W.
  Then ∃ T : LinearMap V W, ∀ u : U, T u.val = S u.
Proof
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  Choose m ∈ ℕ such that ∃ u : Fin m → V, u is a basis of U using finite_basis
    := finite_basis this
  Choose u ∈ Fin m → V such that u is a basis of U
    := ‹∃ u : Fin m → V, IsBasis u U›
  We have ∀ k, u k ∈ U using basis_vectors_mem
    := basis_vectors_mem ‹IsBasis u U›
  Choose b ∈ Fin m → U such that ∀ k, (b k).val = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ U› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k).val) = u, and call this lift_equation
    := funext ‹∀ k, (b k).val = u k›
  By subspace_basis_lift, b is a basis of U
    := subspace_basis_lift ‹Subspace U› ‹IsBasis u U› ‹∀ k, (b k).val = u k›
  Choose n ∈ ℕ such that ∃ w : Fin n → V,
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› ‹IsBasis u U›.1
  Choose w ∈ Fin n → V such that
      (the list u 0, …, u (m - 1), w 0, …, w (n - 1)) is a basis of V
    := ‹∃ w : Fin n → V, IsBasis (Fin.append u w) Set.univ›
  Define images = Fin.append (fun j ↦ S (b j)) (fun _ : Fin n ↦ 0)
  By 3.4, ∃! T : LinearMap V W, ∀ k, T (Fin.append u w k) = images k
    := linear_map_lemma (v := Fin.append u w) (w := images) ‹IsBasis (Fin.append u w) Set.univ›
  Choose T ∈ LinearMap V W such that
      ∀ k, T (Fin.append u w k) = images k
    := Arta.Almanac.Logic.unique_exists this
  We claim that (∀ k, T (u k) = S (b k))
    Let k ∈ Fin m
    We have T (Fin.append u w (Fin.castAdd n k)) =
        images (Fin.castAdd n k)
      := ‹∀ k, T (Fin.append u w k) = images k› _
    Then T (u k) = S (b k) using Arta.Almanac.FiniteSets.append_left
      := by simp only [images, Arta.Almanac.FiniteSets.append_left] at this; exact this
  We claim that (∀ x : U, T x.val = S x)
    Let x : U
    By 2.28, ∃! a : Fin m → F, x = ∑ k, a k • b k
      := (isBasis_iff_unique b).mp ‹IsBasis b U› x
    Choose a ∈ Fin m → F such that x = ∑ k, a k • b k
      := Arta.Almanac.Logic.unique_exists this
    We have x.val = ∑ k, a k • (b k).val using subspace_combination_coe
      := by rw [‹x = ∑ k, a k • b k›]; exact subspace_combination_coe ‹Subspace U› b a
    We have x.val = ∑ k, a k • u k using lift_equation
      := by rw [← lift_equation]; exact this
    We have T x.val = ∑ k, a k • T (u k) using linear_map_combination
      := by rw [this]; exact linear_map_combination T u a
    We claim that (∀ k, a k • T (u k) = a k • S (b k))
      Let k ∈ Fin m
      Then a k • T (u k) = a k • S (b k)
        := by rw [‹∀ k, T (u k) = S (b k)› k]
    We have T x.val = ∑ k, a k • S (b k) using sum_equal
      := by rw [‹T x.val = ∑ k, a k • T (u k)›,
        sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
    Then T x.val = S x using linear_map_combination
      := by rw [this, ‹x = ∑ k, a k • b k›, linear_map_combination]
  Then ∃ T : LinearMap V W, ∀ u : U, T u.val = S u, as desired
    := ⟨T, this⟩

Theorem 3.125 dim_annihilator (dimension of the annihilator)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then dim (annihilator U) = (dim V : ℤ) - dim U.
Proof
  Choose i ∈ LinearMap U V such that
      ∀ u : U, i u = u.val
    := ⟨⟨Subtype.val, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By restricted_space_finite_dimension, (Set.univ : Set U) is finite-dimensional ∧
      dim (Set.univ : Set U) = dim U, and call this carrier_dimension
    := restricted_space_finite_dimension ‹Subspace U› ‹IsFiniteDimensional U›
  By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := V))) = dim V
    := dim_dual ‹IsFiniteDimensional V›
  By 3.21, dim (Set.univ : Set (Dual (V := V))) =
      dim (null (dualMap i)) + dim (range (dualMap i))
    := (fundamental_theorem this.1 (dualMap i)).2
  We claim that (null (dualMap i) = annihilator U)
    We claim that (∀ φ : Dual, φ ∈ null (dualMap i) ↔ φ ∈ annihilator U)
      Let φ ∈ Dual (V := V)
      First suppose φ ∈ null (dualMap i)
        Let u ∈ U
        Choose z : U such that z.val = u
          := ⟨⟨u, ‹u ∈ U›⟩, rfl⟩
        We have dualMap i φ = 0
          := ‹φ ∈ null (dualMap i)›
        We have dualMap i φ z = 0
          := by rw [this, map_zero_apply z]
        Then φ u = 0 using 3.118
          := by rw [dualMap_spec, map_comp_spec, ‹∀ u : U, i u = u.val›, ‹z.val = u›] at this; exact this
      Conversely, suppose φ ∈ annihilator U
        We claim that (∀ u : U, dualMap i φ u = (0 : Dual (V := U)) u)
          Let u : U
          Then dualMap i φ u = (0 : Dual (V := U)) u using 3.118
            := by rw [dualMap_spec, map_comp_spec, ‹∀ u : U, i u = u.val›,
              ‹φ ∈ annihilator U› u.val u.property, map_zero_apply]
        By linear_map_ext, φ ∈ null (dualMap i), as desired
          := linear_map_ext this
    Then null (dualMap i) = annihilator U using Arta.Almanac.Sets.subset_antisymm
      := Arta.Almanac.Sets.subset_antisymm (fun φ h ↦ (this φ).mp h) (fun φ h ↦ (this φ).mpr h)
  We have dim (range (dualMap i)) + dim (annihilator U) = dim V
    := by rw [← this, ← (dim_dual ‹IsFiniteDimensional V›).2]; omega
  We claim that (∀ φ : Dual (V := U), φ ∈ range (dualMap i))
    Let φ ∈ Dual (V := U)
    Choose ψ ∈ Dual (V := V) such that ∀ u : U, ψ u.val = φ u
        using extend_linear_map
      := extend_linear_map ‹IsFiniteDimensional V› ‹Subspace U› φ
    We claim that (∀ u : U, dualMap i ψ u = φ u)
      Let u : U
      Then dualMap i ψ u = φ u using 3.118
        := by rw [dualMap_spec, map_comp_spec, ‹∀ u : U, i u = u.val›,
          ‹∀ u : U, ψ u.val = φ u›]
    By linear_map_ext, dualMap i ψ = φ
      := linear_map_ext this
    Then φ ∈ range (dualMap i)
      := ⟨ψ, this⟩
  We have range (dualMap i) = Set.univ using Arta.Almanac.Sets.eq_univ_of_forall
    := Arta.Almanac.Sets.eq_univ_of_forall this
  By 3.111, dim (Set.univ : Set (Dual (V := U))) = dim (Set.univ : Set U)
    := (dim_dual carrier_dimension.1).2
  By carrier_dimension, dim (Set.univ : Set (Dual (V := U))) = dim U
    := by rw [this, carrier_dimension.2]
  We have dim (range (dualMap i)) = dim U
    := by rw [‹range (dualMap i) = Set.univ›, this]
  Then dim (annihilator U) = (dim V : ℤ) - dim U, as desired
    := by omega

Theorem 3.127 annihilator_eq_iff (condition for the annihilator to equal {0} or the whole space)
  Suppose V is finite-dimensional.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Then the following hold:
    (a) annihilator U = {0} ↔ U = Set.univ;
    (b) annihilator U = Set.univ ↔ U = {0}.
Proof
  By 3.124, (annihilator U) is a subspace of Dual
    := annihilator_subspace U
  By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := V))) = dim V
    := dim_dual ‹IsFiniteDimensional V›
  By 2.25, (annihilator U) is finite-dimensional
    := subspace_finite_dimensional this.1 ‹Subspace (annihilator U)›
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  By 3.125, dim (annihilator U) =
      (dim V : ℤ) - dim U
    := dim_annihilator ‹IsFiniteDimensional V› ‹Subspace U›
  We claim that (annihilator U = {0} ↔ U = Set.univ)
    We have annihilator U = {0} ↔ dim (annihilator U) = 0 using dimension_zero_iff
      := (dimension_zero_iff ‹Subspace (annihilator U)› ‹IsFiniteDimensional (annihilator U)›).symm
    We have dim (annihilator U) = 0 ↔ dim U = dim V
      := by omega
    We have dim U = dim V ↔ U = Set.univ using 2.39
      := ⟨eq_univ_of_dim_eq ‹IsFiniteDimensional V› ‹Subspace U›,
        fun h ↦ congrArg dim h⟩
    Then annihilator U = {0} ↔ U = Set.univ
      := by rw [‹annihilator U = {0} ↔ dim (annihilator U) = 0›,
        ‹dim (annihilator U) = 0 ↔ dim U = dim V›, this]
  We claim that (annihilator U = Set.univ ↔ U = {0})
    By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional
      := (dim_dual ‹IsFiniteDimensional V›).1
    By 3.124, (annihilator U) is a subspace of Dual
      := annihilator_subspace U
    We have annihilator U = Set.univ ↔
        dim (annihilator U) = dim (Set.univ : Set (Dual (V := V))) using 2.39
      := ⟨fun h ↦ congrArg dim h,
        eq_univ_of_dim_eq ‹IsFiniteDimensional (Set.univ : Set Dual)› ‹Subspace (annihilator U)›⟩
    We have dim (annihilator U) = dim (Set.univ : Set (Dual (V := V))) ↔
        dim (annihilator U) = dim V using 3.111
      := by rw [(dim_dual ‹IsFiniteDimensional V›).2]
    We have dim (annihilator U) = dim V ↔ dim U = 0
      := by omega
    We have dim U = 0 ↔ U = {0} using dimension_zero_iff
      := dimension_zero_iff ‹Subspace U› ‹IsFiniteDimensional U›
    Then annihilator U = Set.univ ↔ U = {0}
      := by rw [‹annihilator U = Set.univ ↔
          dim (annihilator U) = dim (Set.univ : Set Dual)›,
        ‹dim (annihilator U) = dim (Set.univ : Set Dual) ↔
          dim (annihilator U) = dim V›,
        ‹dim (annihilator U) = dim V ↔ dim U = 0›, this]
  Then (a) and (b) hold, as desired
    := ⟨‹annihilator U = {0} ↔ U = Set.univ›, this⟩

Theorem 3.128 null_dualMap (the null space of the dual map)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) null (dualMap T) = annihilator (range T);
    (b) (dim (null (dualMap T)) : ℤ) =
      (dim (null T) : ℤ) + (dim W : ℤ) - (dim V : ℤ).
Proof
  We claim that (null (dualMap T) = annihilator (range T))
    We claim that (null (dualMap T) ⊆ annihilator (range T))
      Let φ ∈ null (dualMap T)
      We have dualMap T φ = 0
        := ‹φ ∈ null (dualMap T)›
      We claim that (∀ v : V, φ (T v) = 0)
        Let v ∈ V
        We have dualMap T φ v = 0
          := by rw [‹dualMap T φ = 0›, map_zero_apply v]
        Then φ (T v) = 0 using 3.118
          := by rw [dualMap_spec, map_comp_spec] at this; exact this
      Let w ∈ range T
      Choose v ∈ V such that T v = w
        := ‹w ∈ range T›
      Then φ w = 0
        := by rw [← ‹T v = w›]; exact ‹∀ v : V, φ (T v) = 0› v
    We claim that (annihilator (range T) ⊆ null (dualMap T))
      Let φ ∈ annihilator (range T)
      We claim that (∀ v : V, φ (T v) = 0)
        Let v ∈ V
        Then φ (T v) = 0
          := ‹φ ∈ annihilator (range T)› (T v) ⟨v, rfl⟩
      We claim that (∀ v : V, dualMap T φ v = (0 : Dual) v)
        Let v ∈ V
        Then dualMap T φ v = (0 : Dual) v using 3.118
          := by rw [dualMap_spec, map_comp_spec, ‹∀ v : V, φ (T v) = 0› v, map_zero_apply]
      By linear_map_ext, φ ∈ null (dualMap T)
        := linear_map_ext this
    Then null (dualMap T) = annihilator (range T) using Arta.Almanac.Sets.subset_antisymm
      := Arta.Almanac.Sets.subset_antisymm ‹null (dualMap T) ⊆ annihilator (range T)› this
  We have dim (null (dualMap T)) = (dim (annihilator (range T)) : ℤ)
    := by rw [this]
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.125, dim (annihilator (range T)) =
      (dim W : ℤ) - dim (range T)
    := dim_annihilator ‹IsFiniteDimensional W› this
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  We have dim (null (dualMap T)) =
      dim (null T) + (dim W : ℤ) - dim V
    := by omega
  Then (a) and (b) hold, as desired
    := ⟨‹null (dualMap T) = annihilator (range T)›, this⟩

Theorem 3.129 surjective_iff_dual_injective (surjectivity is equivalent to injectivity of the dual)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Let T be a linear map from V to W.
  Then (T is surjective) ↔ ((dualMap T) is injective).
Proof
  We have (T is surjective) ↔ range T = Set.univ using range_eq_univ
    := range_eq_univ T
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  We have range T = Set.univ ↔ annihilator (range T) = {0} using 3.127
    := (annihilator_eq_iff ‹IsFiniteDimensional W› this).1.symm
  We have annihilator (range T) = {0} ↔ null (dualMap T) = {0} using 3.128
    := by rw [(null_dualMap ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T).1]
  We have null (dualMap T) = {0} ↔ ((dualMap T) is injective) using 3.15
    := (injective_iff_null (dualMap T)).symm
  Then (T is surjective) ↔ ((dualMap T : Dual (V := W) → Dual) is injective), as desired
    := by rw [‹((T : V → W) is surjective) ↔ range T = Set.univ›,
      ‹range T = Set.univ ↔ annihilator (range T) = {0}›,
      ‹annihilator (range T) = {0} ↔ null (dualMap T) = {0}›, this]

Theorem subspaces_equal_of_dimension
  Let A, B ⊆ V.
  Suppose A is a subspace of V and B is a subspace of V.
  Suppose A is finite-dimensional and B is finite-dimensional.
  Suppose A ⊆ B and dim A = dim B.
  Then A = B.
Proof
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of A using finite_basis
    := finite_basis ‹IsFiniteDimensional A›
  Choose u ∈ Fin n → V such that u is a basis of A
    := ‹∃ u : Fin n → V, IsBasis u A›
  We have ∀ k, u k ∈ A using basis_vectors_mem
    := basis_vectors_mem ‹IsBasis u A›
  We claim that (∀ k, u k ∈ B)
    Let k ∈ Fin n
    We have u k ∈ A
      := ‹∀ k, u k ∈ A› k
    Then u k ∈ B
      := ‹A ⊆ B› this
  Choose b ∈ Fin n → B such that ∀ k, (b k).val = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ B› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k).val) = u, and call this lift_equation
    := funext ‹∀ k, (b k).val = u k›
  We claim that (b is linearly independent)
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • b k) = 0
    We have (∑ k, a k • (b k).val) = 0 using subspace_combination_coe
      := by rw [← subspace_combination_coe (U := B) ‹Subspace B› b a]; exact congrArg Subtype.val this
    We have (∑ k, a k • u k) = 0 using lift_equation
      := by rw [← lift_equation]; exact this
    Then ∀ k, a k = 0
      := ‹IsBasis u A›.1 a this
  By restricted_space_finite_dimension, (Set.univ : Set B) is finite-dimensional ∧
      dim (Set.univ : Set B) = dim B, and call this carrier_dimension
    := restricted_space_finite_dimension (U := B) ‹Subspace B› ‹IsFiniteDimensional B›
  We have n = dim B using dim_eq_length
    := by rw [← ‹dim A = dim B›, dim_eq_length ‹IsBasis u A›]
  By 2.38 and carrier_dimension, b is a basis of B
    := isBasis_of_linIndep carrier_dimension.1
      (by rw [carrier_dimension.2]; exact this) ‹LinIndep b›
  We claim that (B ⊆ A)
    Let x ∈ B
    Choose y : B such that y.val = x
      := ⟨⟨x, ‹x ∈ B›⟩, rfl⟩
    By 2.28, ∃! a : Fin n → F, y = ∑ k, a k • b k
      := (isBasis_iff_unique b).mp ‹IsBasis b B› y
    Choose a ∈ Fin n → F such that y = ∑ k, a k • b k
      := Arta.Almanac.Logic.unique_exists this
    We have y.val = ∑ k, a k • (b k).val using subspace_combination_coe
      := by rw [‹y = ∑ k, a k • b k›]; exact subspace_combination_coe (U := B) ‹Subspace B› b a
    We have x = ∑ k, a k • u k using lift_equation
      := by rw [← lift_equation, ← ‹y.val = x›]; exact this
    We have x ∈ span u
      := ⟨a, this⟩
    Then x ∈ A
      := by rw [← ‹IsBasis u A›.2]; exact this
  Then A = B using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm ‹A ⊆ B› this

Theorem 3.130 range_dualMap (the range of the dual map)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) dim (range (dualMap T)) = dim (range T);
    (b) range (dualMap T) = annihilator (null T).
Proof
  By 3.111, (Set.univ : Set (Dual (V := W))) is finite-dimensional ∧
      dim (Set.univ : Set (Dual (V := W))) = dim W
    := dim_dual ‹IsFiniteDimensional W›
  By 3.21, dim (Set.univ : Set (Dual (V := W))) =
      dim (null (dualMap T)) + dim (range (dualMap T))
    := (fundamental_theorem this.1 (dualMap T)).2
  By 3.128, null (dualMap T) = annihilator (range T)
    := (null_dualMap ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T).1
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.125, dim (annihilator (range T)) =
      (dim W : ℤ) - dim (range T)
    := dim_annihilator ‹IsFiniteDimensional W› this
  We have dim (range (dualMap T)) = dim (range T)
    := by rw [← ‹null (dualMap T) = annihilator (range T)›] at this; omega
  We claim that (range (dualMap T) ⊆ annihilator (null T))
    Let φ ∈ range (dualMap T)
    Choose ψ ∈ Dual (V := W) such that dualMap T ψ = φ
      := ‹φ ∈ range (dualMap T)›
    Let v ∈ null T
    We have φ v = ψ (T v) using 3.118
      := by rw [← ‹dualMap T ψ = φ›, dualMap_spec, map_comp_spec]
    We have φ v = ψ 0
      := by rw [this, ‹v ∈ null T›]
    Then φ v = 0 using 3.10
      := by rw [this, linear_map_zero ψ]
  By 3.21, dim V = dim (null T) + dim (range T)
    := (fundamental_theorem ‹IsFiniteDimensional V› T).2
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 3.125, dim (annihilator (null T)) =
      (dim V : ℤ) - dim (null T)
    := dim_annihilator ‹IsFiniteDimensional V› this
  We have dim (range (dualMap T)) = dim (annihilator (null T))
    := by omega
  By 3.124, (annihilator (null T)) is a subspace of Dual
    := annihilator_subspace (null T)
  By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional
    := (dim_dual ‹IsFiniteDimensional V›).1
  By 2.25, (annihilator (null T)) is finite-dimensional
    := subspace_finite_dimensional this ‹Subspace (annihilator (null T))›
  By 3.18, (range (dualMap T)) is a subspace of Dual
    := range_subspace (dualMap T)
  By 3.21, (range (dualMap T)) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional (Set.univ : Set (Dual (V := W))) ∧
        dim (Set.univ : Set (Dual (V := W))) = dim W›.1 (dualMap T)).1
  By subspaces_equal_of_dimension, range (dualMap T) = annihilator (null T)
    := subspaces_equal_of_dimension ‹Subspace (range (dualMap T))› ‹Subspace (annihilator (null T))›
      this ‹IsFiniteDimensional (annihilator (null T))› ‹range (dualMap T) ⊆ annihilator (null T)›
      ‹dim (range (dualMap T)) = dim (annihilator (null T))›
  Then (a) and (b) hold, as desired
    := ⟨‹dim (range (dualMap T)) = dim (range T)›, this⟩

Theorem 3.131 injective_iff_dual_surjective (injectivity is equivalent to surjectivity of the dual)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Let T be a linear map from V to W.
  Then (T is injective) ↔ ((dualMap T) is surjective).
Proof
  We have (T is injective) ↔ null T = {0} using 3.15
    := injective_iff_null T
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  We have null T = {0} ↔ annihilator (null T) = Set.univ using 3.127
    := (annihilator_eq_iff ‹IsFiniteDimensional V› this).2.symm
  We have annihilator (null T) = Set.univ ↔ range (dualMap T) = Set.univ using 3.130
    := by rw [(range_dualMap ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T).2]
  We have range (dualMap T) = Set.univ ↔ ((dualMap T) is surjective)
      using range_eq_univ
    := (range_eq_univ (dualMap T)).symm
  Then (T is injective) ↔ ((dualMap T : Dual (V := W) → Dual) is surjective), as desired
    := by rw [‹((T : V → W) is injective) ↔ null T = {0}›,
      ‹null T = {0} ↔ annihilator (null T) = Set.univ›,
      ‹annihilator (null T) = Set.univ ↔ range (dualMap T) = Set.univ›, this]

Theorem 3.132 matrixOf_dualMap (matrix of the dual map is transpose of the matrix)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Let m, n ∈ ℕ and v : Fin n → V and w : Fin m → W.
  Suppose v is a basis of V and w is a basis of W.
  Let T be a linear map from V to W.
  Then matrixOf (dualMap T) (dualBasis w) (dualBasis v) = transpose (matrixOf T v w).
Proof
  Define A = matrixOf T v w
  Define C = matrixOf (dualMap T) (dualBasis w) (dualBasis v)
  By 3.116, (dualBasis v) is a basis of (Set.univ : Set Dual)
    := dualBasis_isBasis ‹IsFiniteDimensional V› ‹IsBasis v Set.univ›
  By 3.116, (dualBasis w) is a basis of (Set.univ : Set (Dual (V := W)))
    := dualBasis_isBasis ‹IsFiniteDimensional W› ‹IsBasis w Set.univ›
  We claim that (∀ j k, C k j = A j k)
    Let j ∈ Fin m
    Let k ∈ Fin n
    By matrixOf_equation, dualMap T (dualBasis w j) = ∑ r, C r j • dualBasis v r
      := matrixOf_equation (dualMap T)
        ‹IsBasis (dualBasis w) Set.univ› ‹IsBasis (dualBasis v) Set.univ› j
    We have dualBasis w j (T (v k)) = (∑ r, C r j • dualBasis v r) (v k) using 3.118
      := by rw [← this, dualMap_spec, map_comp_spec]
    We have dualBasis w j (T (v k)) = ∑ r, C r j • dualBasis v r (v k) using linear_map_sum_apply
      := by rw [this]; exact linear_map_sum_apply (T := dualBasis v) (a := fun r ↦ C r j) (x := v k)
    We claim that (∀ r, C r j • dualBasis v r (v k) = if r = k then C k j else 0)
      Let r ∈ Fin n
      We consider the cases of r = k
      Case r = k
        Then C r j • dualBasis v r (v k) = C k j using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, this, ite_eq_left rfl]; ring
      Case r ≠ k
        Then C r j • dualBasis v r (v k) = 0 using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis v Set.univ›, ite_eq_right (by omega)]; ring
    We have dualBasis w j (T (v k)) = C k j using sum_equal and sum_single
      := by rw [‹dualBasis w j (T (v k)) = ∑ r, C r j • dualBasis v r (v k)›,
        sum_equal (S := Finset.univ) (fun r _ ↦ this r), sum_single k (C k j)]
    By matrixOf_equation, T (v k) = ∑ r, A r k • w r
      := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› k
    We have dualBasis w j (T (v k)) = ∑ r, A r k • dualBasis w j (w r) using linear_map_combination
      := by rw [this]; exact linear_map_combination _ _ _
    We claim that (∀ r, A r k • dualBasis w j (w r) = if r = j then A j k else 0)
      Let r ∈ Fin m
      We consider the cases of r = j
      Case r = j
        Then A r k • dualBasis w j (w r) = A j k using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis w Set.univ›, this, ite_eq_left rfl]; ring
      Case r ≠ j
        Then A r k • dualBasis w j (w r) = 0 using dualBasis_apply
          := by rw [dualBasis_apply ‹IsBasis w Set.univ›, ite_eq_right this]; ring
    We have dualBasis w j (T (v k)) = A j k using sum_equal and sum_single
      := by rw [‹dualBasis w j (T (v k)) = ∑ r, A r k • dualBasis w j (w r)›,
        sum_equal (S := Finset.univ) (fun r _ ↦ this r), sum_single j (A j k)]
    Then C k j = A j k
      := ‹dualBasis w j (T (v k)) = C k j›.symm.trans this
  Then matrixOf (dualMap T) (dualBasis w) (dualBasis v) = transpose (matrixOf T v w), as desired
    := Arta.Almanac.Functions.equal_two_variables (fun k j ↦ this j k)

end DualOperations

end Duality

Theorem 3.133 colRank_eq_rowRank_by_duality (column rank equals row rank)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Then colRank A = rowRank A.
Proof
  Define v = fun k : Fin n ↦ fun j : Fin n ↦ if j = k then (1 : F) else 0
  Define w = fun k : Fin m ↦ fun j : Fin m ↦ if j = k then (1 : F) else 0
  By coordinate_basis, v is a basis of (Set.univ : Set (Fin n → F))
    := coordinate_basis n
  By coordinate_basis, w is a basis of (Set.univ : Set (Fin m → F))
    := coordinate_basis m
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := (coordinate_dimension n).1
  By coordinate_dimension, (Set.univ : Set (Fin m → F)) is finite-dimensional
    := (coordinate_dimension m).1
  Choose T ∈ LinearMap (Fin n → F) (Fin m → F) such that
      ∀ x j, T x j = ∑ k, A j k ⋅ x k using system_map
    := system_map A
  We claim that (∀ k, T (v k) = ∑ j, A j k • w j)
    Let k ∈ Fin n
    We claim that (∀ j, T (v k) j = A j k)
      Let j ∈ Fin m
      We have T (v k) j = ∑ r, A j r ⋅ (if r = k then 1 else 0), and call this image_equation
        := ‹∀ x j, T x j = ∑ k, A j k ⋅ x k› (v k) j
      We claim that (∀ r : Fin n, A j r ⋅ (if r = k then 1 else 0) = if r = k then A j k else 0)
        Let r ∈ Fin n
        We consider the cases of r = k
        Case r = k
          Then A j r ⋅ 1 = A j k
            := by rw [this]; ring
        Case r ≠ k
          Then A j r ⋅ 0 = 0
            := by ring
      Then T (v k) j = A j k using image_equation, sum_equal and sum_single
        := by rw [image_equation, sum_equal (S := Finset.univ) (fun r _ ↦ this r),
          sum_single k (A j k)]
    We have T (v k) = fun j ↦ A j k
      := funext this
    We have (∑ j, A j k • w j) = fun j ↦ A j k using coordinate_sum
      := coordinate_sum (fun j ↦ A j k)
    Then T (v k) = ∑ j, A j k • w j
      := ‹T (v k) = fun j ↦ A j k›.trans this.symm
  By matrixOf_characterization, A = matrixOf T v w
    := matrixOf_characterization (T := T) ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› this
  By 3.78, colRank A = dim (range T)
    := by rw [this]; exact (dim_range_eq_colRank ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
        ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› T ‹IsBasis v Set.univ› ‹IsBasis w Set.univ›).symm
  By 3.130, dim (range T) = dim (range (dualMap T))
    := (range_dualMap ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
      ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› T).1.symm
  By 3.116, (dualBasis w) is a basis of (Set.univ : Set (Dual (V := Fin m → F)))
    := dualBasis_isBasis ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› ‹IsBasis w Set.univ›
  By 3.116, (dualBasis v) is a basis of (Set.univ : Set (Dual (V := Fin n → F)))
    := dualBasis_isBasis ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))› ‹IsBasis v Set.univ›
  By 3.111, (Set.univ : Set (Dual (V := Fin m → F))) is finite-dimensional
    := (dim_dual ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))›).1
  By 3.111, (Set.univ : Set (Dual (V := Fin n → F))) is finite-dimensional
    := (dim_dual ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›).1
  By 3.78, dim (range (dualMap T)) = colRank (matrixOf (dualMap T) (dualBasis w) (dualBasis v))
    := dim_range_eq_colRank ‹IsFiniteDimensional (Set.univ : Set (Dual (V := Fin m → F)))›
      ‹IsFiniteDimensional (Set.univ : Set (Dual (V := Fin n → F)))› (dualMap T)
      ‹IsBasis (dualBasis w) Set.univ› ‹IsBasis (dualBasis v) Set.univ›
  By 3.132, matrixOf (dualMap T) (dualBasis w) (dualBasis v) = transpose A
    := by
      rw [‹A = matrixOf T v w›]
      exact matrixOf_dualMap ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
        ‹IsFiniteDimensional (Set.univ : Set (Fin m → F))› ‹IsBasis v Set.univ› ‹IsBasis w Set.univ› T
  We have colRank (transpose A) = rowRank A
    := rfl
  Then colRank A = rowRank A, as desired
    := by rw [‹colRank A = dim (range T)›,
      ‹dim (range T) = dim (range (dualMap T))›,
      ‹dim (range (dualMap T)) = colRank (matrixOf (dualMap T) (dualBasis w) (dualBasis v))›,
      ‹matrixOf (dualMap T) (dualBasis w) (dualBasis v) = transpose A›, this]

end Corpus.Axler
