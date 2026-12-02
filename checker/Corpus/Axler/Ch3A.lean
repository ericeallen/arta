import Corpus.Axler.Ch2C
import ArtaReader.Almanac.Functions


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Definition 3.1 LinearMap (linear map)
  Let F be ℝ or ℂ.
  Let V and W be vector spaces over F.
  A linear map from V to W is a function T : V → W such that
    (additivity) for all u, v ∈ V, T (u + v) = T u + T v;
    (homogeneity) for all a ∈ F and v ∈ V, T (a • v) = a • T v.

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

Definition 3.2 linear_maps (ℒ(V, W))
  Define linear_maps = LinearMap V W.

Definition 3.2(b) linear_operators (ℒ(V))
  Define linear_operators = LinearMap V V.

Theorem linear_map_ext
  Let S and T be linear maps from V to W.
  Suppose ∀ v : V, S v = T v.
  Then S = T.
Proof
  We have S.toFun = T.toFun
    := funext ‹∀ v : V, S v = T v›
  Then S = T, as desired
    := (LinearMap.mk.injEq S.toFun S.additivity S.homogeneity
      T.toFun T.additivity T.homogeneity).mpr this

Definition 3.3 map_zero (zero linear map)
  Define map_zero to be the unique T ∈ LinearMap V W such that ∀ v : V, T v = 0.
Proof of existence and uniqueness
  We claim that (∀ u v : V, (0 : W) = 0 + 0)
    Let u, v ∈ V
    Then (0 : W) = 0 + 0
      := (VectorSpace.additive_identity 0).symm
  We claim that (∀ a : F, ∀ v : V, (0 : W) = a • 0)
    Let a ∈ F
    Let v ∈ V
    By 1.31, (0 : W) = a • 0
      := (smul_zero a).symm
  Choose Z ∈ LinearMap V W such that ∀ v : V, Z v = 0
    := ⟨⟨fun _ ↦ 0, ‹∀ u v : V, (0 : W) = 0 + 0›, this⟩, fun _ ↦ rfl⟩
  Take Z
  Then ∀ v : V, Z v = 0, as desired
    := ‹∀ v : V, Z v = 0›
  Let T ∈ LinearMap V W
    Suppose ∀ v : V, T v = 0
    We claim that (∀ v : V, T v = Z v)
      Let v ∈ V
      Then T v = Z v
        := by rw [‹∀ v : V, T v = 0› v, ‹∀ v : V, Z v = 0› v]
    By linear_map_ext, T = Z, as desired
      := linear_map_ext this

noncomputable instance mapZero {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : Zero (LinearMap V W) :=
  ⟨_root_.Corpus.Axler.map_zero⟩

Definition 3.3(b) I (identity operator)
  Define I : LinearMap V V by I v = v.
Proof of (additivity)
  Let u, v ∈ V
  Then u + v = u + v, as desired
    := rfl
Proof of (homogeneity)
  Let a ∈ F and v ∈ V
  Then a • v = a • v, as desired
    := rfl

section IdentitySpecifications

variable [Arta.Standing.Scalars V F]

Theorem map_id_spec
  Let v ∈ V.
  Then I v = v.
Proof
  Then I v = v, as desired
    := rfl

Theorem map_id_unique
  Let T be a linear map from V to V.
  Then (∀ v : V, T v = v) → T = I.
Proof
  Suppose ∀ v : V, T v = v
  By linear_map_ext, T = I, as desired
    := linear_map_ext ‹∀ v : V, T v = v›

end IdentitySpecifications

section
attribute [eqns I_apply map_id_spec map_id_unique] I
end

Theorem combination_add
  Let n ∈ ℕ and v : Fin n → V and a, b : Fin n → F.
  Then (∑ k, (a k + b k) • v k) = (∑ k, a k • v k) + ∑ k, b k • v k.
Proof
  We claim that (∀ k : Fin n, (a k + b k) • v k = a k • v k + b k • v k)
    Let k ∈ Fin n
    Then (a k + b k) • v k = a k • v k + b k • v k
      := VectorSpace.distributivity_over_scalars (a k) (b k) (v k)
  Then (∑ k, (a k + b k) • v k) = (∑ k, a k • v k) + ∑ k, b k • v k
    := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_add_distrib]

Theorem combination_smul
  Let n ∈ ℕ and v : Fin n → V and a : Fin n → F and b ∈ F.
  Then (∑ k, (b ⋅ a k) • v k) = b • ∑ k, a k • v k.
Proof
  By 1.31, b • (0 : V) = 0
    := smul_zero b
  We claim that (∀ k : Fin n, (b ⋅ a k) • v k = b • (a k • v k))
    Let k ∈ Fin n
    Then (b ⋅ a k) • v k = b • (a k • v k)
      := VectorSpace.scalar_associativity b (a k) (v k)
  Then (∑ k, (b ⋅ a k) • v k) = b • ∑ k, a k • v k
    := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k),
      ← sum_map Finset.univ (f := fun x : V ↦ b • x) (fun k ↦ a k • v k)
        ‹b • (0 : V) = 0› (fun x y ↦ VectorSpace.distributivity_over_vectors b x y)]

Theorem combination_coordinate
  Let n ∈ ℕ and v : Fin n → V and k ∈ Fin n.
  Then (∑ j, (if j = k then 1 else 0) • v j) = v k.
Proof
  We claim that (∀ j : Fin n, (if j = k then 1 else 0) • v j = if j = k then v k else 0)
    Let j ∈ Fin n
    We consider the cases of j = k
    Case j = k
      Then 1 • v j = v k
        := by rw [this, VectorSpace.multiplicative_identity]
    Case j ≠ k
      Then 0 • v j = 0
        := zero_smul (v j)
  Then (∑ j, (if j = k then 1 else 0) • v j) = v k
    := by rw [sum_equal (S := Finset.univ) (fun j _ ↦ this j), sum_single k (v k)]

Theorem 3.4 linear_map_lemma (linear map lemma)
  Let n ∈ ℕ and v : Fin n → V and w : Fin n → W.
  Suppose v is a basis of V.
  Then ∃! T : LinearMap V W, ∀ k, T (v k) = w k.
Proof
  By 2.28, ∀ x : V, ∃! a : Fin n → F, x = ∑ k, a k • v k
    := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ›
  Define represent = fun a : Fin n → F ↦ ∑ k, a k • v k
  Define image = fun a : Fin n → F ↦ ∑ k, a k • w k
  Choose f ∈ V → W such that ∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k
      using Arta.Almanac.Functions.function_of_unique_representation
    := Arta.Almanac.Functions.function_of_unique_representation
      (f := represent) this image
  We claim that (∀ k, f (v k) = w k)
    Let k ∈ Fin n
    We have f (∑ j, (if j = k then 1 else 0) • v j) =
        ∑ j, (if j = k then 1 else 0) • w j
      := ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k› _
    Hence f (v k) = w k using combination_coordinate
      := by rw [combination_coordinate, combination_coordinate] at this; exact this
  We claim that (∀ x y : V, f (x + y) = f x + f y)
    Let x, y ∈ V
    We have ∃! a : Fin n → F, x = ∑ k, a k • v k
      := ‹∀ x : V, ∃! a : Fin n → F, x = ∑ k, a k • v k› x
    Choose a ∈ Fin n → F such that x = ∑ k, a k • v k
      := Arta.Almanac.Logic.unique_exists this
    We have ∃! b : Fin n → F, y = ∑ k, b k • v k
      := ‹∀ x : V, ∃! a : Fin n → F, x = ∑ k, a k • v k› y
    Choose b ∈ Fin n → F such that y = ∑ k, b k • v k
      := Arta.Almanac.Logic.unique_exists this
    We have f (x + y) = f (∑ k, (a k + b k) • v k)
      := by rw [combination_add, ← ‹x = ∑ k, a k • v k›, ← ‹y = ∑ k, b k • v k›]
    We have f (x + y) = ∑ k, (a k + b k) • w k
      := by rw [this, ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›]
    Hence f (x + y) = f x + f y using combination_add
      := by rw [this, combination_add, ‹x = ∑ k, a k • v k›, ‹y = ∑ k, b k • v k›,
        ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›,
        ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›]
  We claim that (∀ b : F, ∀ x : V, f (b • x) = b • f x)
    Let b ∈ F
    Let x ∈ V
    We have ∃! a : Fin n → F, x = ∑ k, a k • v k
      := ‹∀ x : V, ∃! a : Fin n → F, x = ∑ k, a k • v k› x
    Choose a ∈ Fin n → F such that x = ∑ k, a k • v k
      := Arta.Almanac.Logic.unique_exists this
    We have f (b • x) = f (∑ k, (b ⋅ a k) • v k)
      := by rw [combination_smul, ← ‹x = ∑ k, a k • v k›]
    We have f (b • x) = ∑ k, (b ⋅ a k) • w k
      := by rw [this, ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›]
    Hence f (b • x) = b • f x using combination_smul
      := by rw [this, combination_smul, ‹x = ∑ k, a k • v k›,
        ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›]
  Choose T ∈ LinearMap V W such that ∀ x : V, T x = f x
    := ⟨⟨f, ‹∀ x y : V, f (x + y) = f x + f y›, this⟩, fun _ ↦ rfl⟩
  Take T
  We claim that (∀ k, T (v k) = w k)
    Let k ∈ Fin n
    Then T (v k) = w k
      := by rw [‹∀ x : V, T x = f x› (v k), ‹∀ k, f (v k) = w k› k]
  Then ∀ k, T (v k) = w k, as desired
    := this
  Let S ∈ LinearMap V W
    Suppose ∀ k, S (v k) = w k
    We have S 0 = 0 using 1.30
      := by rw [← zero_smul (0 : V), LinearMap.homogeneity S 0 0, zero_smul (S 0)]
    We claim that (∀ a : Fin n → F, S (∑ k, a k • v k) = ∑ k, a k • w k)
      Let a ∈ Fin n → F
      We claim that (∀ k : Fin n, S (a k • v k) = a k • w k)
        Let k ∈ Fin n
        By LinearMap.homogeneity, S (a k • v k) = a k • w k
          := by rw [LinearMap.homogeneity, ‹∀ k, S (v k) = w k› k]
      Then S (∑ k, a k • v k) = ∑ k, a k • w k using sum_map and sum_equal
        := by rw [sum_map Finset.univ (f := fun x ↦ S x) (fun k ↦ a k • v k)
          ‹S (0 : V) = 0› S.additivity, sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
    We claim that (∀ x : V, S x = T x)
      Let x ∈ V
      We have ∃! a : Fin n → F, x = ∑ k, a k • v k
        := ‹∀ x : V, ∃! a : Fin n → F, x = ∑ k, a k • v k› x
      Choose a ∈ Fin n → F such that x = ∑ k, a k • v k
        := Arta.Almanac.Logic.unique_exists this
      Then S x = T x
        := by rw [‹∀ x : V, T x = f x›, ‹x = ∑ k, a k • v k›,
          ‹∀ a : Fin n → F, S (∑ k, a k • v k) = ∑ k, a k • w k›,
          ‹∀ a : Fin n → F, f (∑ k, a k • v k) = ∑ k, a k • w k›]
    By linear_map_ext, S = T, as desired
      := linear_map_ext this

Definition 3.5 map_add (addition of linear maps)
  Let S and T be linear maps from V to W.
  Define S + T to be the unique R ∈ LinearMap V W such that
    ∀ v : V, R v = S v + T v.
Proof of existence and uniqueness
  We claim that (∀ u v : V, S (u + v) + T (u + v) = (S u + T u) + (S v + T v))
    Let u, v ∈ V
    Then S (u + v) + T (u + v) = (S u + T u) + (S v + T v)
      := by rw [LinearMap.additivity, LinearMap.additivity,
        VectorSpace.associativity, ← VectorSpace.associativity (S v) (T u) (T v),
        VectorSpace.commutativity (S v) (T u), VectorSpace.associativity,
        ← VectorSpace.associativity]
  We claim that (∀ a : F, ∀ v : V, S (a • v) + T (a • v) = a • (S v + T v))
    Let a ∈ F
    Let v ∈ V
    Then S (a • v) + T (a • v) = a • (S v + T v)
      := by rw [LinearMap.homogeneity, LinearMap.homogeneity, VectorSpace.distributivity_over_vectors]
  Choose R ∈ LinearMap V W such that ∀ v : V, R v = S v + T v
    := ⟨⟨fun v ↦ S v + T v,
      ‹∀ u v : V, S (u + v) + T (u + v) = (S u + T u) + (S v + T v)›, this⟩, fun _ ↦ rfl⟩
  Take R
  Then ∀ v : V, R v = S v + T v, as desired
    := ‹∀ v : V, R v = S v + T v›
  Let R' ∈ LinearMap V W
    Suppose ∀ v : V, R' v = S v + T v
    We claim that (∀ v : V, R' v = R v)
      Let v ∈ V
      Then R' v = R v
        := by rw [‹∀ v : V, R' v = S v + T v› v, ‹∀ v : V, R v = S v + T v› v]
    By linear_map_ext, R' = R, as desired
      := linear_map_ext this

Definition 3.5(b) map_smul (scalar multiplication of linear maps)
  Let a ∈ F.
  Let T be a linear map from V to W.
  Define a • T to be the unique R ∈ LinearMap V W such that
    ∀ v : V, R v = a • T v.
Proof of existence and uniqueness
  We claim that (∀ u v : V, a • T (u + v) = a • T u + a • T v)
    Let u, v ∈ V
    Then a • T (u + v) = a • T u + a • T v
      := by rw [LinearMap.additivity, VectorSpace.distributivity_over_vectors]
  We claim that (∀ b : F, ∀ v : V, a • T (b • v) = b • (a • T v))
    Let b ∈ F
    Let v ∈ V
    Then a • T (b • v) = b • (a • T v)
      := by rw [LinearMap.homogeneity, ← VectorSpace.scalar_associativity,
        ← VectorSpace.scalar_associativity, ScalarField.multiplicative_commutativity]
  Choose R ∈ LinearMap V W such that ∀ v : V, R v = a • T v
    := ⟨⟨fun v ↦ a • T v, ‹∀ u v : V, a • T (u + v) = a • T u + a • T v›, this⟩,
      fun _ ↦ rfl⟩
  Take R
  Then ∀ v : V, R v = a • T v, as desired
    := ‹∀ v : V, R v = a • T v›
  Let R' ∈ LinearMap V W
    Suppose ∀ v : V, R' v = a • T v
    We claim that (∀ v : V, R' v = R v)
      Let v ∈ V
      Then R' v = R v
        := by rw [‹∀ v : V, R' v = a • T v› v, ‹∀ v : V, R v = a • T v› v]
    By linear_map_ext, R' = R, as desired
      := linear_map_ext this

noncomputable instance mapAdd {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : Add (LinearMap V W) :=
  ⟨map_add⟩

noncomputable instance mapSMul {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : SMul F (LinearMap V W) :=
  ⟨map_smul⟩

Theorem map_zero_apply
  Let v ∈ V.
  Then (0 : LinearMap V W) v = 0.
Proof
  Then (0 : LinearMap V W) v = 0
    := map_zero_spec v

Theorem map_add_apply
  Let S and T be linear maps from V to W.
  Let v ∈ V.
  Then (S + T) v = S v + T v.
Proof
  Then (S + T) v = S v + T v
    := map_add_spec S T v

Theorem map_smul_apply
  Let a ∈ F.
  Let T be a linear map from V to W.
  Let v ∈ V.
  Then (a • T) v = a • T v.
Proof
  Then (a • T) v = a • T v
    := map_smul_spec a T v

Theorem 3.6 linear_maps_vector_space (ℒ(V, W) is a vector space)
  (LinearMap V W), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ S T : LinearMap V W, S + T = T + S)
    Let S, T ∈ LinearMap V W
    We claim that (∀ v : V, (S + T) v = (T + S) v)
      Let v ∈ V
      Then (S + T) v = (T + S) v
        := by rw [map_add_apply, map_add_apply, VectorSpace.commutativity]
    By linear_map_ext, S + T = T + S
      := linear_map_ext this
  We claim that (∀ R S T : LinearMap V W, (R + S) + T = R + (S + T))
    Let R, S, T ∈ LinearMap V W
    We claim that (∀ v : V, ((R + S) + T) v = (R + (S + T)) v)
      Let v ∈ V
      Then ((R + S) + T) v = (R + (S + T)) v
        := by rw [map_add_apply, map_add_apply, map_add_apply, map_add_apply, VectorSpace.associativity]
    By linear_map_ext, (R + S) + T = R + (S + T)
      := linear_map_ext this
  We claim that (∀ a b : F, ∀ T : LinearMap V W, (a ⋅ b) • T = a • (b • T))
    Let a, b ∈ F
    Let T ∈ LinearMap V W
    We claim that (∀ v : V, ((a ⋅ b) • T) v = (a • (b • T)) v)
      Let v ∈ V
      Then ((a ⋅ b) • T) v = (a • (b • T)) v
        := by rw [map_smul_apply, map_smul_apply, map_smul_apply, VectorSpace.scalar_associativity]
    By linear_map_ext, (a ⋅ b) • T = a • (b • T)
      := linear_map_ext this
  We claim that (∀ T : LinearMap V W, T + 0 = T)
    Let T ∈ LinearMap V W
    We claim that (∀ v : V, (T + 0) v = T v)
      Let v ∈ V
      Then (T + 0) v = T v
        := by rw [map_add_apply, map_zero_apply, VectorSpace.additive_identity]
    By linear_map_ext, T + 0 = T
      := linear_map_ext this
  We claim that (∀ T : LinearMap V W, ∃ S : LinearMap V W, T + S = 0)
    Let T ∈ LinearMap V W
    Take (-1 : F) • T
    We claim that (∀ v : V, (T + (-1 : F) • T) v = (0 : LinearMap V W) v)
      Let v ∈ V
      Then (T + (-1 : F) • T) v = (0 : LinearMap V W) v
        := by rw [map_add_apply, map_smul_apply, map_zero_apply, neg_one_smul, inverse_equation]
    By linear_map_ext, T + (-1 : F) • T = 0, as desired
      := linear_map_ext this
  We claim that (∀ T : LinearMap V W, (1 : F) • T = T)
    Let T ∈ LinearMap V W
    We claim that (∀ v : V, ((1 : F) • T) v = T v)
      Let v ∈ V
      Then ((1 : F) • T) v = T v
        := by rw [map_smul_apply, VectorSpace.multiplicative_identity]
    By linear_map_ext, (1 : F) • T = T
      := linear_map_ext this
  We claim that (∀ a : F, ∀ S T : LinearMap V W, a • (S + T) = a • S + a • T)
    Let a ∈ F
    Let S, T ∈ LinearMap V W
    We claim that (∀ v : V, (a • (S + T)) v = (a • S + a • T) v)
      Let v ∈ V
      Then (a • (S + T)) v = (a • S + a • T) v
        := by rw [map_smul_apply, map_add_apply, map_add_apply, map_smul_apply, map_smul_apply,
          VectorSpace.distributivity_over_vectors]
    By linear_map_ext, a • (S + T) = a • S + a • T
      := linear_map_ext this
  We claim that (∀ a b : F, ∀ T : LinearMap V W, (a + b) • T = a • T + b • T)
    Let a, b ∈ F
    Let T ∈ LinearMap V W
    We claim that (∀ v : V, ((a + b) • T) v = (a • T + b • T) v)
      Let v ∈ V
      Then ((a + b) • T) v = (a • T + b • T) v
        := by rw [map_smul_apply, map_add_apply, map_smul_apply, map_smul_apply,
          VectorSpace.distributivity_over_scalars]
    By linear_map_ext, (a + b) • T = a • T + b • T
      := linear_map_ext this
  Then (LinearMap V W), with the additive identity, addition and scalar multiplication,
      is a vector space over F, as desired
    := ⟨‹∀ S T : LinearMap V W, S + T = T + S›,
      ‹∀ R S T : LinearMap V W, (R + S) + T = R + (S + T)›,
      ‹∀ a b : F, ∀ T : LinearMap V W, (a ⋅ b) • T = a • (b • T)›,
      ‹∀ T : LinearMap V W, T + 0 = T›,
      ‹∀ T : LinearMap V W, ∃ S : LinearMap V W, T + S = 0›,
      ‹∀ T : LinearMap V W, (1 : F) • T = T›,
      ‹∀ a : F, ∀ S T : LinearMap V W, a • (S + T) = a • S + a • T›, this⟩

Definition 3.7 map_comp (product of linear maps)
  Let U be a vector space over F.
  Let S be a linear map from V to W.
  Let T be a linear map from U to V.
  Define map_comp S T : LinearMap U W by map_comp S T u = S (T u).
Proof of (additivity)
  Let u, v ∈ U
  Then S (T (u + v)) = S (T u) + S (T v), as desired
    := by rw [LinearMap.additivity, LinearMap.additivity]
Proof of (homogeneity)
  Let a ∈ F and u ∈ U
  Then S (T (a • u)) = a • S (T u), as desired
    := by rw [LinearMap.homogeneity, LinearMap.homogeneity]

-- Prefer the exact map carriers to the generic homogeneous multiplication fallback.
noncomputable instance (priority := 1100) mapHMul {F : RealOrComplex} {U V W : Type*}
    [VectorSpace U F] [VectorSpace V F] [VectorSpace W F] :
    HMul (LinearMap V W) (LinearMap U V)
      (LinearMap U W) where
  hMul := map_comp

Theorem map_comp_spec
  Let U be a vector space over F.
  Let S be a linear map from V to W.
  Let T be a linear map from U to V.
  Let u ∈ U.
  Then (S ⋅ T) u = S (T u).
Proof
  Then (S ⋅ T) u = S (T u), as desired
    := rfl

Theorem map_comp_unique
  Let U be a vector space over F.
  Let S be a linear map from V to W.
  Let T be a linear map from U to V.
  Let R be a linear map from U to W.
  Then (∀ u : U, R u = S (T u)) → R = S ⋅ T.
Proof
  Suppose ∀ u : U, R u = S (T u)
  By linear_map_ext, R = S ⋅ T, as desired
    := linear_map_ext ‹∀ u : U, R u = S (T u)›

section
attribute [eqns map_comp_apply map_comp_spec map_comp_unique] map_comp
end

Theorem 3.8 map_product_laws (algebraic properties of products of linear maps)
  Let U be a vector space over F.
  Let X be a vector space over F.
  Then the following hold:
    (associativity) ∀ R : LinearMap W X, ∀ S : LinearMap V W,
      ∀ T : LinearMap U V, (R ⋅ S) ⋅ T = R ⋅ (S ⋅ T);
    (identity) ∀ T : LinearMap V W,
      T ⋅ I (V := V) = T ∧ I (V := W) ⋅ T = T;
    (distributivity) ∀ S₁ S₂ : LinearMap V W, ∀ T : LinearMap U V,
      (S₁ + S₂) ⋅ T = S₁ ⋅ T + S₂ ⋅ T;
    (distributivity on the other side) ∀ S : LinearMap V W,
      ∀ T₁ T₂ : LinearMap U V,
      S ⋅ (T₁ + T₂) = S ⋅ T₁ + S ⋅ T₂.
Proof
  We claim that (∀ R : LinearMap W X, ∀ S : LinearMap V W,
      ∀ T : LinearMap U V, (R ⋅ S) ⋅ T = R ⋅ (S ⋅ T))
    Let R ∈ LinearMap W X
    Let S ∈ LinearMap V W
    Let T ∈ LinearMap U V
    We claim that (∀ u : U, ((R ⋅ S) ⋅ T) u = (R ⋅ (S ⋅ T)) u)
      Let u ∈ U
      Then ((R ⋅ S) ⋅ T) u = (R ⋅ (S ⋅ T)) u
        := by rw [map_comp_spec, map_comp_spec, map_comp_spec, map_comp_spec]
    By linear_map_ext, (R ⋅ S) ⋅ T = R ⋅ (S ⋅ T)
      := linear_map_ext this
  We claim that (∀ T : LinearMap V W,
      T ⋅ I (V := V) = T ∧ I (V := W) ⋅ T = T)
    Let T ∈ LinearMap V W
    We claim that (∀ v : V, (T ⋅ I (V := V)) v = T v)
      Let v ∈ V
      Then (T ⋅ I (V := V)) v = T v
        := by rw [map_comp_spec, map_id_spec]
    We have T ⋅ I (V := V) = T, and call this rightIdentity using linear_map_ext
      := linear_map_ext this
    We claim that (∀ v : V, (I (V := W) ⋅ T) v = T v)
      Let v ∈ V
      Then (I (V := W) ⋅ T) v = T v
        := by rw [map_comp_spec, map_id_spec]
    We have I (V := W) ⋅ T = T using linear_map_ext
      := linear_map_ext this
    Then T ⋅ I (V := V) = T ∧ I (V := W) ⋅ T = T using rightIdentity
      := ⟨rightIdentity, this⟩
  We claim that (∀ S₁ S₂ : LinearMap V W, ∀ T : LinearMap U V,
      (S₁ + S₂) ⋅ T = S₁ ⋅ T + S₂ ⋅ T)
    Let S₁, S₂ ∈ LinearMap V W
    Let T ∈ LinearMap U V
    We claim that (∀ u : U, ((S₁ + S₂) ⋅ T) u = (S₁ ⋅ T + S₂ ⋅ T) u)
      Let u ∈ U
      Then ((S₁ + S₂) ⋅ T) u = (S₁ ⋅ T + S₂ ⋅ T) u
        := by rw [map_comp_spec, map_add_apply, map_add_apply, map_comp_spec, map_comp_spec]
    By linear_map_ext, (S₁ + S₂) ⋅ T = S₁ ⋅ T + S₂ ⋅ T
      := linear_map_ext this
  It suffices to show ∀ S : LinearMap V W, ∀ T₁ T₂ : LinearMap U V,
      S ⋅ (T₁ + T₂) = S ⋅ T₁ + S ⋅ T₂
    := fun h ↦ ⟨‹∀ R : LinearMap W X, ∀ S : LinearMap V W,
        ∀ T : LinearMap U V, (R ⋅ S) ⋅ T = R ⋅ (S ⋅ T)›,
      ‹∀ T : LinearMap V W, T ⋅ I (V := V) = T ∧ I (V := W) ⋅ T = T›,
      ‹∀ S₁ S₂ : LinearMap V W, ∀ T : LinearMap U V,
        (S₁ + S₂) ⋅ T = S₁ ⋅ T + S₂ ⋅ T›, h⟩
  Let S ∈ LinearMap V W
  Let T₁, T₂ ∈ LinearMap U V
  We claim that (∀ u : U, (S ⋅ (T₁ + T₂)) u = (S ⋅ T₁ + S ⋅ T₂) u)
    Let u ∈ U
    Then (S ⋅ (T₁ + T₂)) u = (S ⋅ T₁ + S ⋅ T₂) u
      := by rw [map_comp_spec, map_add_apply, LinearMap.additivity, map_add_apply,
        map_comp_spec, map_comp_spec]
  By linear_map_ext, S ⋅ (T₁ + T₂) = S ⋅ T₁ + S ⋅ T₂, as desired
    := linear_map_ext this

noncomputable instance operatorMonoid {F : RealOrComplex} {V : Type*} [VectorSpace V F] :
    Monoid (LinearMap V V) where
  one := I
  mul := map_comp
  mul_assoc _ _ _ := linear_map_ext (fun _ ↦ rfl)
  one_mul _ := linear_map_ext (fun _ ↦ rfl)
  mul_one _ := linear_map_ext (fun _ ↦ rfl)
  npow n T := Nat.rec I (fun _ R ↦ map_comp R T) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

Theorem operator_composition_apply
  Let S and T be linear maps from V to V.
  Let v ∈ V.
  Then (S ⋅ T) v = S (T v).
Proof
  Then (S ⋅ T) v = S (T v), as desired
    := rfl

Theorem 3.10 linear_map_zero (linear maps take 0 to 0)
  Let T be a linear map from V to W.
  Then T 0 = 0.
Proof
  Define z = T 0
  We have z = T (0 + 0)
    := by rw [VectorSpace.additive_identity (0 : V)]
  We have z = z + z
    := by rw [LinearMap.additivity T 0 0] at this; exact this
  We have z + -z = (z + z) + -z
    := congrArg (fun y : W ↦ y + -z) this
  Hence T 0 = 0, as desired
    := by rw [inverse_equation, VectorSpace.associativity, inverse_equation,
      VectorSpace.additive_identity] at this; exact this.symm

Theorem linear_map_sub
  Let T be a linear map from V to W.
  Let u, v ∈ V.
  Then T (u - v) = T u - T v.
Proof
  We have T (u - v) = T u + T (-v)
    := LinearMap.additivity T u (-v)
  We have T (-v) = -(T v) using 1.32
    := by rw [← neg_one_smul v, LinearMap.homogeneity, neg_one_smul]
  Hence T (u - v) = T u - T v
    := by rw [‹T (u - v) = T u + T (-v)›]; exact congrArg (fun x : W ↦ T u + x) this

Theorem linear_map_combination
  Let T be a linear map from V to W.
  Let n ∈ ℕ and v : Fin n → V and a : Fin n → F.
  Then T (∑ k, a k • v k) = ∑ k, a k • T (v k).
Proof
  By 3.10, T 0 = 0
    := linear_map_zero T
  We have T (∑ k, a k • v k) = ∑ k, T (a k • v k) using sum_map
    := sum_map Finset.univ (f := fun x ↦ T x) (fun k ↦ a k • v k) this T.additivity
  We claim that (∀ k : Fin n, T (a k • v k) = a k • T (v k))
    Let k ∈ Fin n
    Then T (a k • v k) = a k • T (v k)
      := LinearMap.homogeneity T (a k) (v k)
  Then T (∑ k, a k • v k) = ∑ k, a k • T (v k) using sum_equal
    := by rw [‹T (∑ k, a k • v k) = ∑ k, T (a k • v k)›,
      sum_equal (S := Finset.univ) (fun k _ ↦ this k)]

end Corpus.Axler
