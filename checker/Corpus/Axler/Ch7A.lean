import Corpus.Axler.Ch6C
import Corpus.Axler.Ch5D

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.Logic Arta.Almanac.Sets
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

Theorem operator_sum_value
  Let S, T be linear maps from V to W.
  Let v ∈ V.
  Then (S + T) v = S v + T v.
Proof
  By 3.5, (S + T) v = S v + T v, as desired
    := map_add_spec S T v

Theorem operator_scalar_value
  Let a ∈ F.
  Let T be a linear map from V to W.
  Let v ∈ V.
  Then (a • T) v = a • T v.
Proof
  By map_smul, (a • T) v = a • T v, as desired
    := map_smul_spec a T v

Theorem vector_difference_as_sum
  Let X be a vector space over F.
  Let x, y ∈ X.
  Then x - y = x + -y.
Proof
  Then x - y = x + -y, as desired
    := rfl

Definition 7.1 adjoint (adjoint)
  Let T be a linear map from V to W.
  Define adjoint T to be the unique S ∈ LinearMap W V such that
    ((V is finite-dimensional) →
      ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫) ∧
    (¬ (V is finite-dimensional) → S = 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    We claim that ∀ w : W, ∃ x : V, ∀ v : V, ⟪T v, w⟫ = ⟪v, x⟫
      Let w ∈ W
      Define φ = (rieszFunctional w ⋅ T)
      By 6.42, ∃! x : V, ∀ v : V, φ v = ⟪v, x⟫
        := riesz ‹IsFiniteDimensional V› φ
      By this and unique_exists, choose x ∈ V such that ∀ v : V, φ v = ⟪v, x⟫
        := unique_exists this
      We claim that ∀ v : V, ⟪T v, w⟫ = ⟪v, x⟫
        Let v ∈ V
        By 3.7 and rieszFunctional, φ v = ⟪T v, w⟫
          := by simp only [φ, map_comp_spec, rieszFunctional_spec]
        Hence ⟪T v, w⟫ = ⟪v, x⟫, as desired
          := by rw [← this]; exact ‹∀ v : V, φ v = ⟪v, x⟫› v
      Thus ∃ x : V, ∀ v : V, ⟪T v, w⟫ = ⟪v, x⟫, as desired
        := ⟨x, this⟩
    Choose p : W → V such that ∀ w : W, ∀ v : V, ⟪T v, w⟫ = ⟪v, p w⟫,
        and call this hp
      := Classical.axiomOfChoice this
    We claim that ∀ w₁ w₂ : W, p (w₁ + w₂) = p w₁ + p w₂
      Let w₁, w₂ ∈ W
      We claim that ∀ v : V, ⟪v, p (w₁ + w₂)⟫ = ⟪v, p w₁ + p w₂⟫
        Let v ∈ V
        By hp, ⟪v, p (w₁ + w₂)⟫ = ⟪T v, w₁ + w₂⟫
          := (hp (w₁ + w₂) v).symm
        By 6.6, ⟪T v, w₁ + w₂⟫ = ⟪T v, w₁⟫ + ⟪T v, w₂⟫
          := inner_basic.2.2.2.1 (T v) w₁ w₂
        By hp, ⟪T v, w₁⟫ + ⟪T v, w₂⟫ = ⟪v, p w₁⟫ + ⟪v, p w₂⟫
          := by rw [hp w₁ v, hp w₂ v]
        By 6.6, ⟪v, p w₁ + p w₂⟫ = ⟪v, p w₁⟫ + ⟪v, p w₂⟫
          := inner_basic.2.2.2.1 v (p w₁) (p w₂)
        Hence ⟪v, p (w₁ + w₂)⟫ = ⟪v, p w₁ + p w₂⟫, as desired
          := by rw [‹⟪v, p (w₁ + w₂)⟫ = ⟪T v, w₁ + w₂⟫›,
            ‹⟪T v, w₁ + w₂⟫ = ⟪T v, w₁⟫ + ⟪T v, w₂⟫›,
            ‹⟪T v, w₁⟫ + ⟪T v, w₂⟫ = ⟪v, p w₁⟫ + ⟪v, p w₂⟫›, this]
      By inner_second_extensionality, p (w₁ + w₂) = p w₁ + p w₂, as desired
        := inner_second_extensionality this
    We claim that ∀ a : F, ∀ w : W, p (a • w) = a • p w
      Let a ∈ F
      Let w ∈ W
      We claim that ∀ v : V, ⟪v, p (a • w)⟫ = ⟪v, a • p w⟫
        Let v ∈ V
        By hp, ⟪v, p (a • w)⟫ = ⟪T v, a • w⟫
          := (hp (a • w) v).symm
        By 6.6, ⟪T v, a • w⟫ = star a ⋅ ⟪T v, w⟫
          := inner_basic.2.2.2.2 a (T v) w
        By 6.6, ⟪v, a • p w⟫ = star a ⋅ ⟪v, p w⟫
          := inner_basic.2.2.2.2 a v (p w)
        By hp, ⟪v, p (a • w)⟫ = ⟪v, a • p w⟫, as desired
          := by rw [‹⟪v, p (a • w)⟫ = ⟪T v, a • w⟫›,
            ‹⟪T v, a • w⟫ = star a ⋅ ⟪T v, w⟫›, hp w v, this]
      By inner_second_extensionality, p (a • w) = a • p w, as desired
        := inner_second_extensionality this
    Choose S ∈ LinearMap W V such that ∀ w : W, S w = p w
      := ⟨⟨p, ‹∀ w₁ w₂ : W, p (w₁ + w₂) = p w₁ + p w₂›, this⟩, fun _ ↦ rfl⟩
    We claim that ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫
      Let v ∈ V
      Let w ∈ W
      By hp, ⟪T v, w⟫ = ⟪v, S w⟫, as desired
        := by rw [‹∀ w : W, S w = p w› w]; exact hp w v
    We have (V is finite-dimensional) →
        ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫
      := fun _ ↦ this
    We claim that ¬ (V is finite-dimensional) → S = 0
      Suppose ¬ (V is finite-dimensional)
      Then V is finite-dimensional, a contradiction
        := ‹IsFiniteDimensional V›
    Take S
    Then (((V is finite-dimensional) →
        ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫) ∧
        (¬ (V is finite-dimensional) → S = 0)), as desired
      := ⟨‹IsFiniteDimensional V →
        ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫›, this⟩
    Let Q ∈ LinearMap W V
      Suppose (((V is finite-dimensional) →
          ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, Q w⟫) ∧
          (¬ (V is finite-dimensional) → Q = 0)), and call this hQ
      We claim that ∀ w : W, Q w = S w
        Let w ∈ W
        We claim that ∀ v : V, ⟪v, Q w⟫ = ⟪v, S w⟫
          Let v ∈ V
          By hQ, ⟪v, Q w⟫ = ⟪T v, w⟫
            := (hQ.1 ‹IsFiniteDimensional V› v w).symm
          Hence ⟪v, Q w⟫ = ⟪v, S w⟫, as desired
            := by rw [this]; exact ‹∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫› v w
        By inner_second_extensionality, Q w = S w, as desired
          := inner_second_extensionality this
      By inner_maps_equal, Q = S, as desired
        := inner_maps_equal this
  Case ¬ (V is finite-dimensional)
    We claim that (V is finite-dimensional) →
        ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, (0 : LinearMap W V) w⟫
      Suppose V is finite-dimensional
      Then V is finite-dimensional, a contradiction
        := this
    Take 0
    Then (((V is finite-dimensional) →
        ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, (0 : LinearMap W V) w⟫) ∧
        (¬ (V is finite-dimensional) → (0 : LinearMap W V) = 0)), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let Q ∈ LinearMap W V
      Suppose (((V is finite-dimensional) →
          ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, Q w⟫) ∧
          (¬ (V is finite-dimensional) → Q = 0))
      Hence Q = 0, as desired
        := this.2 ‹¬ IsFiniteDimensional V›

Theorem adjoint_specification
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let v ∈ V and w ∈ W.
  Then ⟪T v, w⟫ = ⟪v, adjoint T w⟫.
Proof
  By 7.1, ⟪T v, w⟫ = ⟪v, adjoint T w⟫, as desired
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› v w

Theorem adjoint_characterization
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Let S be a linear map from W to V.
  Suppose ∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫.
  Then adjoint T = S.
Proof
  We claim that ∀ w : W, adjoint T w = S w
    Let w ∈ W
    We claim that ∀ v : V, ⟪v, adjoint T w⟫ = ⟪v, S w⟫
      Let v ∈ V
      By 7.1, ⟪v, adjoint T w⟫ = ⟪T v, w⟫
        := ((adjoint_spec T).1 ‹IsFiniteDimensional V› v w).symm
      Hence ⟪v, adjoint T w⟫ = ⟪v, S w⟫, as desired
        := by rw [this]; exact ‹∀ v : V, ∀ w : W, ⟪T v, w⟫ = ⟪v, S w⟫› v w
    By inner_second_extensionality, adjoint T w = S w, as desired
      := inner_second_extensionality this
  By inner_maps_equal, adjoint T = S, as desired
    := inner_maps_equal this

Theorem 7.4 adjoint_isLinear (adjoint of a linear map is a linear map)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Then (∀ u w : W, adjoint T (u + w) = adjoint T u + adjoint T w) ∧
    ∀ a : F, ∀ w : W, adjoint T (a • w) = a • adjoint T w.
Proof
  By 7.1, ∀ w : W, ∀ v : V, ⟪T v, w⟫ = ⟪v, adjoint T w⟫, and call this equation
    := fun w v ↦ (adjoint_spec T).1 ‹IsFiniteDimensional V› v w
  We claim that ∀ w₁ w₂ : W, adjoint T (w₁ + w₂) = adjoint T w₁ + adjoint T w₂
    Let w₁, w₂ ∈ W
    We claim that ∀ v : V, ⟪v, adjoint T (w₁ + w₂)⟫ = ⟪v, adjoint T w₁ + adjoint T w₂⟫
      Let v ∈ V
      By equation, ⟪v, adjoint T (w₁ + w₂)⟫ = ⟪T v, w₁ + w₂⟫
        := (equation (w₁ + w₂) v).symm
      By 6.6, ⟪T v, w₁ + w₂⟫ = ⟪T v, w₁⟫ + ⟪T v, w₂⟫
        := inner_basic.2.2.2.1 (T v) w₁ w₂
      By equation, ⟪T v, w₁⟫ + ⟪T v, w₂⟫ = ⟪v, adjoint T w₁⟫ + ⟪v, adjoint T w₂⟫
        := by rw [equation w₁ v, equation w₂ v]
      By 6.6, ⟪v, adjoint T w₁ + adjoint T w₂⟫ = ⟪v, adjoint T w₁⟫ + ⟪v, adjoint T w₂⟫
        := inner_basic.2.2.2.1 v (adjoint T w₁) (adjoint T w₂)
      Hence ⟪v, adjoint T (w₁ + w₂)⟫ = ⟪v, adjoint T w₁ + adjoint T w₂⟫, as desired
        := by rw [‹⟪v, adjoint T (w₁ + w₂)⟫ = ⟪T v, w₁ + w₂⟫›,
          ‹⟪T v, w₁ + w₂⟫ = ⟪T v, w₁⟫ + ⟪T v, w₂⟫›,
          ‹⟪T v, w₁⟫ + ⟪T v, w₂⟫ = ⟪v, adjoint T w₁⟫ + ⟪v, adjoint T w₂⟫›, this]
    By inner_second_extensionality, adjoint T (w₁ + w₂) = adjoint T w₁ + adjoint T w₂, as desired
      := inner_second_extensionality this
  We claim that ∀ a : F, ∀ w : W, adjoint T (a • w) = a • adjoint T w
    Let a ∈ F
    Let w ∈ W
    We claim that ∀ v : V, ⟪v, adjoint T (a • w)⟫ = ⟪v, a • adjoint T w⟫
      Let v ∈ V
      By equation, ⟪v, adjoint T (a • w)⟫ = ⟪T v, a • w⟫
        := (equation (a • w) v).symm
      By 6.6, ⟪T v, a • w⟫ = star a ⋅ ⟪T v, w⟫
        := inner_basic.2.2.2.2 a (T v) w
      By 6.6, ⟪v, a • adjoint T w⟫ = star a ⋅ ⟪v, adjoint T w⟫
        := inner_basic.2.2.2.2 a v (adjoint T w)
      By equation, ⟪v, adjoint T (a • w)⟫ = ⟪v, a • adjoint T w⟫, as desired
        := by rw [‹⟪v, adjoint T (a • w)⟫ = ⟪T v, a • w⟫›,
          ‹⟪T v, a • w⟫ = star a ⋅ ⟪T v, w⟫›, equation w v, this]
    By inner_second_extensionality, adjoint T (a • w) = a • adjoint T w, as desired
      := inner_second_extensionality this
  Thus (∀ u w : W, adjoint T (u + w) = adjoint T u + adjoint T w) ∧
      ∀ a : F, ∀ w : W, adjoint T (a • w) = a • adjoint T w, as desired
    := ⟨‹∀ w₁ w₂ : W, adjoint T (w₁ + w₂) = adjoint T w₁ + adjoint T w₂›, this⟩

Theorem adjoint_product_rule
  Suppose V is finite-dimensional.
  Suppose W is finite-dimensional.
  Let X be an inner product space over F.
  Let T be a linear map from V to W.
  Let S be a linear map from W to X.
  Then adjoint (S ⋅ T) = adjoint T ⋅ adjoint S.
Proof
  We claim that ∀ v : V, ∀ x : X,
      ⟪(S ⋅ T) v, x⟫ = ⟪v, (adjoint T ⋅ adjoint S) x⟫
    Let v ∈ V
    Let x ∈ X
    By 7.1, ⟪S (T v), x⟫ = ⟪T v, adjoint S x⟫
      := (adjoint_spec S).1 ‹IsFiniteDimensional W› (T v) x
    By 7.1, ⟪T v, adjoint S x⟫ = ⟪v, adjoint T (adjoint S x)⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v (adjoint S x)
    By 3.7, ⟪(S ⋅ T) v, x⟫ = ⟪v, (adjoint T ⋅ adjoint S) x⟫, as desired
      := by rw (transparency := .instances) [map_comp_spec, map_comp_spec,
        ‹⟪S (T v), x⟫ = ⟪T v, adjoint S x⟫›, this]
  By adjoint_characterization,
      adjoint (S ⋅ T) = adjoint T ⋅ adjoint S, as desired
    := adjoint_characterization ‹IsFiniteDimensional V› this

Theorem adjoint_identity_rule
  Suppose V is finite-dimensional.
  Then adjoint (I (V := V)) = I.
Proof
  We claim that ∀ v w : V, ⟪I v, w⟫ = ⟪v, I w⟫
    Let v, w ∈ V
    By map_id_spec, ⟪I v, w⟫ = ⟪v, I w⟫, as desired
      := by rw [map_id_spec, map_id_spec]
  By adjoint_characterization, adjoint I = I (V := V), as desired
    := adjoint_characterization ‹IsFiniteDimensional V› this

Theorem adjoint_twice_rule
  Suppose V is finite-dimensional.
  Suppose W is finite-dimensional.
  Let T be a linear map from V to W.
  Then adjoint (adjoint T) = T.
Proof
  We claim that ∀ w : W, ∀ v : V, ⟪adjoint T w, v⟫ = ⟪w, T v⟫
    Let w ∈ W
    Let v ∈ V
    Then ⟪adjoint T w, v⟫ = star ⟪v, adjoint T w⟫
      := InnerProductSpace.inner_product_laws.2.2.2.2 (adjoint T w) v
    By 7.1, ⟪v, adjoint T w⟫ = ⟪T v, w⟫
      := ((adjoint_spec T).1 ‹IsFiniteDimensional V› v w).symm
    Then ⟪w, T v⟫ = star ⟪T v, w⟫
      := InnerProductSpace.inner_product_laws.2.2.2.2 w (T v)
    Hence ⟪adjoint T w, v⟫ = ⟪w, T v⟫, as desired
      := by rw [‹⟪adjoint T w, v⟫ = star ⟪v, adjoint T w⟫›,
        ‹⟪v, adjoint T w⟫ = ⟪T v, w⟫›, this]
  By adjoint_characterization, adjoint (adjoint T) = T, as desired
    := adjoint_characterization ‹IsFiniteDimensional W› this

Theorem 7.5 adjoint_properties (properties of the adjoint)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let U be an inner product space over F.
  Suppose U is finite-dimensional.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) ∀ S : LinearMap V W, adjoint (S + T) = adjoint S + adjoint T;
    (b) ∀ a : F, adjoint (a • T) = star a • adjoint T;
    (c) adjoint (adjoint T) = T;
    (d) ∀ S : LinearMap W U,
      adjoint (S ⋅ T) = adjoint T ⋅ adjoint S;
    (e) adjoint (I (V := V)) = I;
    (f) (T is invertible) → (adjoint T) is invertible ∧
      inverse (adjoint T) = adjoint (inverse T).
Proof of (a)
  Let S ∈ LinearMap V W
  We claim that ∀ v : V, ∀ w : W, ⟪(S + T) v, w⟫ = ⟪v, (adjoint S + adjoint T) w⟫
    Let v ∈ V
    Let w ∈ W
    Then ⟪S v + T v, w⟫ = ⟪S v, w⟫ + ⟪T v, w⟫
      := InnerProductSpace.inner_product_laws.2.2.1 (S v) (T v) w
    By 7.1, ⟪S v, w⟫ = ⟪v, adjoint S w⟫
      := (adjoint_spec S).1 ‹IsFiniteDimensional V› v w
    By 7.1, ⟪T v, w⟫ = ⟪v, adjoint T w⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v w
    By 6.6, ⟪v, adjoint S w + adjoint T w⟫ = ⟪v, adjoint S w⟫ + ⟪v, adjoint T w⟫
      := inner_basic.2.2.2.1 v (adjoint S w) (adjoint T w)
    By 3.5, (S + T) v = S v + T v
      := map_add_spec S T v
    By 3.5, (adjoint S + adjoint T) w = adjoint S w + adjoint T w
      := map_add_spec (adjoint S) (adjoint T) w
    Hence ⟪(S + T) v, w⟫ = ⟪v, (adjoint S + adjoint T) w⟫, as desired
      := by rw [‹(S + T) v = S v + T v›, this,
        ‹⟪S v + T v, w⟫ = ⟪S v, w⟫ + ⟪T v, w⟫›,
        ‹⟪S v, w⟫ = ⟪v, adjoint S w⟫›, ‹⟪T v, w⟫ = ⟪v, adjoint T w⟫›,
        ‹⟪v, adjoint S w + adjoint T w⟫ = ⟪v, adjoint S w⟫ + ⟪v, adjoint T w⟫›]
  By adjoint_characterization, adjoint (S + T) = adjoint S + adjoint T, as desired
    := adjoint_characterization ‹IsFiniteDimensional V› this
Proof of (b)
  Let a ∈ F
  We claim that ∀ v : V, ∀ w : W, ⟪(a • T) v, w⟫ = ⟪v, (star a • adjoint T) w⟫
    Let v ∈ V
    Let w ∈ W
    Then ⟪a • T v, w⟫ = a ⋅ ⟪T v, w⟫
      := InnerProductSpace.inner_product_laws.2.2.2.1 a (T v) w
    By 7.1, ⟪T v, w⟫ = ⟪v, adjoint T w⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v w
    By 6.6, ⟪v, star a • adjoint T w⟫ = star (star a) ⋅ ⟪v, adjoint T w⟫
      := inner_basic.2.2.2.2 (star a) v (adjoint T w)
    By map_smul, (a • T) v = a • T v
      := map_smul_spec a T v
    By map_smul, (star a • adjoint T) w = star a • adjoint T w
      := map_smul_spec (star a) (adjoint T) w
    By conjugate_involution, ⟪(a • T) v, w⟫ = ⟪v, (star a • adjoint T) w⟫, as desired
      := by rw [‹(a • T) v = a • T v›, this,
        ‹⟪a • T v, w⟫ = a ⋅ ⟪T v, w⟫›,
        ‹⟪T v, w⟫ = ⟪v, adjoint T w⟫›,
        ‹⟪v, star a • adjoint T w⟫ = star (star a) ⋅ ⟪v, adjoint T w⟫›, conjugate_involution]
  By adjoint_characterization, adjoint (a • T) = star a • adjoint T, as desired
    := adjoint_characterization ‹IsFiniteDimensional V› this
Proof of (c)
  By adjoint_twice_rule, adjoint (adjoint T) = T, as desired
    := adjoint_twice_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T
Proof of (d)
  Let S ∈ LinearMap W U
  By adjoint_product_rule, adjoint (S ⋅ T) = adjoint T ⋅ adjoint S, as desired
    := adjoint_product_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T S
Proof of (e)
  By adjoint_identity_rule, adjoint I = I (V := V), as desired
    := adjoint_identity_rule ‹IsFiniteDimensional V›
Proof of (f)
  Suppose T is invertible
  Define S = adjoint (inverse T)
  By 3.61, inverse T ⋅ T = I (V := V) ∧ T ⋅ inverse T = I (V := W)
    := (inverse_spec T).1 ‹IsInvertible T›
  By adjoint_product_rule and adjoint_identity_rule, S ⋅ adjoint T = I (V := W)
    := by rw (transparency := .instances) [← adjoint_product_rule ‹IsFiniteDimensional W›
      ‹IsFiniteDimensional V› (inverse T) T,
      ‹inverse T ⋅ T = I (V := V) ∧ T ⋅ inverse T = I (V := W)›.2,
      adjoint_identity_rule ‹IsFiniteDimensional W›]
  By adjoint_product_rule and adjoint_identity_rule, adjoint T ⋅ S = I (V := V)
    := by rw (transparency := .instances) [← adjoint_product_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T (inverse T),
      ‹inverse T ⋅ T = I (V := V) ∧ T ⋅ inverse T = I (V := W)›.1,
      adjoint_identity_rule ‹IsFiniteDimensional V›]
  Then S is an inverse of (adjoint T)
    := ⟨‹S ⋅ adjoint T = I (V := W)›, this⟩
  Then (adjoint T) is invertible
    := ⟨S, this⟩
  By 3.61, (inverse (adjoint T)) is an inverse of (adjoint T)
    := (inverse_spec (adjoint T)).1 this
  By 3.60, ∃! R : LinearMap V W, R is an inverse of (adjoint T)
    := unique_inverse ‹IsInvertible (adjoint T)›
  By this and unique_equal, inverse (adjoint T) = S
    := unique_equal this ‹IsInverse (inverse (adjoint T)) (adjoint T)› ‹IsInverse S (adjoint T)›
  Thus (adjoint T) is invertible ∧ inverse (adjoint T) = adjoint (inverse T), as desired
    := ⟨‹IsInvertible (adjoint T)›, this⟩

Theorem adjoint_null_space
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then null (adjoint T) = orthogonalComplement (range T).
Proof
  We claim that null (adjoint T) ⊆ orthogonalComplement (range T)
    Let w ∈ null (adjoint T)
    Then adjoint T w = 0
      := ‹w ∈ null (adjoint T)›
    Let x ∈ range T
    Choose v ∈ V such that T v = x
      := ‹x ∈ range T›
    By 7.1, ⟪T v, w⟫ = ⟪v, adjoint T w⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v w
    By 6.6, ⟪x, w⟫ = 0, as desired
      := by rw [← ‹T v = x›, this, ‹adjoint T w = 0›, inner_basic.2.2.1 v]
  We claim that orthogonalComplement (range T) ⊆ null (adjoint T)
    Let w ∈ orthogonalComplement (range T)
    We claim that ∀ v : V, ⟪v, adjoint T w⟫ = 0
      Let v ∈ V
      Then T v ∈ range T
        := ⟨v, rfl⟩
      Hence ⟪T v, w⟫ = 0
        := ‹w ∈ orthogonalComplement (range T)› (T v) this
      By 7.1, ⟪v, adjoint T w⟫ = 0, as desired
        := by rw [← (adjoint_spec T).1 ‹IsFiniteDimensional V› v w]; exact this
    Then ⟪adjoint T w, adjoint T w⟫ = 0
      := this (adjoint T w)
    Hence adjoint T w = 0, as desired
      := (InnerProductSpace.inner_product_laws.2.1 (adjoint T w)).mp this
  By Arta.Almanac.Sets.subset_antisymm, null (adjoint T) = orthogonalComplement (range T), as desired
    := Arta.Almanac.Sets.subset_antisymm
      ‹null (adjoint T) ⊆ orthogonalComplement (range T)› this

Theorem adjoint_range_complement
  Suppose V is finite-dimensional.
  Let T be a linear map from V to W.
  Then range T = orthogonalComplement (null (adjoint T)).
Proof
  By 3.18, (range T) is a subspace of W
    := range_subspace T
  By 3.21, (range T) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› T).1
  By 6.52, range T = orthogonalComplement (orthogonalComplement (range T))
    := orthogonalComplement_twice ‹Subspace (range T)› this
  By adjoint_null_space, range T = orthogonalComplement (null (adjoint T)), as desired
    := by rw [this, adjoint_null_space ‹IsFiniteDimensional V› T]

Theorem 7.6 null_range_adjoint (null space and range of the adjoint)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Then the following hold:
    (a) null (adjoint T) = orthogonalComplement (range T);
    (b) range (adjoint T) = orthogonalComplement (null T);
    (c) null T = orthogonalComplement (range (adjoint T));
    (d) range T = orthogonalComplement (null (adjoint T)).
Proof of (a)
  By adjoint_null_space, null (adjoint T) = orthogonalComplement (range T), as desired
    := adjoint_null_space ‹IsFiniteDimensional V› T
Proof of (d)
  By adjoint_range_complement, range T = orthogonalComplement (null (adjoint T)), as desired
    := adjoint_range_complement ‹IsFiniteDimensional V› T
Proof of (c)
  By adjoint_null_space, null (adjoint (adjoint T)) = orthogonalComplement (range (adjoint T))
    := adjoint_null_space ‹IsFiniteDimensional W› (adjoint T)
  By adjoint_twice_rule, null T = orthogonalComplement (range (adjoint T)), as desired
    := by rw [adjoint_twice_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T] at this; exact this
Proof of (b)
  By adjoint_range_complement,
      range (adjoint T) = orthogonalComplement (null (adjoint (adjoint T)))
    := adjoint_range_complement ‹IsFiniteDimensional W› (adjoint T)
  By adjoint_twice_rule, range (adjoint T) = orthogonalComplement (null T), as desired
    := by rw [adjoint_twice_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› T] at this; exact this

Definition 7.7 conjTranspose (conjugate transpose)
  Let m, n ∈ ℕ and A : Fin m → Fin n → F.
  Define conjTranspose A = fun j k ↦ star (A k j).

Theorem matrix_orthonormal_entry
  Let T be a linear map from V to W.
  Let n, m ∈ ℕ and e : Fin n → V and f : Fin m → W.
  Suppose IsOrthonormalBasis V e.
  Suppose IsOrthonormalBasis W f.
  Let j ∈ Fin m and k ∈ Fin n.
  Then matrixOf T e f j k = ⟪T (e k), f j⟫.
Proof
  Define a = fun j ↦ matrixOf T e f j k
  Define b = fun j ↦ ⟪T (e k), f j⟫
  By 3.31, T (e k) = ∑ j, a j • f j
    := (matrixOf_spec T e f).1
      ⟨‹IsOrthonormalBasis V e›.2,
        ‹IsOrthonormalBasis W f›.2⟩ k
  By 6.30, T (e k) = ∑ j, b j • f j
    := (orthonormal_expansion (u := T (e k)) (v := T (e k))
      ‹IsOrthonormalBasis W f›).1
  By 2.28, ∃! c : Fin m → F, T (e k) = ∑ j, c j • f j
    := (isBasis_iff_unique f).mp ‹IsOrthonormalBasis W f›.2 (T (e k))
  By unique_equal, a = b
    := unique_equal this ‹T (e k) = ∑ j, a j • f j› ‹T (e k) = ∑ j, b j • f j›
  Hence matrixOf T e f j k = ⟪T (e k), f j⟫, as desired
    := congrFun this j

Theorem 7.9 matrix_adjoint (matrix of the adjoint equals conjugate transpose of the matrix)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to W.
  Let n, m ∈ ℕ and e : Fin n → V and f : Fin m → W.
  Suppose IsOrthonormalBasis V e.
  Suppose IsOrthonormalBasis W f.
  Then matrixOf (adjoint T) f e = conjTranspose (matrixOf T e f).
Proof
  We claim that ∀ j : Fin n, ∀ k : Fin m,
      matrixOf (adjoint T) f e j k = conjTranspose (matrixOf T e f) j k
    Let j ∈ Fin n
    Let k ∈ Fin m
    By matrix_orthonormal_entry, matrixOf (adjoint T) f e j k = ⟪adjoint T (f k), e j⟫
      := matrix_orthonormal_entry (adjoint T)
        ‹IsOrthonormalBasis W f›
        ‹IsOrthonormalBasis V e› j k
    By 7.1, ⟪adjoint T (f k), e j⟫ = ⟪f k, adjoint (adjoint T) (e j)⟫
      := (adjoint_spec (adjoint T)).1 ‹IsFiniteDimensional W› (f k) (e j)
    By adjoint_twice_rule, ⟪adjoint T (f k), e j⟫ = ⟪f k, T (e j)⟫
      := by rw [adjoint_twice_rule ‹IsFiniteDimensional V›
        ‹IsFiniteDimensional W› T] at this; exact this
    Then ⟪f k, T (e j)⟫ = star ⟪T (e j), f k⟫
      := InnerProductSpace.inner_product_laws.2.2.2.2 (f k) (T (e j))
    By matrix_orthonormal_entry, matrixOf T e f k j = ⟪T (e j), f k⟫
      := matrix_orthonormal_entry T
        ‹IsOrthonormalBasis V e›
        ‹IsOrthonormalBasis W f› k j
    Then conjTranspose (matrixOf T e f) j k = star (matrixOf T e f k j)
      := rfl
    Hence matrixOf (adjoint T) f e j k = conjTranspose (matrixOf T e f) j k, as desired
      := by rw [‹matrixOf (adjoint T) f e j k = ⟪adjoint T (f k), e j⟫›,
        ‹⟪adjoint T (f k), e j⟫ = ⟪f k, T (e j)⟫›,
        ‹⟪f k, T (e j)⟫ = star ⟪T (e j), f k⟫›,
        ← ‹matrixOf T e f k j = ⟪T (e j), f k⟫›, this]
  We claim that ∀ j : Fin n, matrixOf (adjoint T) f e j = conjTranspose (matrixOf T e f) j
    Let j ∈ Fin n
    Then matrixOf (adjoint T) f e j = conjTranspose (matrixOf T e f) j, as desired
      := funext fun k ↦ ‹∀ j : Fin n, ∀ k : Fin m,
        matrixOf (adjoint T) f e j k = conjTranspose (matrixOf T e f) j k› j k
  Hence matrixOf (adjoint T) f e = conjTranspose (matrixOf T e f), as desired
    := funext this

Definition 7.10 IsSelfAdjoint (self-adjoint)
  Let T be a linear map from V to V.
  T is self-adjoint iff T = adjoint T.

Theorem 7.12 eigenvalue_real (eigenvalues of self-adjoint operators)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then ∀ a : F, a is an eigenvalue of T → im a = 0.
Proof
  Let a ∈ F
  Suppose a is an eigenvalue of T
  Choose v ∈ V such that v ≠ 0 ∧ T v = a • v
    := ‹eigenvalue a T›
  Then v ≠ 0
    := ‹v ≠ 0 ∧ T v = a • v›.1
  Then T v = a • v
    := ‹v ≠ 0 ∧ T v = a • v›.2
  Then ⟪a • v, v⟫ = a ⋅ ⟪v, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.1 a v v
  By inner_self_norm_square, ⟪T v, v⟫ = a ⋅ ‖v‖ ^ 2
    := by rw [‹T v = a • v›, this, inner_self_norm_square]
  By 7.1, ⟪T v, v⟫ = ⟪v, adjoint T v⟫
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› v v
  Hence ⟪T v, v⟫ = ⟪v, T v⟫
    := by rw [← ‹IsSelfAdjoint T›] at this; exact this
  By 6.6, ⟪v, a • v⟫ = star a ⋅ ⟪v, v⟫
    := inner_basic.2.2.2.2 a v v
  By inner_self_norm_square, ⟪v, T v⟫ = star a ⋅ ‖v‖ ^ 2
    := by rw [‹T v = a • v›, this, inner_self_norm_square]
  Hence a ⋅ ‖v‖ ^ 2 = star a ⋅ ‖v‖ ^ 2
    := by rw [← ‹⟪T v, v⟫ = a ⋅ ‖v‖ ^ 2›,
      ‹⟪T v, v⟫ = ⟪v, T v⟫›, this]
  We claim that (‖v‖ : F) ^ 2 ≠ 0
    Suppose for a contradiction that (‖v‖ : F) ^ 2 = 0
    By inner_self_norm_square, ⟪v, v⟫ = 0
      := by rw [inner_self_norm_square]; exact this
    Then v = 0, a contradiction
      := (InnerProductSpace.inner_product_laws.2.1 v).mp this
  By scalar_multiply_cancel_right, a = star a
    := scalar_multiply_cancel_right this
      ‹a ⋅ ‖v‖ ^ 2 = star a ⋅ ‖v‖ ^ 2›
  By conjugate_fixed_iff_imaginary_zero, im a = 0, as desired
    := (conjugate_fixed_iff_imaginary_zero a).mp this.symm

Theorem inner_difference_right
  Let u, v, w ∈ V.
  Then ⟪u, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫.
Proof
  Then ⟪u, v - w⟫ = star ⟪v - w, u⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 u (v - w)
  Then ⟪u, v⟫ = star ⟪v, u⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 u v
  Then ⟪u, w⟫ = star ⟪w, u⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 u w
  By inner_difference_left and conjugate_subtract, ⟪u, v - w⟫ = ⟪u, v⟫ - ⟪u, w⟫, as desired
    := by rw [‹⟪u, v - w⟫ = star ⟪v - w, u⟫›, inner_difference_left,
      conjugate_subtract, ‹⟪u, v⟫ = star ⟪v, u⟫›, this]

Theorem quadratic_difference
  Let T be a linear map from V to V.
  Let u, w ∈ V.
  Then ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ =
    2 ⋅ (⟪T u, w⟫ + ⟪T w, u⟫).
Proof
  By 6.6, ⟪T u + T w, u + w⟫ = ⟪T u + T w, u⟫ + ⟪T u + T w, w⟫
    := inner_basic.2.2.2.1 (T u + T w) u w
  Then ⟪T u + T w, u⟫ = ⟪T u, u⟫ + ⟪T w, u⟫
    := InnerProductSpace.inner_product_laws.2.2.1 (T u) (T w) u
  Then ⟪T u + T w, w⟫ = ⟪T u, w⟫ + ⟪T w, w⟫
    := InnerProductSpace.inner_product_laws.2.2.1 (T u) (T w) w
  Hence ⟪T (u + w), u + w⟫ = ⟪T u, u⟫ + ⟪T w, u⟫ + ⟪T u, w⟫ + ⟪T w, w⟫
    := by rw [T.additivity,
      ‹⟪T u + T w, u + w⟫ = ⟪T u + T w, u⟫ + ⟪T u + T w, w⟫›,
      ‹⟪T u + T w, u⟫ = ⟪T u, u⟫ + ⟪T w, u⟫›, this]; ring
  By inner_difference_right, ⟪T u - T w, u - w⟫ = ⟪T u - T w, u⟫ - ⟪T u - T w, w⟫
    := inner_difference_right (T u - T w) u w
  By inner_map_difference and inner_difference_left,
      ⟪T (u - w), u - w⟫ = ⟪T u, u⟫ - ⟪T w, u⟫ - ⟪T u, w⟫ + ⟪T w, w⟫
    := by rw [inner_map_difference T u w, this, inner_difference_left, inner_difference_left]; ring
  Hence ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ =
      2 ⋅ (⟪T u, w⟫ + ⟪T w, u⟫), as desired
    := by rw [‹⟪T (u + w), u + w⟫ =
      ⟪T u, u⟫ + ⟪T w, u⟫ + ⟪T u, w⟫ + ⟪T w, w⟫›, this]; ring

Theorem polarization_identity
  Let T be a linear map from V to V.
  Let i ∈ F.
  Suppose star i = -i and i ⋅ i = -1.
  Let u, w ∈ V.
  Then ⟪T u, w⟫ =
    (⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫) / 4 +
    (⟪T (u + i • w), u + i • w⟫ - ⟪T (u - i • w), u - i • w⟫) / 4 ⋅ i.
Proof
  Define a = ⟪T u, w⟫
  Define b = ⟪T w, u⟫
  By quadratic_difference, ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ = 2 ⋅ (a + b)
    := quadratic_difference T u w
  By quadratic_difference,
      ⟪T (u + i • w), u + i • w⟫ - ⟪T (u - i • w), u - i • w⟫ =
        2 ⋅ (⟪T u, i • w⟫ + ⟪T (i • w), u⟫)
    := quadratic_difference T u (i • w)
  By 6.6, ⟪T u, i • w⟫ = star i ⋅ a
    := inner_basic.2.2.2.2 i (T u) w
  Hence ⟪T u, i • w⟫ = -i ⋅ a
    := by rw [this, ‹star i = -i›]
  Then ⟪i • T w, u⟫ = i ⋅ b
    := InnerProductSpace.inner_product_laws.2.2.2.1 i (T w) u
  Hence ⟪T (i • w), u⟫ = i ⋅ b
    := by rw [T.homogeneity, this]
  We have i ^ 2 = i ⋅ i
    := by ring
  Hence i ^ 2 = -1
    := this.trans ‹i ⋅ i = -1›
  We have 2 ⋅ (a + b) / 4 + 2 ⋅ (-i ⋅ a + i ⋅ b) / 4 ⋅ i =
      (a + b - i ^ 2 ⋅ a + i ^ 2 ⋅ b) / 2
    := by ring
  Hence 2 ⋅ (a + b) / 4 + 2 ⋅ (-i ⋅ a + i ⋅ b) / 4 ⋅ i = a
    := by rw [this, ‹i ^ 2 = -1›]; ring
  Thus ⟪T u, w⟫ =
      (⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫) / 4 +
      (⟪T (u + i • w), u + i • w⟫ - ⟪T (u - i • w), u - i • w⟫) / 4 ⋅ i, as desired
    := by rw [‹⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ = 2 ⋅ (a + b)›,
      ‹⟪T (u + i • w), u + i • w⟫ - ⟪T (u - i • w), u - i • w⟫ =
        2 ⋅ (⟪T u, i • w⟫ + ⟪T (i • w), u⟫)›,
      ‹⟪T u, i • w⟫ = -i ⋅ a›, ‹⟪T (i • w), u⟫ = i ⋅ b›, this]

Theorem polarization_zero
  Let T be a linear map from V to V.
  Let i ∈ F.
  Suppose star i = -i and i ⋅ i = -1.
  Suppose ∀ v : V, ⟪T v, v⟫ = 0.
  Then ∀ u w : V, ⟪T u, w⟫ = 0.
Proof
  Let u, w ∈ V
  By polarization_identity, ⟪T u, w⟫ =
      (⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫) / 4 +
      (⟪T (u + i • w), u + i • w⟫ - ⟪T (u - i • w), u - i • w⟫) / 4 ⋅ i
    := polarization_identity T ‹star i = -i› ‹i ⋅ i = -1› u w
  Hence ⟪T u, w⟫ = 0, as desired
    := by rw [this, ‹∀ v : V, ⟪T v, v⟫ = 0› (u + w),
      ‹∀ v : V, ⟪T v, v⟫ = 0› (u - w),
      ‹∀ v : V, ⟪T v, v⟫ = 0› (u + i • w),
      ‹∀ v : V, ⟪T v, v⟫ = 0› (u - i • w)]; ring

Theorem operator_zero_of_all_inner_zero
  Let T be a linear map from V to V.
  Suppose ∀ u w : V, ⟪T u, w⟫ = 0.
  Then T = 0.
Proof
  We claim that ∀ u : V, T u = (0 : LinearMap V V) u
    Let u ∈ V
    Then ⟪T u, T u⟫ = 0
      := ‹∀ u w : V, ⟪T u, w⟫ = 0› u (T u)
    Hence T u = 0
      := (InnerProductSpace.inner_product_laws.2.1 (T u)).mp this
    By 3.3, (0 : LinearMap V V) u = 0
      := map_zero_spec (W := V) u
    Hence T u = (0 : LinearMap V V) u, as desired
      := ‹T u = 0›.trans this.symm
  By inner_maps_equal, T = 0, as desired
    := inner_maps_equal this

Theorem 7.13 inner_self_eq_zero_iff_complex (orthogonality to every input characterizes zero)
  Let U be an inner product space over ℂ.
  Suppose U is finite-dimensional.
  Suppose U ≠ {0}.
  Let T be a linear map from U to U.
  Then (∀ v : U, ⟪T v, v⟫ = 0) ↔ T = 0.
Proof
  First suppose ∀ v : U, ⟪T v, v⟫ = 0
    By imaginary_unit_conjugate, star RCLike.I = -(RCLike.I : ℂ)
      := imaginary_unit_conjugate (F := ℂ)
    By complex_imaginary_square, (RCLike.I : ℂ) ⋅ RCLike.I = -1
      := complex_imaginary_square
    By polarization_zero, ∀ u w : U, ⟪T u, w⟫ = 0
      := polarization_zero ‹star RCLike.I = -(RCLike.I : ℂ)› this
        ‹∀ v : U, ⟪T v, v⟫ = 0›
    By operator_zero_of_all_inner_zero, T = 0, as desired
      := operator_zero_of_all_inner_zero this
  Conversely, suppose T = 0
    Let v ∈ U
    Then T v = 0
      := by rw [‹T = 0›]; exact map_zero_spec (F := ℂ) (V := U) (W := U) v
    By 6.6, ⟪T v, v⟫ = 0, as desired
      := by rw [this]; exact inner_basic.2.1 v

Theorem adjoint_diagonal_conjugate
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then ⟪adjoint T v, v⟫ = star ⟪T v, v⟫.
Proof
  Then ⟪adjoint T v, v⟫ = star ⟪v, adjoint T v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 (adjoint T v) v
  By 7.1, ⟪T v, v⟫ = ⟪v, adjoint T v⟫
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› v v
  Hence ⟪adjoint T v, v⟫ = star ⟪T v, v⟫, as desired
    := by rw [‹⟪adjoint T v, v⟫ = star ⟪v, adjoint T v⟫›, ← this]

Theorem operator_difference_value
  Let S, T be linear maps from V to V.
  Let v ∈ V.
  Then (S - T) v = S v - T v.
Proof
  By 1.32, -T = (-1 : F) • T
    := (neg_one_smul T).symm
  By vector_difference_as_sum and operator_sum_value, (S - T) v = S v + ((-1 : F) • T) v
    := by rw [vector_difference_as_sum]; rw [this, operator_sum_value]
  By 1.32 and operator_scalar_value, (S - T) v = S v - T v, as desired
    := by rw [this, operator_scalar_value, neg_one_smul]; exact rfl

Theorem 7.14 selfAdjoint_iff_inner_real (real quadratic form characterizes self-adjointness)
  Let U be an inner product space over ℂ.
  Suppose U is finite-dimensional.
  Suppose U ≠ {0}.
  Let T be a linear map from U to U.
  Then T is self-adjoint ↔ ∀ v : U, im ⟪T v, v⟫ = 0.
Proof
  First suppose T is self-adjoint
    Let v ∈ U
    By adjoint_diagonal_conjugate,
        ⟪adjoint T v, v⟫ = star ⟪T v, v⟫
      := adjoint_diagonal_conjugate ‹IsFiniteDimensional U› T v
    Hence star ⟪T v, v⟫ = ⟪T v, v⟫
      := by rw [← ‹IsSelfAdjoint T›] at this; exact this.symm
    By conjugate_fixed_iff_imaginary_zero, im ⟪T v, v⟫ = 0, as desired
      := (conjugate_fixed_iff_imaginary_zero _).mp this
  Conversely, suppose ∀ v : U, im ⟪T v, v⟫ = 0
    We claim that ∀ v : U, ⟪(T - adjoint T) v, v⟫ = 0
      Let v ∈ U
      We have im ⟪T v, v⟫ = 0
        := ‹∀ v : U, RCLike.im ⟪T v, v⟫ = 0› v
      By conjugate_fixed_iff_imaginary_zero,
          star ⟪T v, v⟫ = ⟪T v, v⟫
        := (conjugate_fixed_iff_imaginary_zero _).mpr this
      By adjoint_diagonal_conjugate,
          ⟪adjoint T v, v⟫ = ⟪T v, v⟫
        := by rw [adjoint_diagonal_conjugate ‹IsFiniteDimensional U› T v]; exact this
      By operator_difference_value and inner_difference_left,
          ⟪(T - adjoint T) v, v⟫ = 0, as desired
        := by
          rw (transparency := .default) [operator_difference_value, inner_difference_left]
          simp only [id] at this ⊢
          rw (transparency := .default) [this]
          exact (difference_zero (F := ℂ) _ _).mpr rfl
    By 7.13, T - adjoint T = 0
      := (inner_self_eq_zero_iff_complex ‹IsFiniteDimensional U›
        ‹U ≠ {0}› (T - adjoint T)).mp this
    By sub_eq_zero, T is self-adjoint, as desired
      := (sub_eq_zero T (adjoint T)).mp this

Theorem 7.16 selfAdjoint_inner_self_eq_zero (self-adjoint quadratic form characterizes zero)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is self-adjoint.
  Then (∀ v : V, ⟪T v, v⟫ = 0) ↔ T = 0.
Proof
  First suppose ∀ v : V, ⟪T v, v⟫ = 0
    We claim that ∀ u w : V, ⟪T u, w⟫ = 0
      We consider the cases of (RCLike.I : F) = 0
      Case (RCLike.I : F) = 0
        Let u, w ∈ V
        By 7.1, ⟪T w, u⟫ = ⟪w, adjoint T u⟫
          := (adjoint_spec T).1 ‹IsFiniteDimensional V› w u
        Hence ⟪T w, u⟫ = ⟪w, T u⟫
          := by rw [← ‹IsSelfAdjoint T›] at this; exact this
        Then ⟪w, T u⟫ = star ⟪T u, w⟫
          := InnerProductSpace.inner_product_laws.2.2.2.2 w (T u)
        By conjugate_of_real_case, star ⟪T u, w⟫ = ⟪T u, w⟫
          := conjugate_of_real_case ⟪T u, w⟫ ‹(RCLike.I : F) = 0›
        Hence ⟪T w, u⟫ = ⟪T u, w⟫
          := by rw [‹⟪T w, u⟫ = ⟪w, T u⟫›, ‹⟪w, T u⟫ = star ⟪T u, w⟫›, this]
        By quadratic_difference,
            ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫ = 2 ⋅ (⟪T u, w⟫ + ⟪T w, u⟫)
          := quadratic_difference T u w
        Hence ⟪T u, w⟫ = (⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫) / 4
          := by rw [this, ‹⟪T w, u⟫ = ⟪T u, w⟫›]; ring
        Hence ⟪T u, w⟫ = 0, as desired
          := by rw [this, ‹∀ v : V, ⟪T v, v⟫ = 0› (u + w),
            ‹∀ v : V, ⟪T v, v⟫ = 0› (u - w)]; ring
      Case (RCLike.I : F) ≠ 0
        By imaginary_unit_cases, (RCLike.I : F) ⋅ RCLike.I = -1
          := imaginary_unit_cases.resolve_left this
        By imaginary_unit_conjugate, star RCLike.I = -(RCLike.I : F)
          := imaginary_unit_conjugate
        By polarization_zero, ∀ u w : V, ⟪T u, w⟫ = 0, as desired
          := polarization_zero this ‹(RCLike.I : F) ⋅ RCLike.I = -1› ‹∀ v : V, ⟪T v, v⟫ = 0›
    By operator_zero_of_all_inner_zero, T = 0, as desired
      := operator_zero_of_all_inner_zero this
  Conversely, suppose T = 0
    Let v ∈ V
    Then T v = 0
      := by rw [‹T = 0›]; exact map_zero_spec (W := V) v
    By 6.6, ⟪T v, v⟫ = 0, as desired
      := by rw [this]; exact inner_basic.2.1 v

Definition 7.18 IsNormal (normal)
  Let T be a linear map from V to V.
  T is normal iff T ⋅ adjoint T = adjoint T ⋅ T.

Theorem adjoint_difference_rule
  Suppose V is finite-dimensional.
  Let S, T be linear maps from V to V.
  Then adjoint (S - T) = adjoint S - adjoint T.
Proof
  We claim that ∀ v w : V, ⟪(S - T) v, w⟫ = ⟪v, (adjoint S - adjoint T) w⟫
    Let v, w ∈ V
    By 7.1, ⟪S v, w⟫ = ⟪v, adjoint S w⟫
      := (adjoint_spec S).1 ‹IsFiniteDimensional V› v w
    By 7.1, ⟪T v, w⟫ = ⟪v, adjoint T w⟫
      := (adjoint_spec T).1 ‹IsFiniteDimensional V› v w
    By operator_difference_value, inner_difference_left and inner_difference_right,
        ⟪(S - T) v, w⟫ = ⟪v, (adjoint S - adjoint T) w⟫, as desired
      := by rw [operator_difference_value, operator_difference_value,
        inner_difference_left, inner_difference_right, ‹⟪S v, w⟫ = ⟪v, adjoint S w⟫›, this]
  By adjoint_characterization, adjoint (S - T) = adjoint S - adjoint T, as desired
    := adjoint_characterization ‹IsFiniteDimensional V› this

Theorem adjoint_left_equation
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let u, v ∈ V.
  Then ⟪adjoint T u, v⟫ = ⟪u, T v⟫.
Proof
  Then ⟪adjoint T u, v⟫ = star ⟪v, adjoint T u⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 (adjoint T u) v
  By 7.1, ⟪T v, u⟫ = ⟪v, adjoint T u⟫
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› v u
  Then ⟪u, T v⟫ = star ⟪T v, u⟫
    := InnerProductSpace.inner_product_laws.2.2.2.2 u (T v)
  Hence ⟪adjoint T u, v⟫ = ⟪u, T v⟫, as desired
    := by rw [‹⟪adjoint T u, v⟫ = star ⟪v, adjoint T u⟫›,
      ← ‹⟪T v, u⟫ = ⟪v, adjoint T u⟫›, this]

Theorem normal_difference_selfAdjoint
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (adjoint T ⋅ T - T ⋅ adjoint T) is self-adjoint.
Proof
  By adjoint_difference_rule,
      adjoint (adjoint T ⋅ T - T ⋅ adjoint T) =
        adjoint (adjoint T ⋅ T) - adjoint (T ⋅ adjoint T)
    := adjoint_difference_rule ‹IsFiniteDimensional V› _ _
  By adjoint_product_rule,
      adjoint (adjoint T ⋅ T) = adjoint T ⋅ adjoint (adjoint T)
    := adjoint_product_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional V› T (adjoint T)
  By adjoint_product_rule,
      adjoint (T ⋅ adjoint T) = adjoint (adjoint T) ⋅ adjoint T
    := adjoint_product_rule ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional V› (adjoint T) T
  By adjoint_twice_rule,
      adjoint (adjoint T ⋅ T - T ⋅ adjoint T) =
        adjoint T ⋅ T - T ⋅ adjoint T
    := by rw [‹adjoint (adjoint T ⋅ T - T ⋅ adjoint T) =
        adjoint (adjoint T ⋅ T) - adjoint (T ⋅ adjoint T)›,
      ‹adjoint (adjoint T ⋅ T) = adjoint T ⋅ adjoint (adjoint T)›, this,
      adjoint_twice_rule ‹IsFiniteDimensional V› ‹IsFiniteDimensional V› T]
  Hence (adjoint T ⋅ T - T ⋅ adjoint T) is self-adjoint, as desired
    := this.symm

Theorem normal_difference_quadratic
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let v ∈ V.
  Then ⟪(adjoint T ⋅ T - T ⋅ adjoint T) v, v⟫ =
    ‖T v‖ ^ 2 - ‖adjoint T v‖ ^ 2.
Proof
  By adjoint_left_equation, ⟪adjoint T (T v), v⟫ = ⟪T v, T v⟫
    := adjoint_left_equation ‹IsFiniteDimensional V› T (T v) v
  By 7.1, ⟪T (adjoint T v), v⟫ = ⟪adjoint T v, adjoint T v⟫
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› (adjoint T v) v
  By operator_difference_value, inner_difference_left and inner_self_norm_square,
      ⟪(adjoint T ⋅ T - T ⋅ adjoint T) v, v⟫ =
        ‖T v‖ ^ 2 - ‖adjoint T v‖ ^ 2, as desired
    := by rw [operator_difference_value, inner_difference_left, operator_composition_apply, operator_composition_apply,
      ‹⟪adjoint T (T v), v⟫ = ⟪T v, T v⟫›, this, inner_self_norm_square, inner_self_norm_square]

Theorem 7.20 normal_iff_norm_eq (normality is equality of norms)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Then T is normal ↔ ∀ v : V, ‖T v‖ = ‖adjoint T v‖.
Proof
  Define D = adjoint T ⋅ T - T ⋅ adjoint T
  By normal_difference_selfAdjoint, D is self-adjoint
    := normal_difference_selfAdjoint ‹IsFiniteDimensional V› T
  By 7.16, (∀ v : V, ⟪D v, v⟫ = 0) ↔ D = 0
    := selfAdjoint_inner_self_eq_zero (T := D) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› this
  First suppose T is normal
    By sub_eq_zero, D = 0
      := (sub_eq_zero (adjoint T ⋅ T) (T ⋅ adjoint T)).mpr ‹IsNormal T›.symm
    Then ∀ v : V, ⟪D v, v⟫ = 0
      := ‹(∀ v : V, ⟪D v, v⟫ = 0) ↔ D = 0›.mpr this
    Let v ∈ V
    By normal_difference_quadratic, (‖T v‖ : F) ^ 2 - ‖adjoint T v‖ ^ 2 = 0
      := by
        rw [← normal_difference_quadratic ‹IsFiniteDimensional V› T v]
        exact ‹∀ v : V, ⟪D v, v⟫ = 0› v
    By scalar_difference_zero, (‖T v‖ : F) ^ 2 = (‖adjoint T v‖ : F) ^ 2
      := scalar_difference_zero this
    By real_cast_power, ((‖T v‖ ^ 2 : ℝ) : F) = ((‖adjoint T v‖ ^ 2 : ℝ) : F)
      := by rw [real_cast_power, real_cast_power]; exact this
    By real_cast_injective, ‖T v‖ ^ 2 = ‖adjoint T v‖ ^ 2
      := (real_cast_injective _ _).mp this
    By vector_norm_nonnegative, 0 ≤ ‖T v‖
      := vector_norm_nonnegative (T v)
    By vector_norm_nonnegative, 0 ≤ ‖adjoint T v‖
      := vector_norm_nonnegative (adjoint T v)
    Hence ‖T v‖ = ‖adjoint T v‖, as desired
      := by nlinarith [‹‖T v‖ ^ 2 = ‖adjoint T v‖ ^ 2›, ‹0 ≤ ‖T v‖›]
  Conversely, suppose ∀ v : V, ‖T v‖ = ‖adjoint T v‖
    We claim that ∀ v : V, ⟪D v, v⟫ = 0
      Let v ∈ V
      By normal_difference_quadratic, ⟪D v, v⟫ = 0, as desired
        := by rw [normal_difference_quadratic ‹IsFiniteDimensional V› T v,
          ‹∀ v : V, ‖T v‖ = ‖adjoint T v‖› v]; ring
    Then D = 0
      := ‹(∀ v : V, ⟪D v, v⟫ = 0) ↔ D = 0›.mp this
    By sub_eq_zero, adjoint T ⋅ T = T ⋅ adjoint T
      := (sub_eq_zero (adjoint T ⋅ T) (T ⋅ adjoint T)).mp this
    Hence T is normal, as desired
      := this.symm

Theorem adjoint_scalar_rule
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Let a ∈ F.
  Then adjoint (a • T) = star a • adjoint T.
Proof
  By 7.5, adjoint (a • T) = star a • adjoint T, as desired
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V› T).2.1 a

Theorem adjoint_sum_rule
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let S, T be linear maps from V to V.
  Then adjoint (S + T) = adjoint S + adjoint T.
Proof
  By 7.5, adjoint (S + T) = adjoint S + adjoint T, as desired
    := (adjoint_properties (U := V) ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V› T).1 S

Theorem adjoint_shift_rule
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Let a ∈ F.
  Then adjoint (T - a • I) = adjoint T - star a • I.
Proof
  By adjoint_difference_rule, adjoint_scalar_rule and adjoint_identity_rule,
      adjoint (T - a • I (V := V)) = adjoint T - star a • I (V := V), as desired
    := by rw [adjoint_difference_rule ‹IsFiniteDimensional V›,
      adjoint_scalar_rule ‹IsFiniteDimensional V› ‹V ≠ {0}›,
      adjoint_identity_rule ‹IsFiniteDimensional V›]

Theorem double_difference_swap
  Let x, y, z ∈ V.
  Then (x - y) - z = (x - z) - y.
Proof
  Then (x - y) - z = x + (-y + -z)
    := VectorSpace.associativity x (-y) (-z)
  Hence (x - y) - z = (x - z) - y, as desired
    := by rw [this, VectorSpace.commutativity (-y) (-z)]; exact (VectorSpace.associativity x (-z) (-y)).symm

Theorem difference_of_differences
  Let x, y, z, w ∈ V.
  Then (x - y) - (z - w) = ((x - y) - z) + w.
Proof
  By 1.32 and vector_difference_as_sum, -(z - w) = (-1) • (z + (-1) • w)
    := by rw [← neg_one_smul, vector_difference_as_sum, ← neg_one_smul w]
  Then (-1 : F) ⋅ (-1) = 1
    := by ring
  Hence -(z - w) = -z + w
    := by rw [‹-(z - w) = (-1) • (z + (-1) • w)›,
      VectorSpace.distributivity_over_vectors, ← VectorSpace.scalar_associativity,
      this, VectorSpace.multiplicative_identity, neg_one_smul]
  By vector_difference_as_sum, (x - y) - (z - w) = ((x - y) - z) + w, as desired
    := by rw [vector_difference_as_sum]; rw [‹-(z - w) = -z + w›]; exact (VectorSpace.associativity (x + -y) (-z) w).symm

Theorem shifted_product_value
  Let S, T be linear maps from V to V.
  Let a, b ∈ F and v ∈ V.
  Then ((S - a • I (V := V)) ⋅ (T - b • I (V := V))) v =
    ((S (T v) - b • S v) - a • T v) + (a ⋅ b) • v.
Proof
  By operator_difference_value and operator_scalar_value,
      (T - b • I (V := V)) v = T v - b • v
    := by rw [operator_difference_value, operator_scalar_value, map_id_spec]
  By operator_difference_value, inner_map_difference and operator_scalar_value,
      ((S - a • I (V := V)) ⋅ (T - b • I (V := V))) v =
        (S (T v) - b • S v) - a • (T v - b • v)
    := by rw [operator_composition_apply, operator_difference_value, this,
      inner_map_difference, S.homogeneity, operator_scalar_value, map_id_spec]
  By scalar_multiply_difference,
      a • (T v - b • v) = a • T v - (a ⋅ b) • v
    := by rw [scalar_multiply_difference, VectorSpace.scalar_associativity]
  By difference_of_differences,
      ((S - a • I (V := V)) ⋅ (T - b • I (V := V))) v =
        ((S (T v) - b • S v) - a • T v) + (a ⋅ b) • v, as desired
    := by rw [‹((S - a • I (V := V)) ⋅ (T - b • I (V := V))) v =
      (S (T v) - b • S v) - a • (T v - b • v)›, this, difference_of_differences]

Theorem 7.21 normal_properties (range, null space, and eigenvectors of a normal operator)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is normal.
  Then the following hold:
    (a) null T = null (adjoint T);
    (b) range T = range (adjoint T);
    (c) ∀ v : V, ∃! p : V × V,
      p.1 ∈ null T ∧ p.2 ∈ range T ∧ v = p.1 + p.2;
    (d) ∀ a : F, (T - a • I) is normal;
    (e) ∀ v : V, ∀ a : F, T v = a • v ↔ adjoint T v = star a • v.
Proof of (a)
  We claim that ∀ v : V, v ∈ null T ↔ v ∈ null (adjoint T)
    Let v ∈ V
    By 7.20, ‖T v‖ = ‖adjoint T v‖
      := (normal_iff_norm_eq ‹IsFiniteDimensional V›
        ‹V ≠ {0}› T).mp ‹IsNormal T› v
    By 6.9, T v = 0 ↔ adjoint T v = 0
      := by rw [← (norm_basic (T v)).1, ← (norm_basic (adjoint T v)).1, this]
    Hence v ∈ null T ↔ v ∈ null (adjoint T), as desired
      := this
  We claim that ∀ v : V, (v ∈ null T) = (v ∈ null (adjoint T))
    Let v ∈ V
    Then (v ∈ null T) = (v ∈ null (adjoint T)), as desired
      := by rw [‹∀ v : V, v ∈ null T ↔ v ∈ null (adjoint T)› v]
  Then null T = null (adjoint T), as desired
    := Arta.Almanac.Sets.equal_of_membership (fun v ↦ (this v).to_iff)
Proof of (b)
  By adjoint_range_complement, range T = orthogonalComplement (null (adjoint T))
    := adjoint_range_complement ‹IsFiniteDimensional V› T
  By (a), range T = orthogonalComplement (null T)
    := by rw [this, ← ‹null T = null (adjoint T)›]
  By 7.6, range (adjoint T) = orthogonalComplement (null T)
    := (null_range_adjoint ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T).2.1
  Hence range T = range (adjoint T), as desired
    := ‹range T = orthogonalComplement (null T)›.trans this.symm
Proof of (c)
  By 3.13, (null T) is a subspace of V
    := null_subspace T
  By 2.25, (null T) is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› this
  By 7.6, range (adjoint T) = orthogonalComplement (null T)
    := (null_range_adjoint ‹IsFiniteDimensional V›
      ‹V ≠ {0}› ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T).2.1
  By (b), range T = orthogonalComplement (null T)
    := ‹range T = range (adjoint T)›.trans this
  Let v ∈ V
  By orthogonal_sum_decomposition, choose u ∈ null T such that
      ∃ w ∈ orthogonalComplement (null T), v = u + w
    := orthogonal_sum_decomposition ‹Subspace (null T)› ‹IsFiniteDimensional (null T)› v
  Then u ∈ null T
    := ‹u ∈ null T ∧ ∃ w ∈ orthogonalComplement (null T), v = u + w›.1
  Choose w ∈ orthogonalComplement (null T) such that v = u + w
    := ‹u ∈ null T ∧ ∃ w ∈ orthogonalComplement (null T), v = u + w›.2
  Then w ∈ range T
    := by rw [‹range T = orthogonalComplement (null T)›]; exact ‹w ∈ orthogonalComplement (null T) ∧ v = u + w›.1
  Then v = u + w
    := ‹w ∈ orthogonalComplement (null T) ∧ v = u + w›.2
  Take (u, w)
  Then u ∈ null T ∧ w ∈ range T ∧ v = u + w
    := ⟨‹u ∈ null T›, ‹w ∈ range T›, this⟩
  Let q ∈ V × V
    Suppose q.1 ∈ null T ∧ q.2 ∈ range T ∧ v = q.1 + q.2
    Then q.1 ∈ null T
      := ‹q.1 ∈ null T ∧ q.2 ∈ range T ∧ v = q.1 + q.2›.1
    Then q.2 ∈ orthogonalComplement (null T)
      := by rw [← ‹range T = orthogonalComplement (null T)›]; exact ‹q.1 ∈ null T ∧ q.2 ∈ range T ∧ v = q.1 + q.2›.2.1
    Then v = q.1 + q.2
      := ‹q.1 ∈ null T ∧ q.2 ∈ range T ∧ v = q.1 + q.2›.2.2
    Then v - q.1 = q.2
      := by rw [this]; inspection
    Hence v - q.1 ∈ orthogonalComplement (null T)
      := by rw [this]; exact ‹q.2 ∈ orthogonalComplement (null T)›
    Then v - u = w
      := by rw [‹v = u + w›]; inspection
    Hence v - u ∈ orthogonalComplement (null T)
      := by rw [this]; exact ‹w ∈ orthogonalComplement (null T) ∧ v = u + w›.1
    By projection_component_unique, q.1 = u
      := projection_component_unique ‹Subspace (null T)› ‹q.1 ∈ null T›
        ‹v - q.1 ∈ orthogonalComplement (null T)› ‹u ∈ null T› this
    Then q.2 = w
      := by rw [← ‹v - q.1 = q.2›, this, ‹v - u = w›]
    Hence q = (u, w), as desired
      := Prod.ext ‹q.1 = u› this
Proof of (d)
  Let a ∈ F
  By adjoint_shift_rule, adjoint (T - a • I (V := V)) = adjoint T - star a • I (V := V)
    := adjoint_shift_rule ‹IsFiniteDimensional V› ‹V ≠ {0}› T a
  We claim that ∀ v : V,
      ((T - a • I (V := V)) ⋅ (adjoint T - star a • I (V := V))) v =
        ((adjoint T - star a • I (V := V)) ⋅ (T - a • I (V := V))) v
    Let v ∈ V
    Then T (adjoint T v) = adjoint T (T v)
      := by rw [← operator_composition_apply T (adjoint T), ‹IsNormal T›, operator_composition_apply]
    We have a ⋅ star a = star a ⋅ a
      := by ring
    By shifted_product_value and double_difference_swap,
        ((T - a • I (V := V)) ⋅ (adjoint T - star a • I (V := V))) v =
          ((adjoint T - star a • I (V := V)) ⋅ (T - a • I (V := V))) v, as desired
      := by rw [shifted_product_value, shifted_product_value,
        ‹T (adjoint T v) = adjoint T (T v)›, this,
        double_difference_swap (adjoint T (T v)) (star a • T v) (a • adjoint T v)]
  By inner_maps_equal,
      (T - a • I (V := V)) ⋅ (adjoint T - star a • I (V := V)) =
        (adjoint T - star a • I (V := V)) ⋅ (T - a • I (V := V))
    := inner_maps_equal this
  Hence (T - a • I (V := V)) is normal, as desired
    := by unfold IsNormal; rw [‹adjoint (T - a • I) = adjoint T - star a • I›]; exact this
Proof of (e)
  Let v ∈ V
  Let a ∈ F
  By (d), (T - a • I (V := V)) is normal
    := ‹∀ a : F, IsNormal (T - a • I)› a
  By 7.20, ‖(T - a • I (V := V)) v‖ = ‖adjoint (T - a • I (V := V)) v‖
    := (normal_iff_norm_eq ‹IsFiniteDimensional V›
      ‹V ≠ {0}› (T - a • I (V := V))).mp this v
  By adjoint_shift_rule, ‖(T - a • I (V := V)) v‖ = ‖(adjoint T - star a • I (V := V)) v‖
    := by rw [adjoint_shift_rule ‹IsFiniteDimensional V›
      ‹V ≠ {0}› T a] at this; exact this
  Hence ‖(T - a • I (V := V)) v‖ = 0 ↔ ‖(adjoint T - star a • I (V := V)) v‖ = 0
    := by rw [this]
  By 6.9, operator_difference_value, operator_scalar_value and sub_eq_zero,
      T v = a • v ↔ adjoint T v = star a • v, as desired
    := by rw [(norm_basic _).1, (norm_basic _).1, operator_difference_value,
      operator_difference_value, operator_scalar_value, operator_scalar_value, map_id_spec,
      sub_eq_zero, sub_eq_zero] at this; exact this

Theorem 7.22 normal_eigenvectors_orthogonal (orthogonal eigenvectors for normal operators)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is normal.
  Let a, b ∈ F and u, v ∈ V.
  Suppose a ≠ b.
  Suppose u is an eigenvector of T with eigenvalue a.
  Suppose v is an eigenvector of T with eigenvalue b.
  Then ⟪u, v⟫ = 0.
Proof
  Then T u = a • u
    := ‹eigenvector u T a›.2
  Then T v = b • v
    := ‹eigenvector v T b›.2
  By 7.21, adjoint T v = star b • v
    := by
      rw [← (normal_properties ‹IsFiniteDimensional V›
        ‹V ≠ {0}› ‹IsNormal T›).2.2.2.2 v b]
      exact this
  Then ⟪a • u, v⟫ = a ⋅ ⟪u, v⟫
    := InnerProductSpace.inner_product_laws.2.2.2.1 a u v
  By 6.6 and conjugate_involution, ⟪u, star b • v⟫ = b ⋅ ⟪u, v⟫
    := by rw [inner_basic.2.2.2.2 (star b) u v, conjugate_involution]
  By 7.1, ⟪T u, v⟫ = ⟪u, adjoint T v⟫
    := (adjoint_spec T).1 ‹IsFiniteDimensional V› u v
  Hence a ⋅ ⟪u, v⟫ = b ⋅ ⟪u, v⟫
    := by rw [‹T u = a • u›, ‹adjoint T v = star b • v›,
      ‹⟪a • u, v⟫ = a ⋅ ⟪u, v⟫›, ‹⟪u, star b • v⟫ = b ⋅ ⟪u, v⟫›] at this; exact this
  We have (a - b) ⋅ ⟪u, v⟫ = a ⋅ ⟪u, v⟫ - b ⋅ ⟪u, v⟫
    := by ring
  Hence (a - b) ⋅ ⟪u, v⟫ = 0
    := by rw [this, ‹a ⋅ ⟪u, v⟫ = b ⋅ ⟪u, v⟫›]; ring
  We claim that a - b ≠ 0
    Suppose for a contradiction that a - b = 0
    By scalar_difference_zero, a = b, a contradiction
      := scalar_difference_zero this
  By product_zero, a - b = 0 ∨ ⟪u, v⟫ = 0
    := (product_zero _ _).mp ‹(a - b) ⋅ ⟪u, v⟫ = 0›
  Then ⟪u, v⟫ = 0, as desired
    := this.resolve_left ‹a - b ≠ 0›

Theorem linear_combination_difference
  Let a, b, c, d ∈ F and x, y ∈ V.
  Then (a • x + b • y) - (c • x + d • y) = (a - c) • x + (b - d) • y.
Proof
  By 1.32, -(c • x + d • y) = (-1) • (c • x + d • y)
    := (neg_one_smul (c • x + d • y)).symm
  Then (-1) ⋅ c = -c
    := by ring
  Then (-1) ⋅ d = -d
    := by ring
  Then (-1) ⋅ c = -c ∧ (-1) ⋅ d = -d
    := ⟨‹(-1) ⋅ c = -c›, this⟩
  Hence -(c • x + d • y) = (-c) • x + (-d) • y
    := by rw [‹-(c • x + d • y) = (-1) • (c • x + d • y)›,
      VectorSpace.distributivity_over_vectors, ← VectorSpace.scalar_associativity,
      ← VectorSpace.scalar_associativity, this.1, this.2]
  By vector_difference_as_sum, (a • x + b • y) - (c • x + d • y) =
      (a • x + (-c) • x) + (b • y + (-d) • y)
    := by rw [vector_difference_as_sum]; rw [this]; inspection
  We have a + -c = a - c
    := by ring
  We have b + -d = b - d
    := by ring
  Hence (a • x + b • y) - (c • x + d • y) = (a - c) • x + (b - d) • y, as desired
    := by rw [‹(a • x + b • y) - (c • x + d • y) =
      (a • x + (-c) • x) + (b • y + (-d) • y)›,
      ← VectorSpace.distributivity_over_scalars, ← VectorSpace.distributivity_over_scalars,
      ‹a + -c = a - c›, this]

Theorem linear_combination_product
  Let S, T be linear maps from V to V.
  Let a, b, c, d ∈ F and v ∈ V.
  Then ((a • S + b • T) ⋅ (c • S + d • T)) v =
    ((a ⋅ c) • S (S v) + (a ⋅ d) • S (T v)) +
      ((b ⋅ c) • T (S v) + (b ⋅ d) • T (T v)).
Proof
  By operator_sum_value and operator_scalar_value,
      ((a • S + b • T) ⋅ (c • S + d • T)) v =
      a • S (c • S v + d • T v) + b • T (c • S v + d • T v)
    := by simp only [operator_composition_apply, operator_sum_value (F := F), operator_scalar_value (F := F)]
  Hence ((a • S + b • T) ⋅ (c • S + d • T)) v =
      ((a ⋅ c) • S (S v) + (a ⋅ d) • S (T v)) +
        ((b ⋅ c) • T (S v) + (b ⋅ d) • T (T v)), as desired
    := by rw [this, S.additivity, T.additivity, S.homogeneity, S.homogeneity,
      T.homogeneity, T.homogeneity, VectorSpace.distributivity_over_vectors,
      VectorSpace.distributivity_over_vectors, ← VectorSpace.scalar_associativity,
      ← VectorSpace.scalar_associativity, ← VectorSpace.scalar_associativity,
      ← VectorSpace.scalar_associativity]

Theorem linear_combination_commutator
  Let S, T be linear maps from V to V.
  Let a, b, c, d ∈ F.
  Then (a • S + b • T) ⋅ (c • S + d • T) -
      (c • S + d • T) ⋅ (a • S + b • T) =
    (a ⋅ d - b ⋅ c) • (S ⋅ T - T ⋅ S).
Proof
  We claim that ∀ v : V,
      ((a • S + b • T) ⋅ (c • S + d • T) -
        (c • S + d • T) ⋅ (a • S + b • T)) v =
      ((a ⋅ d - b ⋅ c) • (S ⋅ T - T ⋅ S)) v
    Let v ∈ V
    Define x = (a ⋅ c) • S (S v)
    Define y = (b ⋅ d) • T (T v)
    By linear_combination_product,
        ((a • S + b • T) ⋅ (c • S + d • T)) v =
          (x + y) + ((a ⋅ d) • S (T v) + (b ⋅ c) • T (S v))
      := by rw [linear_combination_product]; inspection
    We have c ⋅ a = a ⋅ c
      := by ring
    We have d ⋅ b = b ⋅ d
      := by ring
    Then c ⋅ a = a ⋅ c ∧ d ⋅ b = b ⋅ d
      := ⟨‹c ⋅ a = a ⋅ c›, this⟩
    By linear_combination_product,
        ((c • S + d • T) ⋅ (a • S + b • T)) v =
          (x + y) + ((c ⋅ b) • S (T v) + (d ⋅ a) • T (S v))
      := by rw [linear_combination_product, this.1, this.2]; inspection
    By operator_difference_value,
        ((a • S + b • T) ⋅ (c • S + d • T) -
          (c • S + d • T) ⋅ (a • S + b • T)) v =
        ((a ⋅ d) • S (T v) + (b ⋅ c) • T (S v)) -
          ((c ⋅ b) • S (T v) + (d ⋅ a) • T (S v))
      := by rw [operator_difference_value,
        ‹((a • S + b • T) ⋅ (c • S + d • T)) v =
          (x + y) + ((a ⋅ d) • S (T v) + (b ⋅ c) • T (S v))›, this]; inspection
    By linear_combination_difference,
        ((a • S + b • T) ⋅ (c • S + d • T) -
          (c • S + d • T) ⋅ (a • S + b • T)) v =
        (a ⋅ d - c ⋅ b) • S (T v) + (b ⋅ c - d ⋅ a) • T (S v)
      := by rw [‹((a • S + b • T) ⋅ (c • S + d • T) -
        (c • S + d • T) ⋅ (a • S + b • T)) v =
        ((a ⋅ d) • S (T v) + (b ⋅ c) • T (S v)) -
          ((c ⋅ b) • S (T v) + (d ⋅ a) • T (S v))›, linear_combination_difference]
    We have a ⋅ d - c ⋅ b = a ⋅ d - b ⋅ c
      := by ring
    We have b ⋅ c - d ⋅ a = -(a ⋅ d - b ⋅ c)
      := by ring
    Then a ⋅ d - c ⋅ b = a ⋅ d - b ⋅ c ∧ b ⋅ c - d ⋅ a = -(a ⋅ d - b ⋅ c)
      := ⟨‹a ⋅ d - c ⋅ b = a ⋅ d - b ⋅ c›, this⟩
    We have -(a ⋅ d - b ⋅ c) = (-1) ⋅ (a ⋅ d - b ⋅ c)
      := by ring
    By 1.32, (-(a ⋅ d - b ⋅ c)) • T (S v) = -((a ⋅ d - b ⋅ c) • T (S v))
      := by rw [this, VectorSpace.scalar_associativity, neg_one_smul]
    By scalar_multiply_difference, operator_scalar_value and operator_difference_value,
        ((a • S + b • T) ⋅ (c • S + d • T) -
          (c • S + d • T) ⋅ (a • S + b • T)) v =
        ((a ⋅ d - b ⋅ c) • (S ⋅ T - T ⋅ S)) v, as desired
      := by rw [‹((a • S + b • T) ⋅ (c • S + d • T) -
        (c • S + d • T) ⋅ (a • S + b • T)) v =
        (a ⋅ d - c ⋅ b) • S (T v) + (b ⋅ c - d ⋅ a) • T (S v)›,
        ‹a ⋅ d - c ⋅ b = a ⋅ d - b ⋅ c ∧ b ⋅ c - d ⋅ a = -(a ⋅ d - b ⋅ c)›.1,
        ‹a ⋅ d - c ⋅ b = a ⋅ d - b ⋅ c ∧ b ⋅ c - d ⋅ a = -(a ⋅ d - b ⋅ c)›.2,
        this, operator_scalar_value, operator_difference_value, operator_composition_apply, operator_composition_apply,
        scalar_multiply_difference]; exact rfl
  By inner_maps_equal,
      (a • S + b • T) ⋅ (c • S + d • T) -
        (c • S + d • T) ⋅ (a • S + b • T) =
      (a ⋅ d - b ⋅ c) • (S ⋅ T - T ⋅ S), as desired
    := inner_maps_equal this

Theorem linear_combination_sum
  Let a, b, c, d ∈ F and x, y ∈ V.
  Then (a • x + b • y) + (c • x + d • y) = (a + c) • x + (b + d) • y.
Proof
  Then (a • x + b • y) + (c • x + d • y) = (a • x + c • x) + (b • y + d • y)
    := by inspection
  Hence (a • x + b • y) + (c • x + d • y) = (a + c) • x + (b + d) • y, as desired
    := by rw [this, ← VectorSpace.distributivity_over_scalars, ← VectorSpace.distributivity_over_scalars]

Theorem operator_combination_scale
  Let S, T be linear maps from V to V.
  Let a, b, c ∈ F.
  Then a • (b • S + c • T) = (a ⋅ b) • S + (a ⋅ c) • T.
Proof
  Then a • (b • S + c • T) = (a ⋅ b) • S + (a ⋅ c) • T, as desired
    := by rw [VectorSpace.distributivity_over_vectors, ← VectorSpace.scalar_associativity,
      ← VectorSpace.scalar_associativity]

Theorem vector_add_exchange
  Let X be a vector space over F.
  Let x, y, z, w ∈ X.
  Then (x + y) + (z + w) = (x + z) + (y + w).
Proof
  Then (x + y) + (z + w) = x + (y + (z + w))
    := VectorSpace.associativity x y (z + w)
  Then y + (z + w) = (y + z) + w
    := (VectorSpace.associativity y z w).symm
  Then y + z = z + y
    := VectorSpace.commutativity y z
  Then (z + y) + w = z + (y + w)
    := VectorSpace.associativity z y w
  Hence (x + y) + (z + w) = (x + z) + (y + w), as desired
    := by rw [‹(x + y) + (z + w) = x + (y + (z + w))›,
      ‹y + (z + w) = (y + z) + w›, ‹y + z = z + y›, this]; exact (VectorSpace.associativity x z (y + w)).symm

Theorem operator_combination_combine
  Let S, T be linear maps from V to V.
  Let a, b, c, d, e, f ∈ F.
  Then a • (b • S + c • T) + d • (e • S + f • T) =
    (a ⋅ b + d ⋅ e) • S + (a ⋅ c + d ⋅ f) • T.
Proof
  By operator_combination_scale and vector_add_exchange,
      a • (b • S + c • T) + d • (e • S + f • T) =
        ((a ⋅ b) • S + (d ⋅ e) • S) + ((a ⋅ c) • T + (d ⋅ f) • T)
    := by rw [operator_combination_scale, operator_combination_scale]; exact vector_add_exchange (F := F) ((a ⋅ b) • S) ((a ⋅ c) • T) ((d ⋅ e) • S) ((d ⋅ f) • T)
  Hence a • (b • S + c • T) + d • (e • S + f • T) =
      (a ⋅ b + d ⋅ e) • S + (a ⋅ c + d ⋅ f) • T, as desired
    := by rw [this, ← VectorSpace.distributivity_over_scalars,
      ← VectorSpace.distributivity_over_scalars]

open Complex renaming I → i

Theorem 7.23 normal_iff_commuting_parts (normality is commutation of real and imaginary parts)
  Let U be an inner product space over ℂ.
  Suppose U is finite-dimensional.
  Suppose U ≠ {0}.
  Let T be a linear map from U to U.
  Then T is normal ↔ ∃ A B : LinearMap (F := ℂ) U U,
    A is self-adjoint ∧ B is self-adjoint ∧ A ⋅ B = B ⋅ A ∧
      T = A + i • B.
Proof
  First suppose T is normal
    Define h = (1 / 2 : ℂ)
    Define q = -i / 2
    Define A = h • T + h • adjoint T
    Define B = q • T + (-q) • adjoint T
    By complex_parts_scalars, star h = h ∧ star q = -q ∧ i ⋅ q = h
      := complex_parts_scalars
    By adjoint_twice_rule, adjoint (adjoint T) = T
      := adjoint_twice_rule ‹IsFiniteDimensional U›
        ‹IsFiniteDimensional U› T
    By adjoint_sum_rule and adjoint_scalar_rule, adjoint A = h • adjoint T + h • T
      := by rw (transparency := .default) [adjoint_sum_rule ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        adjoint_scalar_rule (F := ℂ) ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        adjoint_scalar_rule (F := ℂ) ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        this, ‹star h = h ∧ star q = -q ∧ Complex.I ⋅ q = h›.1]; exact rfl
    Hence A is self-adjoint
      := by rw [IsSelfAdjoint, this]; exact VectorSpace.commutativity (F := ℂ) (h • T) (h • adjoint T)
    By conjugate_negative, star (-q) = q
      := by rw [conjugate_negative, ‹star h = h ∧ star q = -q ∧ Complex.I ⋅ q = h›.2.1]; ring
    By adjoint_sum_rule and adjoint_scalar_rule, adjoint B = (-q) • adjoint T + q • T
      := by rw (transparency := .default) [adjoint_sum_rule ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        adjoint_scalar_rule (F := ℂ) ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        adjoint_scalar_rule (F := ℂ) ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        ‹adjoint (adjoint T) = T›, ‹star h = h ∧ star q = -q ∧ Complex.I ⋅ q = h›.2.1, this]; exact rfl
    Hence B is self-adjoint
      := by rw [IsSelfAdjoint, this]; exact VectorSpace.commutativity (F := ℂ) (q • T) ((-q) • adjoint T)
    We claim that ∀ v : U, (A + i • B) v = T v
      Let v ∈ U
      By operator_sum_value and operator_scalar_value, (A + i • B) v =
          (h • T v + h • adjoint T v) +
            ((i ⋅ q) • T v + (i ⋅ (-q)) • adjoint T v)
        := by
          simp only [A, B]
          rw (transparency := .default) [operator_sum_value (F := ℂ), operator_sum_value (F := ℂ),
            operator_scalar_value (F := ℂ), operator_scalar_value (F := ℂ),
            operator_scalar_value (F := ℂ), operator_sum_value (F := ℂ),
            operator_scalar_value (F := ℂ), operator_scalar_value (F := ℂ),
            VectorSpace.distributivity_over_vectors (F := ℂ),
            ← VectorSpace.scalar_associativity (F := ℂ),
            ← VectorSpace.scalar_associativity (F := ℂ)]
      We have i ⋅ (-q) = -(i ⋅ q)
        := by ring
      Hence i ⋅ (-q) = -h
        := by rw [this, ‹star h = h ∧ star q = -q ∧ Complex.I ⋅ q = h›.2.2]
      We have h + h = 1
        := by unfold h; ring
      We have h + -h = 0
        := by ring
      Then h + h = 1 ∧ h + -h = 0
        := ⟨‹h + h = 1›, this⟩
      By linear_combination_sum and 1.30, (A + i • B) v = T v, as desired
        := by rw [‹(A + Complex.I • B) v =
          (h • T v + h • adjoint T v) +
            ((Complex.I ⋅ q) • T v + (Complex.I ⋅ (-q)) • adjoint T v)›,
          ‹star h = h ∧ star q = -q ∧ Complex.I ⋅ q = h›.2.2,
          ‹Complex.I ⋅ (-q) = -h›, linear_combination_sum (F := ℂ), this.1, this.2,
          VectorSpace.multiplicative_identity (F := ℂ), zero_smul (F := ℂ), VectorSpace.additive_identity]
    By inner_maps_equal, T = A + i • B
      := (inner_maps_equal this).symm
    By linear_combination_commutator,
        A ⋅ B - B ⋅ A =
          (h ⋅ (-q) - h ⋅ q) • (T ⋅ adjoint T - adjoint T ⋅ T)
      := linear_combination_commutator T (adjoint T) h h q (-q)
    By sub_eq_zero, T ⋅ adjoint T - adjoint T ⋅ T = 0
      := (sub_eq_zero _ _).mpr ‹IsNormal T›
    By 1.31, A ⋅ B - B ⋅ A = 0
      := by rw [‹A ⋅ B - B ⋅ A =
        (h ⋅ (-q) - h ⋅ q) • (T ⋅ adjoint T - adjoint T ⋅ T)›, this, smul_zero (F := ℂ)]
    By sub_eq_zero, A ⋅ B = B ⋅ A
      := (sub_eq_zero _ _).mp this
    Thus ∃ A B : LinearMap (F := ℂ) U U,
        A is self-adjoint ∧ B is self-adjoint ∧ A ⋅ B = B ⋅ A ∧ T = A + i • B, as desired
      := ⟨A, B, ‹IsSelfAdjoint A›, ‹IsSelfAdjoint B›, this, ‹T = A + Complex.I • B›⟩
  Conversely, suppose ∃ A B : LinearMap (F := ℂ) U U,
      A is self-adjoint ∧ B is self-adjoint ∧ A ⋅ B = B ⋅ A ∧ T = A + i • B
    Choose A, B ∈ LinearMap (F := ℂ) U U such that
        A is self-adjoint ∧ B is self-adjoint ∧ A ⋅ B = B ⋅ A ∧ T = A + i • B
      := ‹∃ A B : LinearMap (F := ℂ) U U,
        IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ⋅ B = B ⋅ A ∧ T = A + Complex.I • B›
    Then A is self-adjoint
      := ‹IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ⋅ B = B ⋅ A ∧ T = A + Complex.I • B›.1
    Then B is self-adjoint
      := ‹IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ⋅ B = B ⋅ A ∧ T = A + Complex.I • B›.2.1
    Then A ⋅ B = B ⋅ A
      := ‹IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ⋅ B = B ⋅ A ∧ T = A + Complex.I • B›.2.2.1
    Then T = A + i • B
      := ‹IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A ⋅ B = B ⋅ A ∧ T = A + Complex.I • B›.2.2.2
    By imaginary_unit_conjugate, star i = -i
      := imaginary_unit_conjugate (F := ℂ)
    By adjoint_sum_rule and adjoint_scalar_rule, adjoint T = A + (-i) • B
      := by rw (transparency := .default) [‹T = A + Complex.I • B›,
        adjoint_sum_rule ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        adjoint_scalar_rule (F := ℂ) ‹IsFiniteDimensional U› ‹U ≠ {0}›,
        ← ‹IsSelfAdjoint A›, ← ‹IsSelfAdjoint B›, this]; exact rfl
    Define h = (1 / 2 : ℂ)
    Define q = -i / 2
    By complex_parts_scalars, i ⋅ q = h
      := complex_parts_scalars.2.2
    We have T = (1 : ℂ) • A + i • B
      := by rw [VectorSpace.multiplicative_identity (F := ℂ)]; exact ‹T = A + Complex.I • B›
    Then adjoint T = (1 : ℂ) • A + (-i) • B
      := by rw [VectorSpace.multiplicative_identity (F := ℂ)]; exact ‹adjoint T = A + (-Complex.I) • B›
    We have h ⋅ 1 + h ⋅ 1 = 1
      := by unfold h; ring
    We have h ⋅ i + h ⋅ (-i) = 0
      := by ring
    By operator_combination_combine and 1.30, h • T + h • adjoint T = A
      := by rw (transparency := .default) [‹adjoint T = 1 • A + (-Complex.I) • B›,
        ‹T = 1 • A + Complex.I • B›, operator_combination_combine (F := ℂ),
        ‹h ⋅ 1 + h ⋅ 1 = 1›, this, VectorSpace.multiplicative_identity (F := ℂ),
        zero_smul (F := ℂ), VectorSpace.additive_identity]
    We have q ⋅ 1 + (-q) ⋅ 1 = 0
      := by ring
    We have q ⋅ i + (-q) ⋅ (-i) = 2 ⋅ (i ⋅ q)
      := by ring
    Hence q ⋅ i + (-q) ⋅ (-i) = 1
      := by rw [this, ‹Complex.I ⋅ q = h›]; unfold h; ring
    By operator_combination_combine and 1.30, q • T + (-q) • adjoint T = B
      := by rw (transparency := .default) [‹adjoint T = 1 • A + (-Complex.I) • B›,
        ‹T = 1 • A + Complex.I • B›, operator_combination_combine (F := ℂ),
        ‹q ⋅ 1 + (-q) ⋅ 1 = 0›, this, zero_smul (F := ℂ),
        VectorSpace.multiplicative_identity (F := ℂ), VectorSpace.commutativity (F := ℂ) 0 B,
        VectorSpace.additive_identity (F := ℂ) B]
    By linear_combination_commutator,
        A ⋅ B - B ⋅ A =
          (h ⋅ (-q) - h ⋅ q) • (T ⋅ adjoint T - adjoint T ⋅ T)
      := by rw [← ‹h • T + h • adjoint T = A›, ← ‹q • T + (-q) • adjoint T = B›]; exact linear_combination_commutator T (adjoint T) h h q (-q)
    We have h ⋅ (-q) - h ⋅ q = -q
      := by unfold h; ring
    Hence A ⋅ B - B ⋅ A = (-q) • (T ⋅ adjoint T - adjoint T ⋅ T)
      := by rw [‹A ⋅ B - B ⋅ A =
        (h ⋅ (-q) - h ⋅ q) • (T ⋅ adjoint T - adjoint T ⋅ T)›, this]
    By sub_eq_zero, A ⋅ B - B ⋅ A = 0
      := (sub_eq_zero _ _).mpr ‹A ⋅ B = B ⋅ A›
    Hence (-q) • (T ⋅ adjoint T - adjoint T ⋅ T) = 0
      := ‹A ⋅ B - B ⋅ A = (-q) • (T ⋅ adjoint T - adjoint T ⋅ T)›.symm.trans this
    We have (-2 ⋅ i) ⋅ (-q) = 2 ⋅ (i ⋅ q)
      := by ring
    Hence (-2 ⋅ i) ⋅ (-q) = 1
      := by rw [this, ‹Complex.I ⋅ q = h›]; unfold h; ring
    By 1.31, T ⋅ adjoint T - adjoint T ⋅ T = 0
      := by rw (transparency := .default) [← VectorSpace.multiplicative_identity (F := ℂ)
        (T ⋅ adjoint T - adjoint T ⋅ T), ← this,
        VectorSpace.scalar_associativity (F := ℂ),
        ‹(-q) • (T ⋅ adjoint T - adjoint T ⋅ T) = 0›, smul_zero (F := ℂ)]
    By sub_eq_zero, T is normal, as desired
      := (sub_eq_zero _ _).mp this

end Corpus.Axler
