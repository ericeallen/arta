import Corpus.Axler.Ch9B
import Corpus.Axler.Ch8D
import Corpus.Axler.Ch7F

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.Sets
open scoped BigOperators Classical Arta.Almanac.Degrees

open Arta.Almanac.Identifications

open Arta.Almanac.PolynomialFunctions (complex_polynomials_equal_on_reals finite_polynomial_sum linear_factors_coefficients
  polynomial_at_zero represented_polynomial_coefficient)

open scoped Arta.Almanac.PolynomialFunctions

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.
-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂".
Throughout, we think of ℝ as a subfield of ℂ.
-- LADR 1.6, line 731: "𝐅 stands for either 𝐑 or 𝐂", together with 1.1.
Throughout, we think of ℝ as a subfield of F.
-- LADR 2.11, lines 1952 and 1955: "degree −∞" and "−∞ < 𝑚".
Throughout, we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}.
Throughout, let V be a vector space over F.

Theorem one_basis_representation
  Let U ⊆ V and e : Fin 1 → V.
  Suppose e is a basis of U.
  Let v ∈ U.
  Then ∃ a : F, v = a • e 0.
Proof
  We have v ∈ span e
    := by rw [‹IsBasis e U›.2]; exact ‹v ∈ U›
  Choose a ∈ Fin 1 → F such that v = ∑ k, a k • e k
    := this
  Take a 0
  Then v = a 0 • e 0, as desired using Arta.Almanac.FiniteSums.sum_one
    := by rw [‹v = ∑ k, a k • e k›]; exact Arta.Almanac.FiniteSums.sum_one _

Theorem one_basis_scalar_unique
  Let U ⊆ V and e : Fin 1 → V.
  Suppose e is a basis of U.
  Let a, b ∈ F.
  Suppose a • e 0 = b • e 0.
  Then a = b.
Proof
  By scalar_sub_smul and sub_eq_zero, (a - b) • e 0 = 0
    := by rw [scalar_sub_smul a b (e 0)]; exact (sub_eq_zero _ _).mpr ‹a • e 0 = b • e 0›
  We have (∑ k : Fin 1, (a - b) • e k) = 0 using Arta.Almanac.FiniteSums.sum_one
    := by rw [Arta.Almanac.FiniteSums.sum_one]; exact this
  Hence a - b = 0
    := ‹IsBasis e U›.1 (fun _ ↦ a - b) this 0
  We have a = (a - b) + b
    := by ring
  Hence a = b, as desired
    := by rw [this, ‹a - b = 0›]; ring

Theorem homogeneous_on_a_line
  Let U ⊆ V.
  Suppose dim U = 1.
  Let g : V → V.
  Suppose ∀ v ∈ U, g v ∈ U.
  Suppose ∀ a : F, ∀ v : V, g (a • v) = a • g v.
  Then ∃! d : F, ∀ v ∈ U, g v = d • v.
Proof
  By 2.35, ((U is finite-dimensional) ∧ ∃ e : Fin 1 → V, e is a basis of U) ∨
      (¬ (U is finite-dimensional) ∧ 1 = 0)
    := by rw [← ‹dim U = 1›]; exact dim_spec U
  We have ∃ e : Fin 1 → V, e is a basis of U
    := by inspection
  Choose e ∈ Fin 1 → V such that e is a basis of U
    := this
  By basis_vectors_mem, e 0 ∈ U
    := basis_vectors_mem ‹IsBasis e U› 0
  We have g (e 0) ∈ U
    := ‹∀ v ∈ U, g v ∈ U› (e 0) this
  Choose d ∈ F such that g (e 0) = d • e 0 using one_basis_representation
    := one_basis_representation (v := g (e 0)) ‹IsBasis e U› this
  Take d
  Let v ∈ U
    Choose a ∈ F such that v = a • e 0 using one_basis_representation
      := one_basis_representation ‹IsBasis e U› ‹v ∈ U›
    We have g v = a • g (e 0)
      := by rw [‹v = a • e 0›]; exact ‹∀ a : F, ∀ v : V, g (a • v) = a • g v› a (e 0)
    Hence g v = d • v, as desired
      := by rw [this, ‹g (e 0) = d • e 0›, ‹v = a • e 0›,
        ← VectorSpace.scalar_associativity, ← VectorSpace.scalar_associativity,
        ScalarField.multiplicative_commutativity a d]
  Let c ∈ F
    Suppose ∀ v ∈ U, g v = c • v
    We have c • e 0 = d • e 0
      := by rw [← ‹∀ v ∈ U, g v = c • v› (e 0) ‹e 0 ∈ U›]; exact ‹g (e 0) = d • e 0›
    By one_basis_scalar_unique, c = d, as desired
      := one_basis_scalar_unique (a := c) (b := d) ‹IsBasis e U› this

Theorem multilinear_form_ext
  Let m ∈ ℕ and α, β ∈ MultilinearForm (V := V) m.
  Suppose ∀ v : Fin m → V, α v = β v.
  Then α = β.
Proof
  We have α.toFun = β.toFun
    := funext ‹∀ v : Fin m → V, α v = β v›
  Then α = β, as desired
    := (MultilinearForm.mk.injEq α.toFun α.additivity_in_each_slot α.homogeneity_in_each_slot
      β.toFun β.additivity_in_each_slot β.homogeneity_in_each_slot).mpr this

Theorem multilinear_pullback
  Let W be a vector space over F.
  Let m ∈ ℕ and α ∈ MultilinearForm (V := W) m.
  Let T be a linear map from V to W.
  Then ∃ β : MultilinearForm m,
    ∀ v : Fin m → V, β v = α (fun k ↦ T (v k)).
Proof
  Define f = fun v : Fin m → V ↦ α (fun k ↦ T (v k))
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
      α (fun j ↦ T (Function.update u k (v + w) j)) =
        α (fun j ↦ T (Function.update u k v j)) + α (fun j ↦ T (Function.update u k w j)), and call this pullbackAdditivity
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let v, w ∈ V
    By Arta.Almanac.Functions.composition_update, (LinearMap.additivity T), and (MultilinearForm.additivity_in_each_slot α),
        α (fun j ↦ T (Function.update u k (v + w) j)) = α (fun j ↦ T (Function.update u k v j)) + α (fun j ↦ T (Function.update u k w j))
      := by rw [Arta.Almanac.Functions.composition_update T u k (v + w), LinearMap.additivity T,
        MultilinearForm.additivity_in_each_slot α, Arta.Almanac.Functions.composition_update T u k v,
        Arta.Almanac.Functions.composition_update T u k w]
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ a : F, ∀ v : V,
      α (fun j ↦ T (Function.update u k (a • v) j)) =
        a ⋅ α (fun j ↦ T (Function.update u k v j)), and call this pullbackHomogeneity
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let a ∈ F
    Let v ∈ V
    By Arta.Almanac.Functions.composition_update, (LinearMap.homogeneity T), and (MultilinearForm.homogeneity_in_each_slot α),
        α (fun j ↦ T (Function.update u k (a • v) j)) = a ⋅ α (fun j ↦ T (Function.update u k v j))
      := by rw [Arta.Almanac.Functions.composition_update T u k (a • v), LinearMap.homogeneity T,
        MultilinearForm.homogeneity_in_each_slot α, Arta.Almanac.Functions.composition_update T u k v]
  Choose β ∈ MultilinearForm (V := V) m such that
      ∀ v : Fin m → V, β v = f v using pullbackAdditivity and pullbackHomogeneity
    := ⟨⟨f, pullbackAdditivity, pullbackHomogeneity⟩, fun _ ↦ rfl⟩
  Take β
  Then ∀ v : Fin m → V, β v = f v, as desired
    := ‹∀ v : Fin m → V, β v = f v›

Definition 9.40 alternatingPullback (composition of a multilinear form and an operator)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  Let T be a linear map from V to V.
  Define alternatingPullback α T to be the unique β ∈ MultilinearForm (V := V) m such that
    ∀ v : Fin m → V, β v = α (fun k ↦ T (v k)).
Proof of existence and uniqueness
  Define f = fun v : Fin m → V ↦ α (fun k ↦ T (v k))
  Choose β ∈ MultilinearForm (V := V) m such that
      ∀ v : Fin m → V, β v = f v using multilinear_pullback
    := multilinear_pullback α T
  Take β
  Then ∀ v : Fin m → V, β v = f v, as desired
    := ‹∀ v : Fin m → V, β v = f v›
  Let γ ∈ MultilinearForm (V := V) m
    Suppose ∀ v : Fin m → V, γ v = f v
    We claim that ∀ v : Fin m → V, γ v = β v
      Let v ∈ Fin m → V
      Then γ v = β v
        := by rw [‹∀ v : Fin m → V, γ v = f v›, ‹∀ v : Fin m → V, β v = f v›]
    By multilinear_form_ext, γ = β, as desired
      := multilinear_form_ext this

Theorem alternatingPullback_alternating (9.40 pullback is alternating)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  Let T be a linear map from V to V.
  Suppose 0 < m.
  Suppose α is an alternating multilinear form.
  Then (alternatingPullback α T) is an alternating multilinear form.
Proof
  By definition, it suffices to show that ∀ v : Fin m → V,
    (∃ j k : Fin m, j ≠ k ∧ v j = v k) → alternatingPullback α T v = 0
  Let v ∈ Fin m → V
  Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
  Choose j, k ∈ Fin m such that j ≠ k ∧ v j = v k
    := this
  We have T (v j) = T (v k)
    := congrArg T ‹j ≠ k ∧ v j = v k›.2
  We have α (fun k ↦ T (v k)) = 0
    := ‹α is an alternating multilinear form› _ ⟨j, k, ‹j ≠ k ∧ v j = v k›.1, this⟩
  By 9.40, alternatingPullback α T v = 0, as desired
    := by rw [alternatingPullback_spec α T v]; exact this

Theorem alternatingPullback_smul
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  Let T be a linear map from V to V.
  Let a ∈ F.
  Then alternatingPullback (a • α) T = a • alternatingPullback α T.
Proof
  We claim that ∀ v : Fin m → V, alternatingPullback (a • α) T v = (a • alternatingPullback α T) v
    Let v ∈ Fin m → V
    By alternatingPullback_spec and multilinear_smul_apply, alternatingPullback (a • α) T v = (a • alternatingPullback α T) v
      := by rw [alternatingPullback_spec, multilinear_smul_apply, multilinear_smul_apply,
        alternatingPullback_spec]
  By multilinear_form_ext, alternatingPullback (a • α) T = a • alternatingPullback α T, as desired
    := multilinear_form_ext this

Theorem finite_dimension_positive
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Then 0 < dim V.
Proof
  Suppose not
  We have dim V = 0
    := by omega
  By 2.35, ((V is finite-dimensional) ∧
      ∃ e : Fin (dim V) → V, e is a basis of V) ∨
      (¬ (V is finite-dimensional) ∧ dim V = 0)
    := dim_spec V
  We claim that ¬ (¬ (V is finite-dimensional) ∧ dim V = 0)
    Suppose ¬ (V is finite-dimensional) ∧ dim V = 0
    This is a contradiction
  We have ∃ e : Fin (dim V) → V, e is a basis of V
    := (Or.resolve_right
      ‹(IsFiniteDimensional V ∧
        ∃ e : Fin (dim V) → V, IsBasis e V) ∨
        (¬ IsFiniteDimensional V ∧ dim V = 0)› this).2
  Choose e ∈ Fin 0 → V such that e is a basis of V
    := by rw [‹dim V = 0›] at this; exact this
  We claim that ∀ v : V, v = 0
    Let v ∈ V
    We have v ∈ span e
      := by rw [‹IsBasis e V›.2]; exact True.intro
    Choose a ∈ Fin 0 → F such that v = ∑ k, a k • e k
      := this
    Then v = 0 using Arta.Almanac.FiniteSums.sum_fin_zero
      := by rw [‹v = ∑ k, a k • e k›]; exact Arta.Almanac.FiniteSums.sum_fin_zero _
  We have V = {0} using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton V 0).mpr ⟨True.intro, fun v _ ↦ this v⟩
  This is a contradiction

Theorem determinant_degree_zero
  Let T be a linear map from V to V.
  Then ∃! d : F, ∀ α : MultilinearForm 0,
    (α is an alternating multilinear form) → alternatingPullback α T = d • α.
Proof
  We claim that ∀ α : MultilinearForm 0, alternatingPullback α T = (1 : F) • α
    Let α ∈ MultilinearForm (V := V) 0
    We claim that ∀ v : Fin 0 → V, alternatingPullback α T v = ((1 : F) • α) v
      Let v ∈ Fin 0 → V
      We claim that ∀ k : Fin 0, T (v k) = v k
        Let k ∈ Fin 0
        Then T (v k) = v k
          := Fin.elim0 k
      We have (fun k ↦ T (v k)) = v
        := funext this
      Then alternatingPullback α T v = ((1 : F) • α) v
        := by rw [alternatingPullback_spec, this, multilinear_smul_apply, ScalarField.multiplicative_identity]
    By multilinear_form_ext, alternatingPullback α T = (1 : F) • α
      := multilinear_form_ext this
  Take 1
  Then ∀ α : MultilinearForm 0,
      (α is an alternating multilinear form) → alternatingPullback α T = (1 : F) • α, as desired
    := fun α _ ↦ this α
  Let d ∈ F
    Suppose ∀ α : MultilinearForm 0,
      (α is an alternating multilinear form) → alternatingPullback α T = d • α
    We claim that ∀ u : Fin 0 → V, ∀ k : Fin 0, ∀ v w : V, (1 : F) = 1 + 1
      Let u ∈ Fin 0 → V
      Let k ∈ Fin 0
      Let v, w ∈ V
      Then k.val < 0, a contradiction
        := k.isLt
    We claim that ∀ u : Fin 0 → V, ∀ k : Fin 0, ∀ a : F, ∀ v : V, 1 = a ⋅ 1
      Let u ∈ Fin 0 → V
      Let k ∈ Fin 0
      Let a ∈ F
      Let v ∈ V
      Then k.val < 0, a contradiction
        := k.isLt
    Choose β ∈ MultilinearForm (V := V) 0 such that ∀ v : Fin 0 → V, β v = 1
      := ⟨⟨fun _ ↦ 1, ‹∀ u : Fin 0 → V, ∀ k : Fin 0, ∀ v w : V, (1 : F) = 1 + 1›, this⟩,
        fun _ ↦ rfl⟩
    We claim that β is an alternating multilinear form
      Let v ∈ Fin 0 → V
      Suppose ∃ j k : Fin 0, j ≠ k ∧ v j = v k
      Choose j, k ∈ Fin 0 such that j ≠ k ∧ v j = v k
        := this
      We have j = k
        := Fin.elim0 j
      Then β v = 0
        := (‹j ≠ k ∧ v j = v k›.1 this).elim
    We have alternatingPullback β T = d • β
      := ‹∀ α : MultilinearForm 0,
        (α is an alternating multilinear form) → alternatingPullback α T = d • α› β this
    We have alternatingPullback β T (fun _ ↦ 0) = (d • β) (fun _ ↦ 0)
      := congrArg (fun α : MultilinearForm 0 ↦ α (fun _ ↦ 0)) this
    Hence 1 = d ⋅ 1
      := by rw [alternatingPullback_spec, multilinear_smul_apply, ‹∀ v : Fin 0 → V, β v = 1›,
        ‹∀ v : Fin 0 → V, β v = 1›] at this; exact this
    Hence d = 1, as desired
      := by rw [ScalarField.multiplicative_commutativity d 1, ScalarField.multiplicative_identity] at this; exact this.symm

Definition 9.41 det (determinant of an operator)
  Let T be a linear map from V to V.
  Define det T to be the unique d ∈ F such that
    ((V is finite-dimensional) →
      ∀ α : MultilinearForm (dim V),
        (α is an alternating multilinear form) →
        alternatingPullback α T = d • α) ∧
    (¬ (V is finite-dimensional) → d = 0).
Proof of existence and uniqueness
  We consider the cases of V is finite-dimensional
  Case V is finite-dimensional
    We claim that ∃! d : F,
        ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = d • α
      We consider the cases of V = {0}
      Case V = {0}
        By dimension_zero, dim V = 0
          := by rw [‹V = {0}›]; exact dimension_zero
        By determinant_degree_zero, the desired result holds
          := by rw [this]; exact determinant_degree_zero T
      Case V ≠ {0}
        By finite_dimension_positive, 0 < dim V
          := finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
        We claim that ∀ α ∈ alternating_multilinear_forms (dim V),
            alternatingPullback α T ∈ alternating_multilinear_forms (dim V)
          Let α ∈ alternating_multilinear_forms (V := V) (dim V)
          By alternatingPullback_alternating, the desired result holds
            := alternatingPullback_alternating T ‹0 < dim V›
              ‹α ∈ alternating_multilinear_forms (dim V)›
        We claim that ∀ a : F, ∀ α : MultilinearForm (dim V),
            alternatingPullback (a • α) T = a • alternatingPullback α T
          Let a ∈ F
          Let α ∈ MultilinearForm (V := V) (dim V)
          By alternatingPullback_smul, the desired result holds
            := alternatingPullback_smul α T a
        By 9.37, dim (alternating_multilinear_forms (V := V) (dim V)) = 1
          := dim_alternating_top_forms ‹IsFiniteDimensional V› ‹V ≠ {0}›
        By homogeneous_on_a_line, the desired result holds
          := homogeneous_on_a_line (g := fun α ↦ alternatingPullback α T) this
            ‹∀ α ∈ alternating_multilinear_forms (dim V),
              alternatingPullback α T ∈ alternating_multilinear_forms (dim V)›
            ‹∀ a : F, ∀ α : MultilinearForm (dim V),
              alternatingPullback (a • α) T = a • alternatingPullback α T›
    Choose d ∈ F such that
        ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = d • α
      := Arta.Almanac.Logic.unique_exists this
    We claim that ¬ (V is finite-dimensional) → d = 0
      Suppose ¬ (V is finite-dimensional)
      Then d = 0
        := (this ‹IsFiniteDimensional V›).elim
    Take d
    Then (if V is finite-dimensional, then ∀ α : MultilinearForm (dim V), if α is an alternating multilinear form, then alternatingPullback α T = d • α) ∧ (if ¬ (V is finite-dimensional), then d = 0)
      := ⟨fun _ ↦ ‹∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = d • α›,
        this⟩
    Let c ∈ F
      Suppose ((V is finite-dimensional) →
        ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = c • α) ∧
        (¬ (V is finite-dimensional) → c = 0)
      Then ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = c • α
        := this.1 ‹IsFiniteDimensional V›
      Then c = d, as desired
        := Arta.Almanac.Logic.unique_equal
          ‹∃! d : F, ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = d • α›
          this
          ‹∀ α : MultilinearForm (dim V),
            (α is an alternating multilinear form) → alternatingPullback α T = d • α›
  Case ¬ (V is finite-dimensional)
    We claim that (V is finite-dimensional) →
        ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = (0 : F) • α
      Suppose V is finite-dimensional
      This is a contradiction
    Take 0
    Then (if V is finite-dimensional, then ∀ α : MultilinearForm (dim V), if α is an alternating multilinear form, then alternatingPullback α T = (0 : F) • α) ∧ (if ¬ (V is finite-dimensional), then (0 : F) = 0)
      := ⟨this, fun _ ↦ rfl⟩
    Let d ∈ F
      Suppose ((V is finite-dimensional) →
        ∀ α : MultilinearForm (dim V),
          (α is an alternating multilinear form) → alternatingPullback α T = d • α) ∧
        (¬ (V is finite-dimensional) → d = 0)
      Then d = 0, as desired
        := this.2 ‹¬ IsFiniteDimensional V›

Definition matrixOperator (operator associated with a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Define matrixOperator A to be the unique T ∈ LinearMap (Fin n → F) (Fin n → F) such that
    ∀ v : Fin n → F, T v = matrix_vec A v.
Proof of existence and uniqueness
  We claim that ∀ u v : Fin n → F, matrix_vec A (u + v) = matrix_vec A u + matrix_vec A v
    Let u, v ∈ Fin n → F
    By 3.50 and combination_add, matrix_vec A (u + v) = matrix_vec A u + matrix_vec A v
      := by rw [mulVec_eq_sum_col, mulVec_eq_sum_col, mulVec_eq_sum_col]; exact combination_add (col A) u v
  We claim that ∀ a : F, ∀ v : Fin n → F, matrix_vec A (a • v) = a • matrix_vec A v
    Let a ∈ F
    Let v ∈ Fin n → F
    By 3.50 and combination_smul, matrix_vec A (a • v) = a • matrix_vec A v
      := by rw [mulVec_eq_sum_col, mulVec_eq_sum_col]; exact combination_smul (col A) v a
  Choose T ∈ LinearMap (Fin n → F) (Fin n → F) such that
      ∀ v : Fin n → F, T v = matrix_vec A v
    := ⟨⟨matrix_vec A, ‹∀ u v : Fin n → F, matrix_vec A (u + v) = matrix_vec A u + matrix_vec A v›,
      this⟩, fun _ ↦ rfl⟩
  Take T
  Then ∀ v : Fin n → F, T v = matrix_vec A v, as desired
    := ‹∀ v : Fin n → F, T v = matrix_vec A v›
  Let S ∈ LinearMap (Fin n → F) (Fin n → F)
    Suppose ∀ v : Fin n → F, S v = matrix_vec A v
    We claim that ∀ v : Fin n → F, S v = T v
      Let v ∈ Fin n → F
      Then S v = T v
        := by rw [‹∀ v : Fin n → F, S v = matrix_vec A v›, ‹∀ v : Fin n → F, T v = matrix_vec A v›]
    By linear_map_ext, S = T, as desired
      := linear_map_ext this

Definition 9.43 matrixDet (determinant of a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Define matrixDet A = det (matrixOperator A).

Theorem coordinate_nonzero
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (Set.univ : Set (Fin n → F)) ≠ {0}.
Proof
  Suppose (Set.univ : Set (Fin n → F)) = {0}
  By dimension_zero, dim (Set.univ : Set (Fin n → F)) = 0
    := by rw [this]; exact dimension_zero
  By coordinate_dimension, n = 0
    := by rw [← (coordinate_dimension n).2]; exact this
  But 0 < n, a contradiction
    := ‹0 < n›

Theorem normalized_alternating_form
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose n = dim V.
  Suppose e is a basis of V.
  Then ∃ α : MultilinearForm n,
    (α is an alternating multilinear form) ∧ α e = 1.
Proof
  By 9.37, dim (alternating_multilinear_forms (V := V) n) = 1
    := by
      rw [‹n = dim V›]
      exact dim_alternating_top_forms ‹IsFiniteDimensional V› ‹V ≠ {0}›
  By 2.35, (((alternating_multilinear_forms (V := V) n) is finite-dimensional) ∧
      ∃ b : Fin 1 → MultilinearForm (V := V) n,
        b is a basis of (alternating_multilinear_forms n)) ∨
    (¬ ((alternating_multilinear_forms (V := V) n) is finite-dimensional) ∧ 1 = 0)
    := by rw [← this]; exact dim_spec (alternating_multilinear_forms n)
  We have ∃ b : Fin 1 → MultilinearForm (V := V) n,
      b is a basis of (alternating_multilinear_forms n)
    := by inspection
  Choose b ∈ Fin 1 → MultilinearForm (V := V) n such that
      b is a basis of (alternating_multilinear_forms n)
    := this
  By basis_vectors_mem, (b 0) is an alternating multilinear form
    := basis_vectors_mem ‹IsBasis b (alternating_multilinear_forms n)› 0
  We claim that b 0 ≠ 0
    Suppose b 0 = 0
    By 1.31, (1 : F) • b 0 = (0 : F) • b 0
      := by rw [‹b 0 = 0›, smul_zero, smul_zero]
    By one_basis_scalar_unique, (1 : F) = 0
      := one_basis_scalar_unique ‹IsBasis b (alternating_multilinear_forms n)› this
    But (1 : F) ≠ 0, a contradiction
      := by norm_num
  By 9.39, b 0 e ≠ 0
    := (alternating_nonzero_iff_independent ‹IsFiniteDimensional V›
      ‹V ≠ {0}› (e := e) ‹n = dim V›
      ‹(b 0) is an alternating multilinear form› ‹b 0 ≠ 0›).mpr ‹IsBasis e V›.1
  Define α = (b 0 e)⁻¹ • b 0
  By alternating_multilinear_subspace, α is an alternating multilinear form
    := (alternating_multilinear_subspace n).2.1
      ((b 0 e)⁻¹) (b 0) ‹(b 0) is an alternating multilinear form›
  We have ((b 0 e)⁻¹ • b 0) e = 1 using multilinear_smul_apply
    := by
      rw [multilinear_smul_apply, ScalarField.multiplicative_commutativity]
      exact ScalarField.multiplicative_inverse (b 0 e) ‹b 0 e ≠ 0›
  Take α
  Then (α is an alternating multilinear form) ∧ α e = 1
    := ⟨‹α is an alternating multilinear form›, this⟩

Theorem determinant_on_form
  Suppose V is finite-dimensional.
  Let n ∈ ℕ.
  Suppose n = dim V.
  Let α ∈ MultilinearForm (V := V) n.
  Suppose α is an alternating multilinear form.
  Let T be a linear map from V to V.
  Then alternatingPullback α T = det T • α.
Proof
  By 9.41, ∀ β : MultilinearForm (dim V),
      (β is an alternating multilinear form) → alternatingPullback β T = det T • β
    := (det_spec T).1 ‹IsFiniteDimensional V›
  We have ∀ β : MultilinearForm n,
      (β is an alternating multilinear form) → alternatingPullback β T = det T • β
    := by rw [‹n = dim V›]; exact this
  Then alternatingPullback α T = det T • α
    := this α ‹α is an alternating multilinear form›

Theorem matrixOperator_standard_basis
  Let n ∈ ℕ and A : Fin n → Fin n → F and k ∈ Fin n.
  Then matrixOperator A (fun j ↦ if j = k then 1 else 0) = col A k.
Proof
  We claim that ∀ j : Fin n,
      matrixOperator A (fun i ↦ if i = k then 1 else 0) j = A j k
    Let j ∈ Fin n
    By matrixOperator, it suffices to show that
      (∑ i, A j i ⋅ (if i = k then 1 else 0)) = A j k
      := by rw [matrixOperator_spec]; exact id
    Then the desired result holds using Arta.Almanac.FiniteSums.sum_coordinate_product
      := by rw [Arta.Almanac.FiniteSums.sum_coordinate_product (A j) 1 k]; ring
  Then matrixOperator A (fun j ↦ if j = k then 1 else 0) = col A k
    := funext this

Theorem normalized_form_is_determinant
  Let n ∈ ℕ and α ∈ MultilinearForm (V := Fin n → F) n.
  Suppose α is an alternating multilinear form.
  Suppose α (fun k j : Fin n ↦ if j = k then 1 else 0) = 1.
  Let v : Fin n → Fin n → F.
  Then α v = matrixDet (fun j k ↦ v k j).
Proof
  Define A = fun j k ↦ v k j
  Define e = fun k j : Fin n ↦ if j = k then (1 : F) else 0
  By matrixOperator_standard_basis, ∀ k : Fin n, matrixOperator A (e k) = v k
    := fun k ↦ matrixOperator_standard_basis A k
  We have (fun k ↦ matrixOperator A (e k)) = v, and call this images
    := funext this
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin n → F)) = n, and call this coordinates
    := coordinate_dimension n
  By determinant_on_form and coordinates,
      alternatingPullback α (matrixOperator A) = det (matrixOperator A) • α
    := determinant_on_form coordinates.1
      coordinates.2.symm ‹α is an alternating multilinear form› (matrixOperator A)
  We have alternatingPullback α (matrixOperator A) e = (det (matrixOperator A) • α) e
    := congrArg (fun β : MultilinearForm (V := Fin n → F) n ↦ β e) this
  Hence α v = matrixDet A, as desired using multilinear_smul_apply and images
    := by rw [alternatingPullback_spec, images,
      multilinear_smul_apply, ‹α e = 1›] at this; rw [matrixDet, this]; ring

Theorem 9.45 determinant_alternating (determinant is an alternating multilinear form)
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then ∃ α : MultilinearForm (V := Fin n → F) n,
    (α is an alternating multilinear form) ∧
      ∀ v : Fin n → Fin n → F, α v = matrixDet (fun j k ↦ v k j).
Proof
  Define e = fun k j : Fin n ↦ if j = k then (1 : F) else 0
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin n → F)) = n, and call this coordinates
    := coordinate_dimension n
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  By coordinate_basis, e is a basis of (Set.univ : Set (Fin n → F)), and call this standardBasis
    := coordinate_basis n
  Choose α ∈ MultilinearForm (V := Fin n → F) n such that
      (α is an alternating multilinear form) ∧ α e = 1
      using normalized_alternating_form, coordinates, nonzeroSpace and standardBasis
    := normalized_alternating_form coordinates.1 nonzeroSpace coordinates.2.symm standardBasis
  Take α
  We claim that ∀ v : Fin n → Fin n → F, α v = matrixDet (fun j k ↦ v k j)
    Let v ∈ Fin n → Fin n → F
    By normalized_form_is_determinant, the desired result holds
      := normalized_form_is_determinant ‹(α is an alternating multilinear form) ∧ α e = 1›.1
        ‹(α is an alternating multilinear form) ∧ α e = 1›.2 v
  Then (α is an alternating multilinear form) ∧ ∀ v : Fin n → Fin n → F, α v = matrixDet (fun j k ↦ v k j)
    := ⟨‹(α is an alternating multilinear form) ∧ α e = 1›.1, this⟩

Theorem 9.46 determinant_formula (formula for determinant of a matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then matrixDet A = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, A (σ.val k) k.
Proof
  Define e = fun k j : Fin n ↦ if j = k then (1 : F) else 0
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin n → F)) = n, and call this coordinates
    := coordinate_dimension n
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  By coordinate_basis, e is a basis of (Set.univ : Set (Fin n → F)), and call this standardBasis
    := coordinate_basis n
  Choose α ∈ MultilinearForm (V := Fin n → F) n such that
      (α is an alternating multilinear form) ∧ α e = 1
      using normalized_alternating_form, coordinates, nonzeroSpace and standardBasis
    := normalized_alternating_form coordinates.1 nonzeroSpace coordinates.2.symm standardBasis
  We claim that ∀ k : Fin n, col A k = ∑ j, A j k • e j
    Let k ∈ Fin n
    By Arta.Almanac.FiniteSums.coordinate_sum, the desired result holds
      := (Arta.Almanac.FiniteSums.coordinate_sum (col A k)).symm
  By 9.36, coordinates, nonzeroSpace and standardBasis,
      α (col A) = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, A (σ.val k) k,
      and call this coordinateFormula
    := alternating_coordinate_formula coordinates.1 nonzeroSpace coordinates.2.symm
      standardBasis this ‹(α is an alternating multilinear form) ∧ α e = 1›.1
  By normalized_form_is_determinant, α (col A) = matrixDet A
    := normalized_form_is_determinant ‹(α is an alternating multilinear form) ∧ α e = 1›.1
      ‹(α is an alternating multilinear form) ∧ α e = 1›.2 (col A)
  Then the desired result holds using coordinateFormula
    := by rw [this, ‹(α is an alternating multilinear form) ∧ α e = 1›.2,
      ScalarField.multiplicative_identity] at coordinateFormula; exact coordinateFormula

Theorem permutation_identity_sign
  Let n ∈ ℕ.
  Then permutationSign (id : Fin n → Fin n) = 1.
Proof
  We claim that ∀ p : Fin n × Fin n, ¬ (p.1 < p.2 ∧ p.2 < p.1)
    Let p ∈ Fin n × Fin n
    Clearly, ¬ (p.1 < p.2 ∧ p.2 < p.1)
      := fun h ↦ Fin.lt_asymm h.1 h.2
  We have (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2 < p.1)).card = 0
      using Arta.Almanac.FiniteSets.filter_card_zero
    := (Arta.Almanac.FiniteSets.filter_card_zero Finset.univ).mpr (fun p _ ↦ this p)
  We have permutationSign (id : Fin n → Fin n) = (-1) ^ 0
    := congrArg (fun r : ℕ ↦ (-1) ^ r) this
  Then permutationSign (id : Fin n → Fin n) = 1
    := by rw [this]; norm_num

Theorem 9.48 determinant_upper_triangular (determinant of an upper-triangular matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F and μ : Fin n → F.
  Suppose 0 < n.
  Suppose A is upper triangular.
  Suppose ∀ k, A k k = μ k.
  Then matrixDet A = ∏ k, μ k.
Proof
  We have (id : Fin n → Fin n) is a permutation
    := ⟨fun _ _ h ↦ h, fun k ↦ ⟨k, rfl⟩⟩
  Choose ι ∈ Permutation n such that ι.val = id
    := ⟨⟨id, this⟩, rfl⟩
  We claim that ∀ σ : Permutation n, σ ≠ ι →
      permutationSign σ.val ⋅ ∏ k, A (σ.val k) k = 0
    Let σ ∈ Permutation n
    Suppose σ ≠ ι
    We claim that σ.val ≠ id
      Suppose σ.val = id
      We have σ.val = ι.val
        := this.trans ‹ι.val = id›.symm
      We have σ = ι
        := Subtype.ext this
      This is a contradiction
    Choose k ∈ Fin n such that k < σ.val k using Arta.Almanac.FiniteSums.bijection_moves_up
      := Arta.Almanac.FiniteSums.bijection_moves_up σ.property this
    We have A (σ.val k) k = 0
      := ‹A is upper triangular› (σ.val k) k this
    Define entries = fun j ↦ A (σ.val j) j
    We have (∏ j, A (σ.val j) j) = 0 using Arta.Almanac.FiniteSums.product_is_zero
      := Arta.Almanac.FiniteSums.product_is_zero (f := entries) ‹A (σ.val k) k = 0›
    Then permutationSign σ.val ⋅ ∏ k, A (σ.val k) k = 0
      := by rw [this]; ring
  We have (∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, A (σ.val k) k) =
      permutationSign ι.val ⋅ ∏ k, A (ι.val k) k using Arta.Almanac.FiniteSums.sum_supported_at
    := Arta.Almanac.FiniteSums.sum_supported_at (j := ι) this
  By 9.46, matrixDet A = permutationSign ι.val ⋅ ∏ k, A (ι.val k) k
    := by rw [determinant_formula A ‹0 < n›]; exact this
  We have ((1 : ℤ) : F) ⋅ ∏ k, A k k = ∏ k, A k k
    := by norm_num [ScalarField.multiplicative_identity]
  By permutation_identity_sign, matrixDet A = ∏ k, A k k
    := by
        rw [‹matrixDet A = permutationSign ι.val ⋅ ∏ k, A (ι.val k) k›, ‹ι.val = id›,
          permutation_identity_sign]
        exact this
  We have (∏ k, A k k) = ∏ k, μ k using Arta.Almanac.FiniteSums.product_equal
    := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ ‹∀ k, A k k = μ k› k)
  Then matrixDet A = ∏ k, μ k
    := ‹matrixDet A = ∏ k, A k k›.trans this

Theorem alternatingPullback_comp
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  Let S and T be linear maps from V to V.
  Then alternatingPullback α (S ⋅ T) = alternatingPullback (alternatingPullback α S) T.
Proof
  We claim that ∀ v : Fin m → V,
      alternatingPullback α (S ⋅ T) v = alternatingPullback (alternatingPullback α S) T v
    Let v ∈ Fin m → V
    We claim that ∀ k : Fin m, (S ⋅ T) (v k) = S (T (v k))
      Let k ∈ Fin m
      By operator_composition_apply, (S ⋅ T) (v k) = S (T (v k))
        := operator_composition_apply S T (v k)
    We have (fun k ↦ (S ⋅ T) (v k)) = (fun k ↦ S (T (v k))), and call this composition
      := funext this
    Then the desired result holds using composition
      := by rw [alternatingPullback_spec, alternatingPullback_spec, alternatingPullback_spec, composition]
  By multilinear_form_ext, the desired result holds
    := multilinear_form_ext this

Theorem determinant_composition
  Suppose V is finite-dimensional.
  Let S and T be linear maps from V to V.
  Then det (S ⋅ T) = det S ⋅ det T.
Proof
  We claim that ∀ α : MultilinearForm (dim V),
      (α is an alternating multilinear form) →
        alternatingPullback α (S ⋅ T) = (det S ⋅ det T) • α
    Let α ∈ MultilinearForm (V := V) (dim V)
    Suppose α is an alternating multilinear form
    By 9.41, alternatingPullback α S = det S • α
      := (det_spec S).1 ‹IsFiniteDimensional V› α ‹α is an alternating multilinear form›
    By 9.41, alternatingPullback α T = det T • α
      := (det_spec T).1 ‹IsFiniteDimensional V› α ‹α is an alternating multilinear form›
    By alternatingPullback_comp and alternatingPullback_smul, the desired result holds
      := by rw [alternatingPullback_comp, ‹alternatingPullback α S = det S • α›,
        alternatingPullback_smul, ‹alternatingPullback α T = det T • α›, VectorSpace.scalar_associativity]
  We claim that ¬ (V is finite-dimensional) → det S ⋅ det T = 0
    Suppose ¬ (V is finite-dimensional)
    Then det S ⋅ det T = 0
      := (this ‹IsFiniteDimensional V›).elim
  By 9.41, the desired result holds
    := (det_unique (S ⋅ T) (det S ⋅ det T) ⟨fun _ ↦
      ‹∀ α : MultilinearForm (dim V),
        (α is an alternating multilinear form) → alternatingPullback α (S ⋅ T) = (det S ⋅ det T) • α›,
      this⟩).symm

Theorem matrixOperator_comp
  Let n ∈ ℕ and A, B : Fin n → Fin n → F.
  Then matrixOperator (matrix_product A B) = matrixOperator A ⋅ matrixOperator B.
Proof
  We claim that ∀ k : Fin n, matrixOperator A (col B k) = col (matrix_product A B) k
    Let k ∈ Fin n
    By 3.48, the desired result holds
      := by rw [matrixOperator_spec A (col B k)]; exact (col_mul A B k).symm
  We claim that ∀ v : Fin n → F,
      (matrixOperator A ⋅ matrixOperator B) v = matrix_vec (matrix_product A B) v
    Let v ∈ Fin n → F
    By 3.50, (matrixOperator A ⋅ matrixOperator B) v =
        matrixOperator A (∑ k, v k • col B k)
      := by rw [operator_composition_apply, matrixOperator_spec B v, mulVec_eq_sum_col]
    By linear_map_combination, (matrixOperator A ⋅ matrixOperator B) v =
        ∑ k, v k • matrixOperator A (col B k)
      := by rw [this]; exact linear_map_combination (matrixOperator A) (col B) v
    We claim that ∀ k : Fin n, v k • matrixOperator A (col B k) = v k • col (matrix_product A B) k
      Let k ∈ Fin n
      Because ∀ ℓ : Fin n, matrixOperator A (col B ℓ) = col (matrix_product A B) ℓ, v k • matrixOperator A (col B k) = v k • col (matrix_product A B) k
        := by rw [‹∀ k : Fin n, matrixOperator A (col B k) = col (matrix_product A B) k› k]
    We have (∑ k, v k • matrixOperator A (col B k)) = ∑ k, v k • col (matrix_product A B) k
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    By 3.50, the desired result holds
      := by rw [‹(matrixOperator A ⋅ matrixOperator B) v =
        ∑ k, v k • matrixOperator A (col B k)›, this, mulVec_eq_sum_col (matrix_product A B) v]
  By matrixOperator, the desired result holds
    := (matrixOperator_unique (matrix_product A B) (matrixOperator A ⋅ matrixOperator B) this).symm

Theorem determinant_evaluation
  Suppose V is finite-dimensional.
  Let n ∈ ℕ.
  Suppose n = dim V.
  Let α ∈ MultilinearForm (V := V) n.
  Suppose α is an alternating multilinear form.
  Let T be a linear map from V to V.
  Let v : Fin n → V.
  Then α (fun k ↦ T (v k)) = det T ⋅ α v.
Proof
  By determinant_on_form, alternatingPullback α T = det T • α
    := determinant_on_form ‹IsFiniteDimensional V›
      ‹n = dim V› ‹α is an alternating multilinear form› T
  We have alternatingPullback α T v = (det T • α) v
    := congrArg (fun β : MultilinearForm n ↦ β v) this
  Then the desired result holds using multilinear_smul_apply
    := by rw [alternatingPullback_spec, multilinear_smul_apply] at this; exact this

Theorem determinant_identity
  Suppose V is finite-dimensional.
  Then det (I (V := V)) = 1.
Proof
  We claim that (∀ α : MultilinearForm (V := V) (dim V),
      (α is an alternating multilinear form) → alternatingPullback α I = (1 : F) • α)
    Let α ∈ MultilinearForm (V := V) (dim V)
    Suppose α is an alternating multilinear form
    We claim that ∀ v : Fin (dim V) → V,
        alternatingPullback α I v = ((1 : F) • α) v
      Let v ∈ Fin (dim V) → V
      We claim that ∀ k, I (v k) = v k
        Let k ∈ Fin (dim V)
        By the definition of I, I (v k) = v k
          := I_apply (v k)
      We have (fun k ↦ I (v k)) = v, and call this identityValues
        := funext this
      Then the desired result holds using multilinear_smul_apply and identityValues
        := by rw [alternatingPullback_spec, identityValues, multilinear_smul_apply,
          ScalarField.multiplicative_identity]
    By multilinear_form_ext, the desired result holds
      := multilinear_form_ext this
  We claim that ¬ (V is finite-dimensional) → (1 : F) = 0
    Suppose ¬ (V is finite-dimensional)
    Then (1 : F) = 0
      := (this ‹IsFiniteDimensional V›).elim
  By 9.41, the desired result holds
    := (det_unique I 1 ⟨fun _ ↦
      ‹∀ α : MultilinearForm (dim V),
        (α is an alternating multilinear form) → alternatingPullback α I = 1 • α›,
      this⟩).symm

Theorem singleton_independent
  Let v ∈ V.
  Suppose v ≠ 0.
  Then (fun _ : Fin 1 ↦ v) is linearly independent.
Proof
  By definition, it suffices to show that ∀ a : Fin 1 → F,
      (∑ k, a k • v) = 0 → ∀ k, a k = 0
  Let a ∈ Fin 1 → F
  Suppose (∑ k, a k • v) = 0
  We have a 0 • v = 0 using Arta.Almanac.FiniteSums.sum_one
    := by rw [Arta.Almanac.FiniteSums.sum_one] at this; exact this
  We claim that a 0 = 0
    Suppose not
    We have (a 0)⁻¹ ⋅ a 0 = 1
      := by rw [ScalarField.multiplicative_commutativity]; exact ScalarField.multiplicative_inverse (a 0) this
    By 1.31, v = 0
      := by rw [← VectorSpace.multiplicative_identity (F := F) v, ← this,
        VectorSpace.scalar_associativity, ‹a 0 • v = 0›, smul_zero]
    This is a contradiction
  Let k ∈ Fin 1
  We have k = 0
    := by omega
  Then a k = 0, as desired
    := by rw [this]; exact ‹a 0 = 0›

Theorem determinant_nonzero_injective
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose det T ≠ 0.
  Then T is injective.
Proof
  We claim that ∀ v : V, T v = 0 → v = 0
    Let v ∈ V
    Suppose T v = 0
    Suppose not
    By singleton_independent, (fun _ : Fin 1 ↦ v) is linearly independent
      := singleton_independent ‹v ≠ 0›
    Choose n ∈ ℕ such that ∃ w : Fin n → V,
        (Fin.append (fun _ : Fin 1 ↦ v) w) is a basis of V using 2.32
      := extend_to_basis ‹IsFiniteDimensional V› this
    Choose w ∈ Fin n → V such that
        (Fin.append (fun _ : Fin 1 ↦ v) w) is a basis of V
      := ‹∃ w : Fin n → V, IsBasis (Fin.append (fun _ : Fin 1 ↦ v) w) Set.univ›
    Define e = Fin.append (fun _ : Fin 1 ↦ v) w
    By dim_eq_length, 1 + n = dim V
      := (dim_eq_length ‹IsBasis e Set.univ›).symm
    Choose α ∈ MultilinearForm (V := V) (1 + n) such that
        (α is an alternating multilinear form) ∧ α e = 1 using normalized_alternating_form
      := normalized_alternating_form ‹IsFiniteDimensional V›
        ‹V ≠ {0}› this ‹IsBasis e Set.univ›
    Define u = fun k ↦ T (e k)
    By determinant_evaluation, α u = det T ⋅ α e
      := determinant_evaluation ‹IsFiniteDimensional V›
        ‹1 + n = dim V›
        ‹(α is an alternating multilinear form) ∧ α e = 1›.1 T e
    We have α u = det T
      := by rw [this, ‹(α is an alternating multilinear form) ∧ α e = 1›.2]; ring
    We have α u ≠ 0
      := by rw [this]; exact ‹det T ≠ 0›
    We claim that α ≠ 0
      Suppose α = 0
      We have α e = 0
        := by rw [this]; exact multilinear_zero_spec (1 + n) e
      We have (1 : F) = 0
        := ‹(α is an alternating multilinear form) ∧ α e = 1›.2.symm.trans this
      But (1 : F) ≠ 0, a contradiction
        := by norm_num
    By 9.39, u is linearly independent
      := (alternating_nonzero_iff_independent ‹IsFiniteDimensional V›
        ‹V ≠ {0}› (e := u) ‹1 + n = dim V›
        ‹(α is an alternating multilinear form) ∧ α e = 1›.1 this).mp ‹α u ≠ 0›
    By PowerSubspaces.independent_nonzero, u (Fin.castAdd n 0) ≠ 0
      := PowerSubspaces.independent_nonzero this (Fin.castAdd n 0)
    We have e (Fin.castAdd n 0) = v using Arta.Almanac.FiniteSets.append_left
      := Arta.Almanac.FiniteSets.append_left (fun _ : Fin 1 ↦ v) w 0
    We have T (e (Fin.castAdd n 0)) = T v
      := by rw [this]
    Hence u (Fin.castAdd n 0) = 0
      := by rw [‹T v = 0›] at this; exact this
    This is a contradiction
  By 3.10, T 0 = 0
    := linear_map_zero T
  We have null T = {0} using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton (null T) 0).mpr
      ⟨this, fun v hv ↦ ‹∀ v : V, T v = 0 → v = 0› v hv⟩
  By 3.15, the desired result holds
    := (injective_iff_null T).mpr this

Theorem map_sub_apply
  Let S and T be linear maps from V to V.
  Let v ∈ V.
  Then (S - T) v = S v - T v.
Proof
  We have (S - T) v = S v + (-T) v
    := map_add_apply S (-T) v
  By 1.32, (-T) v = -(T v)
    := by rw [← neg_one_smul T, map_smul_apply, neg_one_smul]
  Then (S - T) v = S v - T v
    := by rw [‹(S - T) v = S v + (-T) v›, this]; exact rfl

Theorem null_sub_subset
  Let S and T be linear maps from V to V.
  Then null (S - T) ⊆ null (T - S).
Proof
  Let v ∈ null (S - T)
  By map_sub_apply, S v - T v = 0
    := by rw [← map_sub_apply S T v]; exact ‹v ∈ null (S - T)›
  By sub_eq_zero, S v = T v
    := (sub_eq_zero _ _).mp this
  By map_sub_apply and sub_eq_zero, (T - S) v = 0
    := by rw [map_sub_apply T S v]; exact (sub_eq_zero _ _).mpr this.symm
  Hence v ∈ null (T - S), as desired
    := this

Theorem null_sub_comm
  Let S and T be linear maps from V to V.
  Then null (S - T) = null (T - S).
Proof
  By null_sub_subset, null (S - T) ⊆ null (T - S)
    := null_sub_subset S T
  By null_sub_subset, null (T - S) ⊆ null (S - T)
    := null_sub_subset T S
  Then the desired result holds using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm ‹null (S - T) ⊆ null (T - S)› this

Theorem invertible_iff_trivial_null
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Then (T is invertible) ↔ null T = {0}.
Proof
  By 3.65, (T is invertible) ↔ T is injective
    := (invertible_injective_surjective ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional V› rfl T).iff (i := 0) (j := 1) (by norm_num only [List.length_cons, List.length_nil]) (by norm_num only [List.length_cons, List.length_nil])
  By 3.15, the desired result holds
    := by rw [this]; exact injective_iff_null T

Theorem inverse_map_apply
  Let W be a vector space over F.
  Let S be a linear map from V to W.
  Suppose S is invertible.
  Let v ∈ V.
  Then inverse S (S v) = v.
Proof
  By 3.61, inverse S ⋅ S = I
    := ((inverse_spec S).1 ‹IsInvertible S›).1
  Then inverse S (S v) = v
    := congrArg (fun R : LinearMap V V ↦ R v) this

Theorem pullback_is_alternating
  Let W be a vector space over F.
  Let m ∈ ℕ and α ∈ MultilinearForm (V := W) m.
  Let β ∈ MultilinearForm (V := V) m.
  Let S be a linear map from V to W.
  Suppose α is an alternating multilinear form.
  Suppose ∀ v : Fin m → V, β v = α (fun k ↦ S (v k)).
  Then β is an alternating multilinear form.
Proof
  By definition, it suffices to show that ∀ v : Fin m → V,
      (∃ j k : Fin m, j ≠ k ∧ v j = v k) → β v = 0
  Let v ∈ Fin m → V
  Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
  Choose j, k ∈ Fin m such that j ≠ k ∧ v j = v k
    := this
  We have S (v j) = S (v k)
    := congrArg S ‹j ≠ k ∧ v j = v k›.2
  We have α (fun k ↦ S (v k)) = 0
    := ‹α is an alternating multilinear form› _ ⟨j, k, ‹j ≠ k ∧ v j = v k›.1, this⟩
  Because ∀ w : Fin m → V, β w = α (fun k ↦ S (w k)), β v = 0, as desired
    := by rw [‹∀ v : Fin m → V, β v = α (fun k ↦ S (v k))› v]; exact this

section FiniteDimensional

Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 9.49 determinant_multiplicative (determinant is multiplicative)
  the following hold:
    (a) ∀ S T : LinearMap V V, det (S ⋅ T) = det S ⋅ det T;
    (b) ∀ n : ℕ, 0 < n → ∀ A B : Fin n → Fin n → F,
      matrixDet (matrix_product A B) = matrixDet A ⋅ matrixDet B.
Proof
  We claim that ∀ S T : LinearMap V V, det (S ⋅ T) = det S ⋅ det T
    Let S, T ∈ LinearMap V V
    By determinant_composition, the desired result holds
      := determinant_composition ‹IsFiniteDimensional V› S T
  We claim that ∀ n : ℕ, 0 < n → ∀ A B : Fin n → Fin n → F,
      matrixDet (matrix_product A B) = matrixDet A ⋅ matrixDet B
    Let n ∈ ℕ
    Suppose 0 < n
    Let A, B ∈ Fin n → Fin n → F
    By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
      := (coordinate_dimension n).1
    By determinant_composition and matrixOperator_comp, the desired result holds
      := by
        rw [matrixDet, matrixOperator_comp]
        exact determinant_composition this (matrixOperator A) (matrixOperator B)
  Then (∀ S T : LinearMap V V, det (S ⋅ T) = det S ⋅ det T) ∧ (∀ n : ℕ, 0 < n → ∀ A B : Fin n → Fin n → F, matrixDet (matrix_product A B) = matrixDet A ⋅ matrixDet B)
    := ⟨‹∀ S T : LinearMap V V, det (S ⋅ T) = det S ⋅ det T›, this⟩

Theorem 9.50 invertible_iff_det_ne_zero (invertibility and nonzero determinant)
  Let T be a linear map from V to V.
  Then (T is invertible ↔ det T ≠ 0) ∧
    ((T is invertible) → det T ≠ 0 ∧ det (inverse T) = (det T)⁻¹).
Proof
  We claim that (T is invertible) → det T ≠ 0 ∧ det (inverse T) = (det T)⁻¹,
      and call this inverseDeterminant
    Suppose T is invertible
    By 3.61, T ⋅ inverse T = I
      := ((inverse_spec T).1 ‹IsInvertible T›).2
    By determinant_composition and determinant_identity, det T ⋅ det (inverse T) = 1
      := by
        rw [← determinant_composition ‹IsFiniteDimensional V› T (inverse T), this]
        exact determinant_identity ‹IsFiniteDimensional V›
    We claim that det T ≠ 0
      Suppose det T = 0
      We have (0 : F) = 1
        := by rw [← ‹det T ⋅ det (inverse T) = 1›, this]; ring
      But (0 : F) ≠ 1, a contradiction
        := by norm_num
    We have (det T)⁻¹ ⋅ det T = 1
      := by rw [ScalarField.multiplicative_commutativity]; exact ScalarField.multiplicative_inverse (det T) ‹det T ≠ 0›
    Define multiplyByInverse = fun d : F ↦ (det T)⁻¹ ⋅ d
    We have (det T)⁻¹ ⋅ (det T ⋅ det (inverse T)) = (det T)⁻¹ ⋅ 1
      := congrArg multiplyByInverse ‹det T ⋅ det (inverse T) = 1›
    We have det (inverse T) = (det T)⁻¹
      := by rw [← ScalarField.multiplicative_associativity, ‹(det T)⁻¹ ⋅ det T = 1›,
        ScalarField.multiplicative_identity] at this; rw [this]; ring
    Then det T ≠ 0 ∧ det (inverse T) = (det T)⁻¹
      := ⟨‹det T ≠ 0›, this⟩
  We claim that (T is invertible) ↔ det T ≠ 0
    First suppose T is invertible
      Then det T ≠ 0 using inverseDeterminant
        := (inverseDeterminant this).1
    Conversely, suppose det T ≠ 0
      By determinant_nonzero_injective, T is injective
        := determinant_nonzero_injective ‹IsFiniteDimensional V›
          ‹V ≠ {0}› this
      We have (T is invertible) ↔ T is injective using 3.65
        := (invertible_injective_surjective ‹IsFiniteDimensional V›
          ‹IsFiniteDimensional V› rfl T).iff (i := 0) (j := 1) (by norm_num only [List.length_cons, List.length_nil]) (by norm_num only [List.length_cons, List.length_nil])
      Hence T is invertible, as desired
        := this.mpr ‹Injective T›
  Then the desired result holds using inverseDeterminant
    := ⟨this, inverseDeterminant⟩

Theorem 9.51 eigenvalue_iff_det_zero (eigenvalues and determinants)
  Let T be a linear map from V to V.
  Let μ ∈ F.
  Then μ is an eigenvalue of T ↔ det (μ • I - T) = 0.
Proof
  By 5.7, μ is an eigenvalue of T ↔ ¬ ((T - μ • I) is invertible)
    := (eigenvalue_conditions ‹IsFiniteDimensional V› T μ).iff
      (i := 0) (j := 3) (by norm_num only [List.length_cons, List.length_nil]) (by norm_num only [List.length_cons, List.length_nil])
  By invertible_iff_trivial_null and null_sub_comm,
      ((T - μ • I) is invertible) ↔ ((μ • I - T) is invertible)
    := by rw [invertible_iff_trivial_null ‹IsFiniteDimensional V›,
      invertible_iff_trivial_null ‹IsFiniteDimensional V›, null_sub_comm T]
  By 9.50, ((μ • I - T) is invertible) ↔ det (μ • I - T) ≠ 0
    := (invertible_iff_det_ne_zero ‹IsFiniteDimensional V›
      ‹V ≠ {0}› (μ • I - T)).1
  Then μ is an eigenvalue of T ↔ det (μ • I - T) = 0
    := by inspection

Theorem 9.52 determinant_similarity (determinant is a similarity invariant)
  Let W be a vector space over F.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from V to V.
  Let S be a linear map from W to V.
  Suppose S is invertible.
  Then det ((inverse S ⋅ T) ⋅ S) = det T.
Proof
  By 3.70, dim W = dim V
    := (isomorphic_iff ‹IsFiniteDimensional W›
      ‹IsFiniteDimensional V›).mp ⟨S, ‹IsInvertible S›⟩
  Define C = ((inverse S ⋅ T) ⋅ S)
  We claim that (∀ τ : MultilinearForm (V := W) (dim W),
      (τ is an alternating multilinear form) → alternatingPullback τ C = det T • τ)
    Let τ ∈ MultilinearForm (V := W) (dim W)
    Suppose τ is an alternating multilinear form
    Define f = fun v : Fin (dim W) → V ↦ τ (fun k ↦ inverse S (v k))
    Choose α ∈ MultilinearForm (V := V) (dim W) such that
        ∀ v : Fin (dim W) → V, α v = f v, and call this transportedValues
        using multilinear_pullback
      := multilinear_pullback τ (inverse S)
    By pullback_is_alternating and transportedValues, α is an alternating multilinear form
      := pullback_is_alternating ‹τ is an alternating multilinear form› transportedValues
    We claim that ∀ w : Fin (dim W) → W,
        alternatingPullback τ C w = (det T • τ) w
      Let w ∈ Fin (dim W) → W
      Define s = fun k ↦ S (w k)
      Define t = fun k ↦ T (s k)
      We claim that ∀ k, C (w k) = inverse S (t k)
        Let k ∈ Fin (dim W)
        By map_comp_spec, C (w k) = inverse S (t k)
          := by rw [map_comp_spec (inverse S ⋅ T) S (w k)]; exact map_comp_spec (inverse S) T (S (w k))
      We have (fun k ↦ C (w k)) = (fun k ↦ inverse S (t k)), and call this conjugateValues
        := funext this
      We have alternatingPullback τ C w = α t using conjugateValues and transportedValues
        := by rw [alternatingPullback_spec, conjugateValues]; exact (transportedValues t).symm
      By determinant_evaluation, α t = det T ⋅ α s
        := determinant_evaluation ‹IsFiniteDimensional V›
          ‹dim W = dim V›
          ‹α is an alternating multilinear form› T s
      We claim that ∀ k, inverse S (s k) = w k
        Let k ∈ Fin (dim W)
        By inverse_map_apply, the desired result holds
          := inverse_map_apply ‹IsInvertible S› (w k)
      We have (fun k ↦ inverse S (s k)) = w, and call this inverseValues
        := funext this
      We have α s = τ (fun k ↦ inverse S (s k)) using transportedValues
        := transportedValues s
      We have α s = τ w using inverseValues
        := by rw [inverseValues] at this; exact this
      Then the desired result holds using multilinear_smul_apply
        := by rw [‹alternatingPullback τ C w = α t›, ‹α t = det T ⋅ α s›,
          this, multilinear_smul_apply]
    By multilinear_form_ext, the desired result holds
      := multilinear_form_ext this
  We claim that ¬ (W is finite-dimensional) → det T = 0
    Suppose ¬ (W is finite-dimensional)
    Then det T = 0
      := (this ‹IsFiniteDimensional W›).elim
  By 9.41, the desired result holds
    := (det_unique C (det T) ⟨fun _ ↦
      ‹∀ τ : MultilinearForm (V := W) (dim W),
        (τ is an alternating multilinear form) → alternatingPullback τ C = det T • τ›,
      this⟩).symm

Theorem 9.53 determinant_matrix (determinant of an operator equals determinant of its matrix)
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then det T = matrixDet ℳ(T, e).
Proof
  Define f = fun k j : Fin n ↦ if j = k then (1 : F) else 0
  By coordinate_basis, f is a basis of (Set.univ : Set (Fin n → F)), and call this standardBasis
    := coordinate_basis n
  By 3.4, ∃! S : LinearMap (Fin n → F) V, ∀ k, S (f k) = e k
    := linear_map_lemma e this
  Choose S ∈ LinearMap (Fin n → F) V such that ∀ k, S (f k) = e k
      using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  We claim that S is surjective
    Let v ∈ V
    We have v ∈ span e
      := by rw [‹IsBasis e Set.univ›.2]; exact True.intro
    Choose a ∈ Fin n → F such that v = ∑ j, a j • e j
      := this
    Take a
    We have a = ∑ j, a j • f j using Arta.Almanac.FiniteSums.coordinate_sum
      := (Arta.Almanac.FiniteSums.coordinate_sum a).symm
    We have S a = S (∑ j, a j • f j)
      := congrArg S this
    By linear_map_combination, S a = ∑ j, a j • S (f j)
      := by rw [this]; exact linear_map_combination S f a
    We claim that ∀ j, a j • S (f j) = a j • e j
      Let j ∈ Fin n
      Because ∀ k, S (f k) = e k, a j • S (f j) = a j • e j
        := by rw [‹∀ k, S (f k) = e k› j]
    We have (∑ j, a j • S (f j)) = ∑ j, a j • e j using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    Then S a = v, as desired
      := by rw [‹S a = ∑ j, a j • S (f j)›, this, ‹v = ∑ j, a j • e j›]
  By coordinate_dimension and dim_eq_length,
      dim (Set.univ : Set (Fin n → F)) = dim V
    := by rw [(coordinate_dimension n).2]; exact (dim_eq_length ‹IsBasis e Set.univ›).symm
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := (coordinate_dimension n).1
  We have (S is invertible) ↔ S is surjective using 3.65
    := (invertible_injective_surjective this
      ‹IsFiniteDimensional V›
      ‹dim (Set.univ : Set (Fin n → F)) = dim V› S).iff (i := 0) (j := 2)
      (by norm_num only [List.length_cons, List.length_nil])
      (by norm_num only [List.length_cons, List.length_nil])
  Hence S is invertible
    := this.mpr ‹Surjective S›
  Define C = ((inverse S ⋅ T) ⋅ S)
  Define A = ℳ(T, e)
  We claim that ∀ j, inverse S (e j) = f j
    Let j ∈ Fin n
    By inverse_map_apply, inverse S (S (f j)) = f j
      := inverse_map_apply ‹IsInvertible S› (f j)
    Then inverse S (e j) = f j
      := by rw [‹∀ k, S (f k) = e k› j] at this; exact this
  We claim that ∀ k, C (f k) = matrixOperator A (f k)
    Let k ∈ Fin n
    We have S (f k) = e k
      := ‹∀ k, S (f k) = e k› k
    Then C (f k) = inverse S (T (e k))
      := congrArg (fun w : V ↦ inverse S (T w)) this
    By matrixOf_equation, T (e k) = ∑ j, A j k • e j
      := matrixOf_equation T ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› k
    By linear_map_combination, C (f k) = ∑ j, A j k • inverse S (e j)
      := by rw [‹C (f k) = inverse S (T (e k))›, this]; exact linear_map_combination (inverse S) e (fun j ↦ A j k)
    We claim that ∀ j, A j k • inverse S (e j) = A j k • f j
      Let j ∈ Fin n
      Because ∀ ℓ, inverse S (e ℓ) = f ℓ, A j k • inverse S (e j) = A j k • f j
        := by rw [‹∀ j, inverse S (e j) = f j› j]
    We have (∑ j, A j k • inverse S (e j)) = ∑ j, A j k • f j using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We have C (f k) = col A k using Arta.Almanac.FiniteSums.coordinate_sum
      := by
        rw [‹C (f k) = ∑ j, A j k • inverse S (e j)›, this]
        exact Arta.Almanac.FiniteSums.coordinate_sum (col A k)
    By matrixOperator_standard_basis, the desired result holds
      := by rw [this]; exact (matrixOperator_standard_basis A k).symm
  By maps_agree_on_basis and standardBasis, C = matrixOperator A
    := maps_agree_on_basis standardBasis this
  By finite_dimension_positive and dim_eq_length, 0 < n
    := by
      rw [← dim_eq_length ‹IsBasis e Set.univ›]
      exact finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}
    := coordinate_nonzero this
  By 9.52, det C = det T
    := determinant_similarity ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))› this T ‹IsInvertible S›
  Then det T = matrixDet ℳ(T, e)
    := by rw [‹C = matrixOperator A›] at this; exact this.symm


end FiniteDimensional

Theorem eigenvalue_diagonal_product
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Let n ∈ ℕ and v : Fin n → W.
  Suppose (v is a basis of W) ∧ (ℳ(T, v)) is upper triangular.
  Let g : ℂ → ℂ.
  Then (∏ i, g (ℳ(T, v) i i)) = ∏ k, g (μ k) ^ eigenvalueMultiplicity T (μ k).
Proof
  Define a = fun i ↦ ℳ(T, v) i i
  We claim that ∀ i, (a i) is an eigenvalue of T
    Let i ∈ Fin n
    By 5.41, the desired result holds
      := (eigenvalues_upper_triangular ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.1
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.2 (a i)).mpr ⟨i, rfl⟩
  We claim that ∀ i, ∃ k, μ k = a i
    Let i ∈ Fin n
    We have (a i) is an eigenvalue of T
      := ‹∀ i, (a i) is an eigenvalue of T› i
    Then ∃ k, μ k = a i
      := (‹μ lists the distinct eigenvalues of T›.2 (a i)).mp this
  We have (∏ i, g (a i)) = ∏ k, g (μ k) ^ (Finset.univ.filter (fun i ↦ a i = μ k)).card, and call this grouped
      using Arta.Almanac.FiniteSums.product_grouped_by_values
    := Arta.Almanac.FiniteSums.product_grouped_by_values ‹μ lists the distinct eigenvalues of T›.1 this g
  We claim that ∀ k, (Finset.univ.filter (fun i ↦ a i = μ k)).card = eigenvalueMultiplicity T (μ k), and call this multiplicities
    Let k ∈ Fin m
    We have (μ k) is an eigenvalue of T
      := (‹μ lists the distinct eigenvalues of T›.2 (μ k)).mpr ⟨k, rfl⟩
    By 8.31, the desired result holds
      := multiplicity_diagonal ‹IsFiniteDimensional W› ‹W ≠ {0}›
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.1
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.2 (μ k) this
  We claim that ∀ k, g (μ k) ^ (Finset.univ.filter (fun i ↦ a i = μ k)).card = g (μ k) ^ eigenvalueMultiplicity T (μ k)
    Let k ∈ Fin m
    Define power = fun d : ℕ ↦ g (μ k) ^ d
    By multiplicities, (Finset.univ.filter (fun i ↦ a i = μ k)).card = eigenvalueMultiplicity T (μ k)
      := multiplicities k
    Then g (μ k) ^ (Finset.univ.filter (fun i ↦ a i = μ k)).card = g (μ k) ^ eigenvalueMultiplicity T (μ k)
      := congrArg power this
  We have (∏ k, g (μ k) ^ (Finset.univ.filter (fun i ↦ a i = μ k)).card) = ∏ k, g (μ k) ^ eigenvalueMultiplicity T (μ k)
      using Arta.Almanac.FiniteSums.product_equal
    := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ this k)
  Then the desired result holds using grouped
    := grouped.trans this

Theorem 9.55 determinant_eigenvalues (complex determinant equals product of eigenvalues)
  Let W be a vector space over ℂ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Then det T = ∏ k, (μ k) ^ eigenvalueMultiplicity T (μ k).
Proof
  Choose n ∈ ℕ such that ∃ v : Fin n → W,
      v is a basis of W ∧ (ℳ(T, v)) is upper triangular using 5.47
    := complex_upper_triangular ‹IsFiniteDimensional W› T
  Choose v ∈ Fin n → W such that
      v is a basis of W ∧ (ℳ(T, v)) is upper triangular
    := this
  Define a = fun i ↦ ℳ(T, v) i i
  By eigenvalue_diagonal_product, (∏ i, a i) = ∏ k, μ k ^ eigenvalueMultiplicity T (μ k)
    := eigenvalue_diagonal_product ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹μ lists the distinct eigenvalues of T› ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))› id
  By finite_dimension_positive and dim_eq_length, 0 < n
    := by
      rw [← dim_eq_length ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.1]
      exact finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 9.48, matrixDet ℳ(T, v) = ∏ i, a i
    := determinant_upper_triangular ‹0 < n› ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.2 (fun _ ↦ rfl)
  By 9.53, the desired result holds
    := by
      rw (transparency := .default) [determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}› T
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix (ℳ(T, v))›.1, this]
      exact ‹(∏ i, a i) = ∏ k, μ k ^ eigenvalueMultiplicity T (μ k)›

Theorem row_permutation_product
  Let n ∈ ℕ and σ : Fin n → Fin n.
  Suppose σ is a permutation.
  Then ∃ α : MultilinearForm (V := Fin n → F) n,
    ∀ u : Fin n → Fin n → F, α u = ∏ i, u (σ i) i.
Proof
  Define evaluate = fun (i : Fin n) (v : Fin n → F) ↦ v i
  Define f = fun u : Fin n → Fin n → F ↦ ∏ i, u (σ i) i
  We claim that ∀ u : Fin n → Fin n → F, ∀ k : Fin n, ∀ v w : Fin n → F,
      f (Function.update u k (v + w)) = f (Function.update u k v) + f (Function.update u k w), and call this additive
    Let u ∈ Fin n → Fin n → F
    Let k ∈ Fin n
    Let v, w ∈ Fin n → F
    Choose j ∈ Fin n such that σ j = k
      := ‹σ is a permutation›.2 k
    We have f (Function.update u k (v + w)) = (v j + w j) ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i
        using Arta.Almanac.FiniteSums.reindexed_product_update
      := by rw [← ‹σ j = k›]; exact Arta.Almanac.FiniteSums.reindexed_product_update ‹σ is a permutation›.1 evaluate u j (v + w)
    We have f (Function.update u k v) = v j ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i
        using Arta.Almanac.FiniteSums.reindexed_product_update
      := by rw [← ‹σ j = k›]; exact Arta.Almanac.FiniteSums.reindexed_product_update ‹σ is a permutation›.1 evaluate u j v
    We have f (Function.update u k w) = w j ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i
        using Arta.Almanac.FiniteSums.reindexed_product_update
      := by rw [← ‹σ j = k›]; exact Arta.Almanac.FiniteSums.reindexed_product_update ‹σ is a permutation›.1 evaluate u j w
    Then f (Function.update u k (v + w)) = f (Function.update u k v) + f (Function.update u k w)
      := by rw [‹f (Function.update u k (v + w)) = (v j + w j) ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i›,
        ‹f (Function.update u k v) = v j ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i›, this]; ring
  We claim that ∀ u : Fin n → Fin n → F, ∀ k : Fin n, ∀ a : F, ∀ v : Fin n → F,
      f (Function.update u k (a • v)) = a ⋅ f (Function.update u k v), and call this homogeneous
    Let u ∈ Fin n → Fin n → F
    Let k ∈ Fin n
    Let a ∈ F
    Let v ∈ Fin n → F
    Choose j ∈ Fin n such that σ j = k
      := ‹σ is a permutation›.2 k
    We have f (Function.update u k (a • v)) = (a ⋅ v j) ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i
        using Arta.Almanac.FiniteSums.reindexed_product_update
      := by rw [← ‹σ j = k›]; exact Arta.Almanac.FiniteSums.reindexed_product_update ‹σ is a permutation›.1 evaluate u j (a • v)
    We have f (Function.update u k v) = v j ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i
        using Arta.Almanac.FiniteSums.reindexed_product_update
      := by rw [← ‹σ j = k›]; exact Arta.Almanac.FiniteSums.reindexed_product_update ‹σ is a permutation›.1 evaluate u j v
    Then f (Function.update u k (a • v)) = a ⋅ f (Function.update u k v)
      := by rw [‹f (Function.update u k (a • v)) = (a ⋅ v j) ⋅ ∏ i ∈ Finset.univ \ {j}, u (σ i) i›, this]; ring
  Then the desired result holds using additive and homogeneous
    := ⟨⟨f, additive, homogeneous⟩, fun _ ↦ rfl⟩

Theorem multilinear_sum_apply
  Let I be a set.
  Let n ∈ ℕ.
  Suppose Fintype I.
  Let α : I → MultilinearForm (V := V) n and u : Fin n → V.
  Then (∑ i, α i) u = ∑ i, α i u.
Proof
  Define evaluate = fun β : MultilinearForm n ↦ β u
  By multilinear_zero_apply, evaluate 0 = 0
    := multilinear_zero_apply u
  We have ∀ β γ : MultilinearForm n, evaluate (β + γ) = evaluate β + evaluate γ
      using multilinear_add_apply
    := fun β γ ↦ multilinear_add_apply β γ u
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := evaluate) α ‹evaluate 0 = 0› this

Theorem row_determinant_form
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then ∃ α : MultilinearForm (V := Fin n → F) n,
    ∀ u : Fin n → Fin n → F, α u = matrixDet u.
Proof
  We claim that (∀ σ : Permutation n, ∃ β : MultilinearForm (V := Fin n → F) n,
      ∀ u : Fin n → Fin n → F, β u = ∏ i, u (σ.val i) i)
    Let σ ∈ Permutation n
    By row_permutation_product, the desired result holds
      := row_permutation_product σ.property
  Choose β ∈ Permutation n → MultilinearForm (V := Fin n → F) n such that
      ∀ σ : Permutation n, ∀ u : Fin n → Fin n → F, β σ u = ∏ i, u (σ.val i) i
    := Classical.axiomOfChoice this
  Define terms = fun σ : Permutation n ↦ (permutationSign σ.val : F) • β σ
  Define α = ∑ σ, terms σ
  Take α
  Let u ∈ Fin n → Fin n → F
  By multilinear_sum_apply, α u = ∑ σ, terms σ u
    := multilinear_sum_apply terms u
  We claim that ∀ σ : Permutation n, terms σ u = permutationSign σ.val ⋅ ∏ i, u (σ.val i) i
    Let σ ∈ Permutation n
    By multilinear_smul_apply, the desired result holds
      := by
        rw [← ‹∀ σ : Permutation n, ∀ u : Fin n → Fin n → F, β σ u = ∏ i, u (σ.val i) i› σ u]
        exact multilinear_smul_apply (permutationSign σ.val) (β σ) u
  We have (∑ σ, terms σ u) = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ i, u (σ.val i) i
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)
  By 9.46, the desired result holds
    := by rw [‹α u = ∑ σ, terms σ u›, this, determinant_formula u ‹0 < n›]

Theorem determinant_equal_rows
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Let j, k ∈ Fin n.
  Suppose j ≠ k.
  Suppose A j = A k.
  Then matrixDet A = 0.
Proof
  By coordinate_dimension, (Set.univ : Set (Fin n → F)) is finite-dimensional
    := (coordinate_dimension n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}
    := coordinate_nonzero ‹0 < n›
  Suppose not
  By 9.50, (matrixOperator A) is invertible
    := (invertible_iff_det_ne_zero ‹IsFiniteDimensional (Set.univ : Set (Fin n → F))›
      ‹(Set.univ : Set (Fin n → F)) ≠ {0}› (matrixOperator A)).1.mpr this
  By 3.63, (matrixOperator A) is surjective
    := ((invertible_iff (matrixOperator A)).mp this).2
  Define e = fun i : Fin n ↦ if i = j then (1 : F) else 0
  Choose v ∈ Fin n → F such that matrixOperator A v = e
    := this e
  Define dot = fun r : Fin n → F ↦ ∑ i, r i ⋅ v i
  We have dot (A j) = dot (A k)
    := congrArg dot ‹A j = A k›
  By matrixOperator, matrixOperator A v j = matrixOperator A v k
    := by simp only [matrixOperator_spec, matrix_vec]; exact this
  We have e j = e k, and call this coordinates
    := by rw [‹matrixOperator A v = e›] at this; exact this
  We have k ≠ j
    := Ne.symm ‹j ≠ k›
  We have (1 : F) = 0 using coordinates
    := by simp only [e, ite_true, ite_eq_right this] at coordinates; exact coordinates
  But (1 : F) ≠ 0, a contradiction
    := by norm_num

Theorem determinant_transpose
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then matrixDet (transpose A) = matrixDet A.
Proof
  Choose α ∈ MultilinearForm (V := Fin n → F) n such that
      ∀ u : Fin n → Fin n → F, α u = matrixDet u using row_determinant_form
    := row_determinant_form ‹0 < n›
  We claim that α is an alternating multilinear form
    Let u ∈ Fin n → Fin n → F
    Suppose ∃ j k : Fin n, j ≠ k ∧ u j = u k
    Choose j, k ∈ Fin n such that j ≠ k ∧ u j = u k
      := this
    By determinant_equal_rows, the desired result holds
      := by
        rw [‹∀ u : Fin n → Fin n → F, α u = matrixDet u› u]
        exact determinant_equal_rows ‹0 < n› ‹j ≠ k ∧ u j = u k›.1 ‹j ≠ k ∧ u j = u k›.2
  Define e = fun k j : Fin n ↦ if j = k then (1 : F) else 0
  We claim that e is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    We have k ≠ j
      := by omega
    Then e j k = 0
      := ite_eq_right this
  We have ∀ k : Fin n, e k k = 1
    := fun _ ↦ ite_eq_left rfl
  By 9.48 and Arta.Almanac.FiniteSums.product_is_one, matrixDet e = 1
    := by
      rw [determinant_upper_triangular ‹0 < n› ‹upper_triangular_matrix e› this]
      exact Arta.Almanac.FiniteSums.product_is_one (fun _ : Fin n ↦ rfl)
  We have α e = 1
    := by rw [‹∀ u : Fin n → Fin n → F, α u = matrixDet u› e]; exact this
  By normalized_form_is_determinant, α A = matrixDet (transpose A)
    := normalized_form_is_determinant ‹α is an alternating multilinear form› this A
  Then matrixDet (transpose A) = matrixDet A
    := by rw [← this]; exact ‹∀ u : Fin n → Fin n → F, α u = matrixDet u› A

Theorem dual_nonzero
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Then (Set.univ : Set (Dual (V := V))) ≠ {0}.
Proof
  Suppose (Set.univ : Set (Dual (V := V))) = {0}
  By dimension_zero, dim (Set.univ : Set (Dual (V := V))) = 0
    := by rw [this]; exact dimension_zero
  By 3.111, dim V = 0
    := by rw [← (dim_dual ‹IsFiniteDimensional V›).2]; exact this
  By finite_dimension_positive, 0 < dim V
    := finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  This is a contradiction

Theorem determinant_conjugate
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then matrixDet (fun j k ↦ star (A j k)) = star (matrixDet A).
Proof
  Define B = fun j k ↦ star (A j k)
  Define terms = fun σ : Permutation n ↦ permutationSign σ.val ⋅ ∏ k, A (σ.val k) k
  We claim that ∀ σ : Permutation n,
      star (terms σ) = permutationSign σ.val ⋅ ∏ k, B (σ.val k) k
    Let σ ∈ Permutation n
    By conjugate_mul, conjugate_integer and conjugate_product, the desired result holds
      := by rw [conjugate_mul, conjugate_integer, conjugate_product]
  By finite_conjugate_sum, star (∑ σ, terms σ) = ∑ σ, star (terms σ)
    := finite_conjugate_sum terms
  We have (∑ σ, star (terms σ)) = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, B (σ.val k) k
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ)
      (fun σ _ ↦ ‹∀ σ : Permutation n, star (terms σ) = permutationSign σ.val ⋅ ∏ k, B (σ.val k) k› σ)
  By 9.46, the desired result holds
    := by rw [determinant_formula A ‹0 < n›, determinant_formula B ‹0 < n›]; exact
      (‹star (∑ σ, terms σ) = ∑ σ, star (terms σ)›.trans this).symm

Theorem 9.56 determinant_transpose_dual_adjoint (determinant of transpose, dual, or adjoint)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Then the following hold:
    (a) ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → F, matrixDet (transpose A) = matrixDet A;
    (b) ∀ T : LinearMap V V, det (dualMap T) = det T.
Proof
  We claim that ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → F, matrixDet (transpose A) = matrixDet A, and call this transposeResult
    Let n ∈ ℕ
    Suppose 0 < n
    Let A ∈ Fin n → Fin n → F
    By determinant_transpose, the desired result holds
      := determinant_transpose A ‹0 < n›
  We claim that ∀ T : LinearMap V V, det (dualMap T) = det T, and call this dualResult
    Let T ∈ LinearMap V V
    Choose n ∈ ℕ such that ∃ e : Fin n → V, e is a basis of V using 2.31
      := exists_basis ‹IsFiniteDimensional V›
    Choose e ∈ Fin n → V such that e is a basis of V
      := this
    By finite_dimension_positive and dim_eq_length, 0 < n
      := by rw [← dim_eq_length ‹IsBasis e Set.univ›]; exact
        finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
    By 3.116, (dualBasis e) is a basis of (Set.univ : Set Dual)
      := dualBasis_isBasis ‹IsFiniteDimensional V› ‹IsBasis e Set.univ›
    By 3.132, ℳ(dualMap T, dualBasis e) = transpose ℳ(T, e)
      := matrixOf_dualMap ‹IsFiniteDimensional V›
        ‹IsFiniteDimensional V› ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› T
    By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional
      := (dim_dual ‹IsFiniteDimensional V›).1
    By dual_nonzero, (Set.univ : Set (Dual (V := V))) ≠ {0}
      := dual_nonzero ‹IsFiniteDimensional V› ‹V ≠ {0}›
    By 9.53, det (dualMap T) = matrixDet ℳ(dualMap T, dualBasis e)
      := determinant_matrix ‹IsFiniteDimensional (Set.univ : Set Dual)› this
        (dualMap T) ‹IsBasis (dualBasis e) Set.univ›
    By determinant_transpose and 9.53, the desired result holds
      := by rw [this, ‹ℳ(dualMap T, dualBasis e) = transpose ℳ(T, e)›,
        determinant_transpose ℳ(T, e) ‹0 < n›]; exact
        (determinant_matrix ‹IsFiniteDimensional V› ‹V ≠ {0}› T ‹IsBasis e Set.univ›).symm
  Then the desired result holds using transposeResult and dualResult
    := ⟨transposeResult, dualResult⟩

Theorem 9.56(c) determinant_adjoint (determinant of adjoint)
  Let W be an inner product space over F.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let T be a linear map from W to W.
  Then det (adjoint T) = star (det T).
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → W,
      IsOrthonormalBasis W e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional W›
  Choose e ∈ Fin n → W such that IsOrthonormalBasis W e
    := this
  We have e is a basis of W
    := ‹IsOrthonormalBasis W e›.2
  By finite_dimension_positive and dim_eq_length, 0 < n
    := by rw [← dim_eq_length ‹IsBasis e Set.univ›]; exact
      finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 7.9, ℳ(adjoint T, e) = conjTranspose ℳ(T, e)
    := matrix_adjoint ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T
      ‹IsOrthonormalBasis W e› ‹IsOrthonormalBasis W e›
  Define A = ℳ(T, e)
  By determinant_conjugate, matrixDet (conjTranspose A) = star (matrixDet (transpose A))
    := determinant_conjugate (transpose A) ‹0 < n›
  By determinant_transpose, matrixDet (conjTranspose A) = star (matrixDet A)
    := by rw [determinant_transpose A ‹0 < n›] at this; exact this
  By 9.53, the desired result holds
    := by rw [determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}›
      (adjoint T) ‹IsBasis e Set.univ›, ‹ℳ(adjoint T, e) = conjTranspose ℳ(T, e)›, this,
      determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}› T ‹IsBasis e Set.univ›]


Theorem alternating_matrix_operations
  Let n ∈ ℕ.
  Suppose 0 < n.
  Let α ∈ MultilinearForm (V := Fin n → F) n.
  Suppose α is an alternating multilinear form.
  Let g : (Fin n → Fin n → F) → F.
  Suppose ∀ u : Fin n → Fin n → F, α u = g u.
  Let u : Fin n → Fin n → F.
  Then the following hold:
    (a) (∃ j k : Fin n, j ≠ k ∧ u j = u k) → g u = 0;
    (b) ∀ j k : Fin n, j ≠ k → g u = -g (fun r c ↦ u (Equiv.swap j k r) c);
    (c) ∀ k : Fin n, ∀ a : F,
      g (fun r c ↦ if r = k then a ⋅ u r c else u r c) = a ⋅ g u;
    (d) ∀ j k : Fin n, j ≠ k → ∀ a : F,
      g (fun r c ↦ if r = k then u r c + a ⋅ u j c else u r c) = g u.
Proof
  We claim that (∃ j k : Fin n, j ≠ k ∧ u j = u k) → g u = 0, and call this repeated
    Suppose ∃ j k : Fin n, j ≠ k ∧ u j = u k
    Because α is an alternating multilinear form, g u = 0
      := by rw [← ‹∀ u : Fin n → Fin n → F, α u = g u› u]; exact ‹α is an alternating multilinear form› u this
  We claim that ∀ j k : Fin n, j ≠ k → g u = -g (fun r c ↦ u (Equiv.swap j k r) c), and call this swapped
    Let j, k ∈ Fin n
    Suppose j ≠ k
    By 9.30, α (Function.update (Function.update u j (u k)) k (u j)) = -α u
      := alternating_swap u ‹0 < n› ‹α is an alternating multilinear form› ‹j ≠ k›
    By Arta.Almanac.Functions.swap_composition, α (fun r c ↦ u (Equiv.swap j k r) c) = -α u
      := by rw [Arta.Almanac.Functions.swap_composition u j k]; exact this
    Hence g u = -g (fun r c ↦ u (Equiv.swap j k r) c)
      := by rw [‹∀ u : Fin n → Fin n → F, α u = g u›, ‹∀ u : Fin n → Fin n → F, α u = g u›] at this; rw [this]; ring
  We claim that ∀ k : Fin n, ∀ a : F,
      g (fun r c ↦ if r = k then a ⋅ u r c else u r c) = a ⋅ g u, and call this scaled
    Let k ∈ Fin n
    Let a ∈ F
    Define v = fun r c ↦ if r = k then a ⋅ u r c else u r c
    We claim that ∀ r : Fin n, v r = Function.update u k (a • u k) r
      Let r ∈ Fin n
      We claim that ∀ c : Fin n, v r c = Function.update u k (a • u k) r c
        Let c ∈ Fin n
        We consider the cases of r = k
        Case r = k
          Then the desired result holds using Arta.Almanac.Functions.update_at
            := by rw [‹r = k›]; simp only [v, ite_true, Arta.Almanac.Functions.update_at]; exact rfl
        Case r ≠ k
          Then the desired result holds using Arta.Almanac.Functions.update_elsewhere
            := by rw [Arta.Almanac.Functions.update_elsewhere (u := u) (j := r) (v := a • u k) ‹r ≠ k›]; exact ite_eq_right ‹r ≠ k›
      Then v r = Function.update u k (a • u k) r
        := funext this
    We have v = Function.update u k (a • u k)
      := funext this
    We have α (Function.update u k (a • u k)) = a ⋅ α (Function.update u k (u k))
      := α.homogeneity_in_each_slot u k a (u k)
    Then the desired result holds using Arta.Almanac.Functions.update_unchanged
      := by rw [← ‹∀ u : Fin n → Fin n → F, α u = g u› v, ‹v = Function.update u k (a • u k)›, this,
        Arta.Almanac.Functions.update_unchanged, ‹∀ u : Fin n → Fin n → F, α u = g u›]
  We claim that ∀ j k : Fin n, j ≠ k → ∀ a : F,
      g (fun r c ↦ if r = k then u r c + a ⋅ u j c else u r c) = g u, and call this added
    Let j, k ∈ Fin n
    Suppose j ≠ k
    Let a ∈ F
    Define v = fun r c ↦ if r = k then u r c + a ⋅ u j c else u r c
    We claim that ∀ r : Fin n, v r = Function.update u k (u k + a • u j) r
      Let r ∈ Fin n
      We claim that ∀ c : Fin n, v r c = Function.update u k (u k + a • u j) r c
        Let c ∈ Fin n
        We consider the cases of r = k
        Case r = k
          Then the desired result holds using Arta.Almanac.Functions.update_at
            := by rw [‹r = k›]; simp only [v, ite_true, Arta.Almanac.Functions.update_at]; exact rfl
        Case r ≠ k
          Then the desired result holds using Arta.Almanac.Functions.update_elsewhere
            := by rw [Arta.Almanac.Functions.update_elsewhere (u := u) (j := r) (v := u k + a • u j) ‹r ≠ k›]; exact ite_eq_right ‹r ≠ k›
      Then v r = Function.update u k (u k + a • u j) r
        := funext this
    We have v = Function.update u k (u k + a • u j)
      := funext this
    By Arta.Almanac.Functions.update_elsewhere, Function.update u k (u j) j = u j
      := Arta.Almanac.Functions.update_elsewhere (u := u) (v := u j) ‹j ≠ k›
    By Arta.Almanac.Functions.update_at, Function.update u k (u j) k = u j
      := Arta.Almanac.Functions.update_at u (u j)
    We have Function.update u k (u j) j = Function.update u k (u j) k
      := by rw [‹Function.update u k (u j) j = u j›, this]
    We have α (Function.update u k (u j)) = 0
      := ‹α is an alternating multilinear form› (Function.update u k (u j))
        ⟨j, k, ‹j ≠ k›, this⟩
    We have α (Function.update u k (a • u j)) = a ⋅ α (Function.update u k (u j))
      := α.homogeneity_in_each_slot u k a (u j)
    We have α (Function.update u k (u k + a • u j)) =
        α (Function.update u k (u k)) + α (Function.update u k (a • u j))
      := α.additivity_in_each_slot u k (u k) (a • u j)
    Then the desired result holds using Arta.Almanac.Functions.update_unchanged
      := by rw [← ‹∀ u : Fin n → Fin n → F, α u = g u› v, ‹v = Function.update u k (u k + a • u j)›, this,
        ‹α (Function.update u k (a • u j)) = a ⋅ α (Function.update u k (u j))›,
        ‹α (Function.update u k (u j)) = 0›, Arta.Almanac.Functions.update_unchanged, ‹∀ u : Fin n → Fin n → F, α u = g u›]; ring
  Then the desired result holds using repeated, swapped, scaled and added
    := ⟨repeated, swapped, scaled, added⟩

Theorem 9.57 determinant_row_column_operations (helpful results in evaluating determinants)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then the following hold:
    (a) (∃ j k : Fin n, j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)) → matrixDet A = 0;
    (b) ∀ j k : Fin n, j ≠ k →
      matrixDet A = -matrixDet (fun r c ↦ A (Equiv.swap j k r) c) ∧
      matrixDet A = -matrixDet (fun r c ↦ A r (Equiv.swap j k c));
    (c) ∀ k : Fin n, ∀ a : F,
      matrixDet (fun r c ↦ if c = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A ∧
      matrixDet (fun r c ↦ if r = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A;
    (d) ∀ j k : Fin n, j ≠ k → ∀ a : F,
      matrixDet (fun r c ↦ if c = k then A r c + a ⋅ A r j else A r c) = matrixDet A;
    (e) ∀ j k : Fin n, j ≠ k → ∀ a : F,
      matrixDet (fun r c ↦ if r = k then A r c + a ⋅ A j c else A r c) = matrixDet A.
Proof
  Choose α ∈ MultilinearForm (V := Fin n → F) n such that
      (α is an alternating multilinear form) ∧
        ∀ u : Fin n → Fin n → F, α u = matrixDet (fun j k ↦ u k j) using 9.45
    := determinant_alternating ‹0 < n›
  Define columnDet = fun u : Fin n → Fin n → F ↦ matrixDet (transpose u)
  We have ∀ u : Fin n → Fin n → F, α u = columnDet u, and call this columnValues
    := ‹(α is an alternating multilinear form) ∧ ∀ u : Fin n → Fin n → F, α u = matrixDet (fun j k ↦ u k j)›.2
  We claim that ∀ u : Fin n → Fin n → F, α u = matrixDet u, and call this rowValues
    Let u ∈ Fin n → Fin n → F
    By determinant_transpose, the desired result holds using columnValues
      := by rw [columnValues u]; exact determinant_transpose u ‹0 < n›
  We have α is an alternating multilinear form
    := ‹(α is an alternating multilinear form) ∧ ∀ u : Fin n → Fin n → F, α u = matrixDet (fun j k ↦ u k j)›.1
  We claim that (∃ j k : Fin n, j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)) → matrixDet A = 0, and call this repeated
    Suppose ∃ j k : Fin n, j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)
    Choose j, k ∈ Fin n such that j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)
      := this
    We have col A j = col A k ∨ row A j = row A k
      := ‹j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)›.2
    We consider the cases of this
    Case col A j = col A k
      By alternating_matrix_operations, the desired result holds using columnValues
        := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› columnValues (col A)).1
          ⟨j, k, ‹j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)›.1, this⟩
    Case row A j = row A k
      By alternating_matrix_operations, the desired result holds using rowValues
        := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› rowValues A).1
          ⟨j, k, ‹j ≠ k ∧ (col A j = col A k ∨ row A j = row A k)›.1, this⟩
  We claim that ∀ j k : Fin n, j ≠ k →
      matrixDet A = -matrixDet (fun r c ↦ A (Equiv.swap j k r) c) ∧
      matrixDet A = -matrixDet (fun r c ↦ A r (Equiv.swap j k c)), and call this swapped
    Let j, k ∈ Fin n
    Suppose j ≠ k
    By alternating_matrix_operations, matrixDet A = -matrixDet (fun r c ↦ A (Equiv.swap j k r) c), and call this rowSwap using rowValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› rowValues A).2.1 j k ‹j ≠ k›
    By alternating_matrix_operations, matrixDet A = -matrixDet (fun r c ↦ A r (Equiv.swap j k c)) using columnValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› columnValues (col A)).2.1 j k ‹j ≠ k›
    Then the desired result holds using rowSwap
      := ⟨rowSwap, this⟩
  We claim that ∀ k : Fin n, ∀ a : F,
      matrixDet (fun r c ↦ if c = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A ∧
      matrixDet (fun r c ↦ if r = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A, and call this scaled
    Let k ∈ Fin n
    Let a ∈ F
    By alternating_matrix_operations, matrixDet (fun r c ↦ if c = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A, and call this columnScale using columnValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› columnValues (col A)).2.2.1 k a
    By alternating_matrix_operations, matrixDet (fun r c ↦ if r = k then a ⋅ A r c else A r c) = a ⋅ matrixDet A using rowValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› rowValues A).2.2.1 k a
    Then the desired result holds using columnScale
      := ⟨columnScale, this⟩
  We claim that ∀ j k : Fin n, j ≠ k → ∀ a : F,
      matrixDet (fun r c ↦ if c = k then A r c + a ⋅ A r j else A r c) = matrixDet A, and call this addedColumns
    Let j, k ∈ Fin n
    Suppose j ≠ k
    Let a ∈ F
    By alternating_matrix_operations, the desired result holds using columnValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› columnValues (col A)).2.2.2 j k ‹j ≠ k› a
  We claim that ∀ j k : Fin n, j ≠ k → ∀ a : F,
      matrixDet (fun r c ↦ if r = k then A r c + a ⋅ A j c else A r c) = matrixDet A, and call this addedRows
    Let j, k ∈ Fin n
    Suppose j ≠ k
    Let a ∈ F
    By alternating_matrix_operations, the desired result holds using rowValues
      := (alternating_matrix_operations ‹0 < n› ‹α is an alternating multilinear form› rowValues A).2.2.2 j k ‹j ≠ k› a
  Then the desired result holds using repeated, swapped, scaled, addedColumns and addedRows
    := ⟨repeated, swapped, scaled, addedColumns, addedRows⟩


section InnerProducts

Throughout, let W be an inner product space over F.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 9.58 unitary_determinant_norm (unitary operators have determinant of absolute value one)
  Let S be a linear map from W to W.
  Suppose S is unitary.
  Then ‖det S‖ = 1.
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → W,
      IsOrthonormalBasis W e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional W›
  Choose e ∈ Fin n → W such that IsOrthonormalBasis W e
    := this
  We have S is unitary ↔ adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I using 7.53
    := (unitary_characterizations ‹IsFiniteDimensional W› ‹W ≠ {0}›
      S ‹IsOrthonormalBasis W e›).iff (i := 0) (j := 1)
      (by norm_num only [List.length_cons, List.length_nil])
      (by norm_num only [List.length_cons, List.length_nil])
  Hence adjoint S ⋅ S = I ∧ S ⋅ adjoint S = I
    := this.mp ‹IsUnitary S›
  By determinant_composition and determinant_identity, det (adjoint S) ⋅ det S = 1
    := by
      rw [← determinant_composition ‹IsFiniteDimensional W› (adjoint S) S, this.1]
      exact determinant_identity ‹IsFiniteDimensional W›
  By 9.56(c), det (adjoint S) = star (det S)
    := determinant_adjoint ‹IsFiniteDimensional W› ‹W ≠ {0}› S
  We have star (det S) ⋅ det S = 1
    := by rw [← this]; exact ‹det (adjoint S) ⋅ det S = 1›
  We have re (star (det S) ⋅ det S) = re (1 : F)
    := congrArg RCLike.re this
  We have ‖det S‖ ^ 2 = 1 using real_part_product_self and real_part_one
    := by rw [ScalarField.multiplicative_commutativity (star (det S)) (det S),
      real_part_product_self, real_part_one] at this; exact this
  We have 0 ≤ ‖det S‖ using Arta.Almanac.RealOrComplex.scalar_norm_nonnegative
    := Arta.Almanac.RealOrComplex.scalar_norm_nonnegative (det S)
  Then ‖det S‖ = 1
    := by nlinarith

Theorem 9.59 positive_determinant (positive operators have nonnegative determinant)
  Let T be a linear map from W to W.
  Suppose T is positive.
  Then im (det T) = 0 ∧ 0 ≤ re (det T).
Proof
  We have T is positive ↔ ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis W e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k) using 7.38
    := (positive_characterizations ‹IsFiniteDimensional W› ‹W ≠ {0}› T).iff
      (i := 0) (j := 2) (by norm_num only [List.length_cons, List.length_nil])
      (by norm_num only [List.length_cons, List.length_nil])
  Hence ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis W e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
    := this.mp ‹IsPositive T›
  Choose n ∈ ℕ such that ∃ e : Fin n → W,
      IsOrthonormalBasis W e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
    := this
  Choose e ∈ Fin n → W such that
      IsOrthonormalBasis W e ∧ (ℳ(T, e)) is diagonal ∧
        ∀ k, im (ℳ(T, e) k k) = 0 ∧ 0 ≤ re (ℳ(T, e) k k)
    := this
  We have e is a basis of W
    := ‹IsOrthonormalBasis W e ∧ diagonal_matrix (ℳ(T, e)) ∧
      ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.1.2
  By finite_dimension_positive and dim_eq_length, 0 < n
    := by
      rw [← dim_eq_length ‹IsBasis e Set.univ›]
      exact finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  We claim that ℳ(T, e) is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    We have j ≠ k
      := by omega
    Then ℳ(T, e) j k = 0
      := ‹IsOrthonormalBasis W e ∧ diagonal_matrix (ℳ(T, e)) ∧
        ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.1 j k this
  By 9.48, matrixDet ℳ(T, e) = ∏ k, ℳ(T, e) k k
    := determinant_upper_triangular ‹0 < n› this (fun _ ↦ rfl)
  By 9.53, det T = ∏ k, ℳ(T, e) k k
    := by
      rw [determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}› T ‹IsBasis e Set.univ›]
      exact this
  We have im (∏ k, ℳ(T, e) k k) = 0 ∧ 0 ≤ re (∏ k, ℳ(T, e) k k)
      using Arta.Almanac.RealOrComplex.product_real_nonnegative
    := Arta.Almanac.RealOrComplex.product_real_nonnegative
      ‹IsOrthonormalBasis W e ∧ diagonal_matrix (ℳ(T, e)) ∧
        ∀ k, RCLike.im (ℳ(T, e) k k) = 0 ∧ 0 ≤ RCLike.re (ℳ(T, e) k k)›.2.2
  Then im (det T) = 0 ∧ 0 ≤ re (det T)
    := by rw [‹det T = ∏ k, ℳ(T, e) k k›]; exact this

Theorem 9.60 determinant_singularValues (absolute determinant is the product of singular values)
  Let T be a linear map from W to W.
  Then im (det (adjoint T ⋅ T)) = 0 ∧
    0 ≤ re (det (adjoint T ⋅ T)) ∧
    ‖det T‖ = √(re (det (adjoint T ⋅ T))) ∧
    √(re (det (adjoint T ⋅ T))) = ∏ k, singularValues T k.
Proof
  By determinant_composition and 9.56(c),
      det (adjoint T ⋅ T) = star (det T) ⋅ det T,
      and call this determinantSquare
    := by rw [determinant_composition ‹IsFiniteDimensional W›,
      determinant_adjoint ‹IsFiniteDimensional W› ‹W ≠ {0}›]
  By imaginary_part_product_self,
      im (det (adjoint T ⋅ T)) = 0, and call this realDeterminant using determinantSquare
    := by rw [determinantSquare, ScalarField.multiplicative_commutativity (star (det T)) (det T)];
          exact imaginary_part_product_self (det T)
  By real_part_product_self,
      re (det (adjoint T ⋅ T)) = ‖det T‖ ^ 2,
      and call this squareDeterminant using determinantSquare
    := by rw [determinantSquare, ScalarField.multiplicative_commutativity (star (det T)) (det T)];
          exact real_part_product_self (det T)
  We have 0 ≤ re (det (adjoint T ⋅ T)) using squareDeterminant
    := by rw [squareDeterminant]; positivity
  By scalar_norm_nonnegative, 0 ≤ ‖det T‖
    := scalar_norm_nonnegative (det T)
  By Arta.Almanac.Reals.nonnegative_square_root,
      ‖det T‖ = √(re (det (adjoint T ⋅ T))), and call this squareRoot
      using squareDeterminant
    := by rw [squareDeterminant]; exact (Arta.Almanac.Reals.nonnegative_square_root this).symm
  By singular_values_eigenbasis, choose e ∈ Fin (dim W) → W such that
      IsOrthonormalBasis W e ∧
      ∀ k, (adjoint T ⋅ T) (e k) = (singularValues T k : F) ^ 2 • e k,
      and call this eigenbasis
    := singular_values_eigenbasis ‹IsFiniteDimensional W› T
  By diagonal_matrix_criterion, (ℳ(adjoint T ⋅ T, e)) is diagonal ∧
      ∀ k, ℳ(adjoint T ⋅ T, e) k k = (singularValues T k) ^ 2,
      and call this diagonal using eigenbasis
    := (diagonal_matrix_criterion _ _ eigenbasis.1.2).mpr eigenbasis.2
  We claim that ℳ(adjoint T ⋅ T, e) is upper triangular
    Let j, k ∈ Fin (dim W)
    Suppose k < j
    We have j ≠ k
      := by omega
    Then the desired result holds using diagonal
      := diagonal.1 j k this
  By finite_dimension_positive, 0 < dim W
    := finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 9.48, matrixDet ℳ(adjoint T ⋅ T, e) = ∏ k, (singularValues T k : F) ^ 2
      using diagonal
    := determinant_upper_triangular this
      ‹upper_triangular_matrix (ℳ(adjoint T ⋅ T, e))› diagonal.2
  By 9.53, det (adjoint T ⋅ T) = ∏ k, (singularValues T k : F) ^ 2
      using eigenbasis
    := by
      rw [determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}›
        (adjoint T ⋅ T) eigenbasis.1.2]
      exact this
  By 7.65, ∀ k, 0 ≤ singularValues T k
    := ((singularValues_spec T).1 ‹IsFiniteDimensional W›).1
  By nonnegative_product_squares, 0 ≤ ∏ k, singularValues T k ∧
      re (∏ k, (singularValues T k : F) ^ 2) = (∏ k, singularValues T k) ^ 2
    := nonnegative_product_squares this
  We have re (det (adjoint T ⋅ T)) = (∏ k, singularValues T k) ^ 2
    := by rw [‹det (adjoint T ⋅ T) = ∏ k, (singularValues T k : F) ^ 2›]; exact this.2
  By Arta.Almanac.Reals.nonnegative_square_root,
      √(re (det (adjoint T ⋅ T))) = ∏ k, singularValues T k
    := by
      rw [this]
      exact Arta.Almanac.Reals.nonnegative_square_root
        ‹0 ≤ ∏ k, singularValues T k ∧
          RCLike.re (∏ k, (singularValues T k : F) ^ 2) = (∏ k, singularValues T k) ^ 2›.1
  Then the desired result holds using realDeterminant and squareRoot
    := ⟨realDeterminant, ‹0 ≤ RCLike.re (det (adjoint T ⋅ T))›, squareRoot, this⟩

end InnerProducts

Theorem singular_image_volume_zero
  Let U be an inner product space over ℝ.
  Suppose U is finite-dimensional.
  Suppose U ≠ {0}.
  Let T be a linear map from U to U.
  Suppose ¬ (T is invertible).
  Let Ω ⊆ U.
  Then volume (T '' Ω) = 0.
Proof
  By singular_positive_list, choose s ∈ Fin (dim (range T)) → ℝ such that
      s lists the positive singular values of T, and call this positiveValues
    := singular_positive_list ‹IsFiniteDimensional U› ‹U ≠ {0}›
      ‹IsFiniteDimensional U› ‹U ≠ {0}› T
  By 7.70, choose e ∈ Fin (dim (range T)) → U and f ∈ Fin (dim (range T)) → U such that
      e is orthonormal ∧ f is orthonormal ∧
      ∀ v : U, T v = ∑ k, (s k ⋅ ⟪v, e k⟫) • f k,
      and call this decomposition using positiveValues
    := singular_value_decomposition ‹IsFiniteDimensional U› ‹U ≠ {0}›
      ‹IsFiniteDimensional U› ‹U ≠ {0}› positiveValues
  We claim that ∀ k, 0 ≤ s k
    Let k ∈ Fin (dim (range T))
    We have 0 < s k using positiveValues
      := positiveValues.1 k
    Then 0 ≤ s k
      := by linarith
  By singular_extend_decomposition, choose m, t, E, G such that
      (∀ k, 0 ≤ t k) ∧ IsOrthonormalBasis (F := ℝ) U E ∧
      IsOrthonormalBasis (F := ℝ) U G ∧
      ∀ v : U, T v = ∑ k, (t k ⋅ ⟪v, E k⟫) • G k,
      and call this fullDecomposition using decomposition
    := singular_extend_decomposition ‹IsFiniteDimensional U›
      this decomposition.1 decomposition.2.1 decomposition.2.2
  By dim_eq_length, m = dim U using fullDecomposition
    := (dim_eq_length fullDecomposition.2.1.2).symm
  Substituting (dim U) for m
    := this
  By volume_coordinate_equivalence, choose c ∈ U ≃ (Fin (dim U) → ℝ) such that
      ∀ v k, c v k = ⟪v, E k⟫, and call this domainCoordinates using fullDecomposition
    := volume_coordinate_equivalence fullDecomposition.2.1
  By volume_coordinate_equivalence, choose d ∈ U ≃ (Fin (dim U) → ℝ) such that
      ∀ v k, d v k = ⟪v, G k⟫, and call this imageCoordinates using fullDecomposition
    := volume_coordinate_equivalence fullDecomposition.2.2.1
  Define D = fun x : Fin (dim U) → ℝ ↦ fun k ↦ t k ⋅ x k
  We claim that ∀ v : U, ∀ k, d (T v) k = t k ⋅ c v k, and call this diagonalCoordinates
    Let v ∈ U
    Let k ∈ Fin (dim U)
    By domainCoordinates, imageCoordinates, fullDecomposition and singular_orthonormal_coordinate,
        d (T v) k = t k ⋅ c v k
      := by rw (transparency := .default) [imageCoordinates, fullDecomposition.2.2.2 v,
        singular_orthonormal_coordinate (F := ℝ) _ k fullDecomposition.2.2.1.1, domainCoordinates]; exact rfl
  We claim that (∏ k, t k) = 0, and call this zeroProduct
    Suppose not
    We claim that ∀ k, t k ≠ 0, and call this nonzeroFactors
      Let k ∈ Fin (dim U)
      Suppose t k = 0
      By Arta.Almanac.FiniteSums.product_is_zero, (∏ k, t k) = 0
        := Arta.Almanac.FiniteSums.product_is_zero this
      This is a contradiction
    We claim that T is injective
      Let x, y ∈ U
      Suppose T x = T y
      We claim that ∀ k, c x k = c y k
        Let k ∈ Fin (dim U)
        We have d (T x) k = d (T y) k
          := congrArg (fun v ↦ d v k) ‹T x = T y›
        We have t k ⋅ c x k = t k ⋅ c y k using diagonalCoordinates
          := by rw [← diagonalCoordinates, ← diagonalCoordinates]; exact this
        By nonzeroFactors, t k ≠ 0
          := nonzeroFactors k
        By nonzero_product_cancel, c x k = c y k
          := nonzero_product_cancel this ‹t k ⋅ c x k = t k ⋅ c y k›
      We have c x = c y
        := funext this
      By Arta.Almanac.Functions.equivalence_equal, x = y
        := (Arta.Almanac.Functions.equivalence_equal c x y).mp this
    We have (T is invertible) ↔ T is injective using 3.65
      := (invertible_injective_surjective ‹IsFiniteDimensional U›
        ‹IsFiniteDimensional U› rfl T).iff (i := 0) (j := 1)
        (by norm_num only [List.length_cons, List.length_nil])
        (by norm_num only [List.length_cons, List.length_nil])
    Hence T is invertible
      := this.mpr ‹Injective T›
    This is a contradiction
  We claim that d '' (T '' Ω) ⊆ D '' (c '' Ω)
    Let y ∈ d '' (T '' Ω)
    Choose w ∈ T '' Ω such that d w = y, and call this outerImage
      := ‹y ∈ d '' (T '' Ω)›
    Choose v ∈ Ω such that T v = w, and call this innerImage using outerImage
      := outerImage.1
    We have d (T v) = D (c v) using diagonalCoordinates
      := funext (fun k ↦ diagonalCoordinates v k)
    We have D (c v) = y using outerImage and innerImage
      := by rw [← this, innerImage.2]; exact outerImage.2
    Then y ∈ D '' (c '' Ω) using innerImage
      := ⟨c v, ⟨v, innerImage.1, rfl⟩, this⟩
  We claim that D '' (c '' Ω) ⊆ d '' (T '' Ω)
    Let y ∈ D '' (c '' Ω)
    Choose x ∈ c '' Ω such that D x = y, and call this outerImage
      := ‹y ∈ D '' (c '' Ω)›
    Choose v ∈ Ω such that c v = x, and call this innerImage using outerImage
      := outerImage.1
    We have d (T v) = D (c v) using diagonalCoordinates
      := funext (fun k ↦ diagonalCoordinates v k)
    We have d (T v) = y using outerImage and innerImage
      := by rw [this, innerImage.2]; exact outerImage.2
    Then y ∈ d '' (T '' Ω) using innerImage
      := ⟨T v, ⟨v, innerImage.1, rfl⟩, this⟩
  By Arta.Almanac.Sets.subset_antisymm, d '' (T '' Ω) = D '' (c '' Ω)
    := Arta.Almanac.Sets.subset_antisymm ‹d '' (T '' Ω) ⊆ D '' (c '' Ω)› this
  By Arta.Almanac.Volume.diagonal_image,
      MeasureTheory.volume (d '' (T '' Ω)) = ENNReal.ofReal (∏ k, t k) ⋅ MeasureTheory.volume (c '' Ω)
      using fullDecomposition
    := by rw [this]; exact Arta.Almanac.Volume.diagonal_image (c '' Ω) fullDecomposition.1
  By volume_in_coordinates, volume (T '' Ω) =
      ENNReal.ofReal (∏ k, t k) ⋅ MeasureTheory.volume (c '' Ω) using fullDecomposition and imageCoordinates
    := by rw [volume_in_coordinates fullDecomposition.2.2.1 imageCoordinates (T '' Ω)]; exact this
  Then volume (T '' Ω) = 0, as desired using zeroProduct and Arta.Almanac.ExtendedReals.of_real_zero_multiply
    := by rw [this, zeroProduct]; exact Arta.Almanac.ExtendedReals.of_real_zero_multiply _

Theorem 9.61 determinant_volume (an operator changes volume by the absolute value of its determinant)
  Let n ∈ ℕ.
  Suppose 0 < n.
  Let T be a linear map from (Fin n → ℝ) to (Fin n → ℝ).
  Let Ω ⊆ (Fin n → ℝ).
  Then volume (T '' Ω) = ENNReal.ofReal ‖det T‖ ⋅ volume Ω.
Proof
  By coordinate_dimension, (Set.univ : Set (Fin n → ℝ)) is finite-dimensional
    := (coordinate_dimension (F := ℝ) n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → ℝ)) ≠ {0}
    := coordinate_nonzero ‹0 < n›
  We consider the cases of T is invertible
  Case T is invertible
    By 7.111, volume (T '' Ω) = ENNReal.ofReal (∏ k, singularValues T k) ⋅ volume Ω
      := volume_image ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
        ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› ‹IsInvertible T› Ω
    By 9.60, 0 ≤ re (det (adjoint T ⋅ T)) ∧
        ‖det T‖ = √(re (det (adjoint T ⋅ T)))
      := ⟨(determinant_singularValues ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
          ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› T).2.1,
        (determinant_singularValues ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
          ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› T).2.2.1⟩
    By 9.60, ‖det T‖ = ∏ k, singularValues T k
      := by
        rw [this.2]
        exact (determinant_singularValues ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
          ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› T).2.2.2
    Then volume (T '' Ω) = ENNReal.ofReal ‖det T‖ ⋅ volume Ω
      := by rw [this]; exact ‹volume (T '' Ω) = ENNReal.ofReal (∏ k, singularValues T k) ⋅ volume Ω›
  Case ¬ (T is invertible)
    We claim that det T = 0
      Suppose not
      By 9.50, T is invertible
        := (invertible_iff_det_ne_zero ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
          ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› T).1.mpr this
      This is a contradiction
    By singular_image_volume_zero, volume (T '' Ω) = 0
      := singular_image_volume_zero ‹IsFiniteDimensional (Set.univ : Set (Fin n → ℝ))›
        ‹(Set.univ : Set (Fin n → ℝ)) ≠ {0}› ‹¬ IsInvertible T› Ω
    Then the desired result holds using scalar_norm_zero and Arta.Almanac.ExtendedReals.of_real_zero_multiply
      := by rw [this, ‹det T = 0›, (scalar_norm_zero (a := (0 : ℝ))).mpr rfl];
            exact (Arta.Almanac.ExtendedReals.of_real_zero_multiply _).symm

Theorem combination_subtract
  Let n ∈ ℕ and e : Fin n → V and a, b : Fin n → F.
  Then (∑ k, (a k - b k) • e k) = (∑ k, a k • e k) - ∑ k, b k • e k.
Proof
  We claim that ∀ k, (a k - b k) • e k = a k • e k - b k • e k
    Let k ∈ Fin n
    By scalar_sub_smul, the desired result holds
      := scalar_sub_smul (a k) (b k) (e k)
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_subtract
    := by
      rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)]
      exact Arta.Almanac.FiniteSums.sum_subtract Finset.univ _ _

Theorem combination_coordinate_scalar
  Let n ∈ ℕ and e : Fin n → V and k ∈ Fin n and z ∈ F.
  Then (∑ j, (if j = k then z else 0) • e j) = z • e k.
Proof
  We claim that ∀ j, (if j = k then z else 0) • e j = if j = k then z • e k else 0
    Let j ∈ Fin n
    We consider the cases of j = k
    Case j = k
      Because j = k, z • e j = z • e k
        := by rw [‹j = k›]
    Case j ≠ k
      By zero_smul, the desired result holds
        := zero_smul (e j)
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single
    := by
      rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
      exact Arta.Almanac.FiniteSums.sum_single k (z • e k)

Theorem matrix_shift
  Let T be a linear map from V to V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Let z ∈ F.
  Then ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - ℳ(T, e) j k.
Proof
  Define S = z • I (V := V) - T
  Define B = fun j k ↦ (if j = k then z else 0) - ℳ(T, e) j k
  We claim that ∀ k, S (e k) = ∑ j, B j k • e j
    Let k ∈ Fin n
    Define a = fun j ↦ if j = k then z else 0
    Define b = fun j ↦ ℳ(T, e) j k
    By combination_subtract, (∑ j, B j k • e j) = (∑ j, a j • e j) - ∑ j, b j • e j
      := combination_subtract e a b
    By combination_coordinate_scalar, (∑ j, a j • e j) = z • e k
      := combination_coordinate_scalar e k z
    By matrixOf_equation, T (e k) = ∑ j, b j • e j
      := matrixOf_equation T ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› k
    We have (∑ j, B j k • e j) = z • e k - T (e k)
      := by rw [‹(∑ j, B j k • e j) = (∑ j, a j • e j) - ∑ j, b j • e j›,
        ‹(∑ j, a j • e j) = z • e k›, ← this]
    By map_sub_apply, map_smul_apply and I, the desired result holds
      := by simp only [S, map_sub_apply, map_smul_apply, map_id_spec]; exact this.symm
  By matrixOf_characterization, B = ℳ(z • I - T, e)
    := matrixOf_characterization (T := z • I - T) ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› this
  Then ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - ℳ(T, e) j k
    := this.symm

section ComplexCharacteristic

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 9.62 det_shift_eigenvalues (complex characteristic polynomial equals determinant of the shifted operator)
  Let T be a linear map from W to W.
  Let m ∈ ℕ and μ : Fin m → ℂ.
  Suppose μ lists the distinct eigenvalues of T.
  Then ∀ z : ℂ, det (z • I - T) = ∏ k, (z - μ k) ^ eigenvalueMultiplicity T (μ k).
Proof
  Choose n ∈ ℕ such that ∃ e : Fin n → W,
      e is a basis of W ∧ (ℳ(T, e)) is upper triangular using 5.47
    := complex_upper_triangular ‹IsFiniteDimensional W› T
  Choose e ∈ Fin n → W such that e is a basis of W ∧ (ℳ(T, e)) is upper triangular
    := this
  By finite_dimension_positive and dim_eq_length, 0 < n
    := by
      rw [← dim_eq_length ‹IsBasis e Set.univ ∧ upper_triangular_matrix (ℳ(T, e))›.1]
      exact finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  Let z ∈ ℂ
  Define g = fun a : ℂ ↦ z - a
  By matrix_shift, ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - ℳ(T, e) j k,
      and call this shiftedMatrix
    := matrix_shift T ‹IsBasis e Set.univ ∧ upper_triangular_matrix (ℳ(T, e))›.1 z
  We claim that ℳ(z • I - T, e) is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    We have j ≠ k
      := by omega
    We have ℳ(T, e) j k = 0
      := ‹IsBasis e Set.univ ∧ upper_triangular_matrix (ℳ(T, e))›.2 j k ‹k < j›
    Then the desired result holds using shiftedMatrix and difference_zero
      := by
        simp only [shiftedMatrix, ite_eq_right ‹j ≠ k›, this]
        exact (difference_zero (F := ℂ) 0 0).mpr rfl
  We claim that ∀ k, ℳ(z • I - T, e) k k = g (ℳ(T, e) k k)
    Let k ∈ Fin n
    Then the desired result holds using shiftedMatrix
      := by simp only [shiftedMatrix, g, ite_true]
  By 9.48, matrixDet ℳ(z • I - T, e) = ∏ k, g (ℳ(T, e) k k)
    := determinant_upper_triangular ‹0 < n› ‹upper_triangular_matrix (ℳ(z • I - T, e))› this
  By 9.53, det (z • I - T) = ∏ k, g (ℳ(T, e) k k)
    := by
      rw [determinant_matrix ‹IsFiniteDimensional W› ‹W ≠ {0}›
        (z • I - T) ‹IsBasis e Set.univ ∧ upper_triangular_matrix (ℳ(T, e))›.1]
      exact this
  By eigenvalue_diagonal_product, the desired result holds
    := by
      rw [this]
      exact eigenvalue_diagonal_product ‹IsFiniteDimensional W›
        ‹W ≠ {0}› ‹μ lists the distinct eigenvalues of T›
        ‹IsBasis e Set.univ ∧ upper_triangular_matrix (ℳ(T, e))› g

end ComplexCharacteristic

Definition 9.63 determinantCharacteristicPolynomial (characteristic polynomial)
  Let T be a linear map from V to V.
  Define determinantCharacteristicPolynomial T = fun z : F ↦ det (z • I - T).

Theorem matrixOperator_coordinates
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Then ℳ(matrixOperator A, col (identity_matrix n)) = A.
Proof
  By matrix_linear_action, choose S ∈ LinearMap (Fin n → F) (Fin n → F) such that
      (∀ v, S v = matrix_vec A v) ∧ ℳ(S, col (identity_matrix n)) = A,
      and call this representation
    := matrix_linear_action A
  By matrixOperator, S = matrixOperator A using representation
    := matrixOperator_unique A S representation.1
  Then the desired result holds using representation
    := by rw [← this]; exact representation.2

Theorem shifted_permutation_coefficients
  Let n ∈ ℕ and A : Fin n → Fin n → F and σ ∈ Permutation n.
  Suppose σ.val ≠ id.
  Then ∃ a : Fin (n + 1) → F,
    (∀ z : F, permutationSign σ.val ⋅
      (∏ k, ((if σ.val k = k then z else 0) - A (σ.val k) k)) =
      ∑ j, a j ⋅ z ^ j.val) ∧ a (Fin.last n) = 0 ∧
      ∀ j : Fin (n + 1), j.val + 1 = n → a j = 0.
Proof
  By Arta.Almanac.FiniteSums.bijection_moves_up, choose i ∈ Fin n such that i < σ.val i
    := Arta.Almanac.FiniteSums.bijection_moves_up σ.property ‹σ.val ≠ id›
  Define j = σ.val i
  We have i ≠ j
    := by omega
  We claim that σ.val j ≠ j
    Suppose σ.val j = j
    We have σ.val j = σ.val i
      := this
    We have j = i
      := σ.property.1 this
    This is a contradiction
  Define fixed = fun k : Fin n ↦ σ.val k = k
  Define moved = fun k : Fin n ↦ ¬ fixed k
  Define S = Finset.univ.filter fixed
  Define m = S.card
  By Arta.Almanac.FiniteSets.filter_card_two_excluded, m + 2 ≤ n
    := by
      unfold m S
      exact Arta.Almanac.FiniteSets.filter_card_two_excluded (P := fixed) ‹i ≠ j›
        (by omega) ‹σ.val j ≠ j›
  By Arta.Almanac.FiniteSets.enumerate_finset, Nonempty (Fin m ≃ S)
    := Arta.Almanac.FiniteSets.enumerate_finset (s := S) rfl
  Define e = Classical.choice this
  Define μ = fun k : Fin m ↦ A (e k).val (e k).val
  Define c = permutationSign σ.val ⋅
    ∏ k ∈ Finset.univ.filter moved, -A (σ.val k) k
  We claim that ∀ z : F, permutationSign σ.val ⋅
      (∏ k, ((if σ.val k = k then z else 0) - A (σ.val k) k)) =
      c ⋅ ∏ k, (z - μ k), and call this factorization
    Let z ∈ F
    Define g = fun k : Fin n ↦ (if σ.val k = k then z else 0) - A (σ.val k) k
    We claim that ∀ k ∈ S, g k = z - A k k
      Let k ∈ S
      By Arta.Almanac.FiniteSets.member_filter, σ.val k = k
        := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ) (p := fixed) (x := k)).mp ‹k ∈ S›).2
      Then g k = z - A k k
        := by simp only [g, this, ite_true]
    By Arta.Almanac.FiniteSums.product_equal, (∏ k ∈ S, g k) = ∏ k ∈ S, (z - A k k)
      := Arta.Almanac.FiniteSums.product_equal this
    By Arta.Almanac.FiniteSums.product_enumeration, (∏ k ∈ S, g k) = ∏ k, (z - μ k)
      := by rw [this]; exact (Arta.Almanac.FiniteSums.product_enumeration e (fun k ↦ z - A k k)).symm
    We claim that ∀ k ∈ Finset.univ.filter moved, g k = -A (σ.val k) k
      Let k ∈ Finset.univ.filter moved
      By Arta.Almanac.FiniteSets.member_filter, σ.val k ≠ k
        := ((Arta.Almanac.FiniteSets.member_filter (S := Finset.univ) (p := moved) (x := k)).mp
          ‹k ∈ Finset.univ.filter moved›).2
      Then g k = -A (σ.val k) k
        := by simp only [g, ite_eq_right this]; ring
    By Arta.Almanac.FiniteSums.product_equal,
        (∏ k ∈ Finset.univ.filter moved, g k) =
        ∏ k ∈ Finset.univ.filter moved, -A (σ.val k) k
      := Arta.Almanac.FiniteSums.product_equal this
    By Arta.Almanac.FiniteSums.product_partition, the desired result holds
      := by rw [Arta.Almanac.FiniteSums.product_partition (P := fixed) Finset.univ g,
        ‹(∏ k ∈ S, g k) = ∏ k, (z - μ k)›, this]; unfold c; ring
  By linear_factors_coefficients, choose b ∈ Fin (m + 1) → F such that
      (∀ z : F, (∏ k, (z - μ k)) = ∑ j, b j ⋅ z ^ j.val) ∧
      b (Fin.last m) = 1 ∧ ∀ j : Fin (m + 1), j.val + 1 = m → b j = -(∑ k, μ k),
      and call this coefficients
    := linear_factors_coefficients μ
  Define a = fun j : Fin (n + 1) ↦ c ⋅ Arta.Almanac.FiniteSets.padFinite b (n + 1) j
  We claim that ∀ z : F, permutationSign σ.val ⋅
      (∏ k, ((if σ.val k = k then z else 0) - A (σ.val k) k)) =
      ∑ j, a j ⋅ z ^ j.val, and call this expansion
    Let z ∈ F
    By Arta.Almanac.FiniteSums.sum_padFinite,
        (∑ j : Fin (n + 1), Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val) =
        ∑ j, b j ⋅ z ^ j.val
      := Arta.Almanac.FiniteSums.sum_padFinite (a := b) (f := fun d ↦ z ^ d) (by omega)
    We claim that ∀ j : Fin (n + 1), a j ⋅ z ^ j.val =
        c ⋅ (Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val)
      Let j ∈ Fin (n + 1)
      By the definition of a, a j ⋅ z ^ j.val = c ⋅ (Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val)
        := by rw [a_def]; ring
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.mul_sum,
        (∑ j, a j ⋅ z ^ j.val) =
        c ⋅ ∑ j : Fin (n + 1), Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val
      := by
        rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
        exact (Arta.Almanac.FiniteSums.mul_sum (S := Finset.univ)
          (f := fun j ↦ Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val) (a := c)).symm
    Then the desired result holds using factorization and coefficients
      := by rw [factorization, this,
        ‹(∑ j : Fin (n + 1), Arta.Almanac.FiniteSets.padFinite b (n + 1) j ⋅ z ^ j.val) =
          ∑ j, b j ⋅ z ^ j.val›, coefficients.1 z]
  We claim that ∀ j : Fin (n + 1), n ≤ j.val + 1 → a j = 0, and call this highestZero
    Let j ∈ Fin (n + 1)
    Suppose n ≤ j.val + 1
    By Arta.Almanac.FiniteSets.padFinite_zero, Arta.Almanac.FiniteSets.padFinite b (n + 1) j = 0
      := Arta.Almanac.FiniteSets.padFinite_zero (a := b) (by omega)
    Then a j = 0
      := by unfold a; rw [this]; ring
  We have a (Fin.last n) = 0 using highestZero
    := highestZero (Fin.last n) (by simp only [Fin.val_last]; omega)
  We claim that ∀ j : Fin (n + 1), j.val + 1 = n → a j = 0
    Let j ∈ Fin (n + 1)
    Suppose j.val + 1 = n
    Then a j = 0 using highestZero
      := highestZero j (by omega)
  Take a
  Then the desired result holds using expansion
    := ⟨expansion, ‹a (Fin.last n) = 0›, this⟩

Theorem matrix_shift_coefficients
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then ∃ a : Fin (n + 1) → F,
    (∀ z : F, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) =
      ∑ j, a j ⋅ z ^ j.val) ∧ a (Fin.last n) = 1 ∧
      ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ k, A k k).
Proof
  We have (id : Fin n → Fin n) is a permutation
    := ⟨fun _ _ h ↦ h, fun k ↦ ⟨k, rfl⟩⟩
  Choose ι ∈ Permutation n such that ι.val = id, and call this identityPermutation
    := ⟨⟨id, this⟩, rfl⟩
  Define term = fun σ : Permutation n ↦ fun z : F ↦
    permutationSign σ.val ⋅ ∏ k, ((if σ.val k = k then z else 0) - A (σ.val k) k)
  Define diagonal = fun k : Fin n ↦ A k k
  We claim that ∀ σ : Permutation n, ∃ a : Fin (n + 1) → F,
      (∀ z : F, term σ z = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last n) = (if σ = ι then 1 else 0) ∧
      ∀ j : Fin (n + 1), j.val + 1 = n → a j = if σ = ι then -(∑ k, A k k) else 0
    Let σ ∈ Permutation n
    We consider the cases of σ = ι
    Case σ = ι
      By linear_factors_coefficients, choose a ∈ Fin (n + 1) → F such that
          (∀ z : F, (∏ k, (z - diagonal k)) = ∑ j, a j ⋅ z ^ j.val) ∧
          a (Fin.last n) = 1 ∧
          ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ k, diagonal k),
          and call this identityCoefficients
        := linear_factors_coefficients diagonal
      We claim that ∀ z : F, term σ z = ∑ j, a j ⋅ z ^ j.val
        Let z ∈ F
        We claim that ∀ k : Fin n,
            (if σ.val k = k then z else 0) - A (σ.val k) k = z - diagonal k
          Let k ∈ Fin n
          Then the desired result holds using identityPermutation
            := by simp only [‹σ = ι›, identityPermutation, id_eq, ite_true]; exact rfl
        By Arta.Almanac.FiniteSums.product_equal,
            (∏ k, ((if σ.val k = k then z else 0) - A (σ.val k) k)) = ∏ k, (z - diagonal k),
            and call this identityProduct
          := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ this k)
        By permutation_identity_sign, term σ z = ∏ k, (z - diagonal k) using identityPermutation and identityProduct
          := by unfold term; rw [identityProduct, ‹σ = ι›, identityPermutation, permutation_identity_sign];
                norm_num [ScalarField.multiplicative_identity]
        Then the desired result holds using identityCoefficients
          := by rw [this]; exact identityCoefficients.1 z
      Take a
      Then the desired result holds using identityCoefficients
        := ⟨this, identityCoefficients.2.1, identityCoefficients.2.2⟩
    Case σ ≠ ι
      We claim that σ.val ≠ id
        Suppose σ.val = id
        We have σ.val = ι.val using identityPermutation
          := this.trans identityPermutation.symm
        We have σ = ι
          := Subtype.ext this
        This is a contradiction
      By shifted_permutation_coefficients, choose a ∈ Fin (n + 1) → F such that
          (∀ z : F, term σ z = ∑ j, a j ⋅ z ^ j.val) ∧ a (Fin.last n) = 0 ∧
          ∀ j : Fin (n + 1), j.val + 1 = n → a j = 0,
          and call this otherCoefficients
        := shifted_permutation_coefficients (A := A) this
      Take a
      Then the desired result holds using otherCoefficients
        := otherCoefficients
  Choose a ∈ Permutation n → Fin (n + 1) → F such that ∀ σ,
      (∀ z : F, term σ z = ∑ j, a σ j ⋅ z ^ j.val) ∧
      a σ (Fin.last n) = (if σ = ι then 1 else 0) ∧
      ∀ j : Fin (n + 1), j.val + 1 = n → a σ j = if σ = ι then -(∑ k, A k k) else 0,
      and call this coefficients
    := Classical.axiomOfChoice this
  Define b = fun j : Fin (n + 1) ↦ ∑ σ, a σ j
  We claim that ∀ z : F, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) =
      ∑ j, b j ⋅ z ^ j.val, and call this expansion
    Let z ∈ F
    By 9.46, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) = ∑ σ, term σ z,
        and call this determinantExpansion
      := determinant_formula _ ‹0 < n›
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ σ, term σ z) = ∑ σ, ∑ j, a σ j ⋅ z ^ j.val using coefficients
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun σ _ ↦ (coefficients σ).1 z)
    By Arta.Almanac.FiniteSums.sum_exchange,
        (∑ σ, term σ z) = ∑ j, ∑ σ, a σ j ⋅ z ^ j.val
      := by rw [this]; exact Arta.Almanac.FiniteSums.sum_exchange _
    We claim that ∀ j : Fin (n + 1), (∑ σ, a σ j ⋅ z ^ j.val) = b j ⋅ z ^ j.val
      Let j ∈ Fin (n + 1)
      By Arta.Almanac.FiniteSums.sum_mul, the desired result holds
        := (Arta.Almanac.FiniteSums.sum_mul (S := Finset.univ) (f := fun σ ↦ a σ j) (a := z ^ j.val)).symm
    By Arta.Almanac.FiniteSums.sum_equal, (∑ σ, term σ z) = ∑ j, b j ⋅ z ^ j.val
      := by
        rw [‹(∑ σ, term σ z) = ∑ j, ∑ σ, a σ j ⋅ z ^ j.val›]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    Then the desired result holds using determinantExpansion
      := determinantExpansion.trans this
  By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single_value,
      (∑ σ, a σ (Fin.last n)) = 1 using coefficients
    := by
      rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun σ _ ↦ (coefficients σ).2.1)]
      exact Arta.Almanac.FiniteSums.sum_single_value ι 1
  Hence b (Fin.last n) = 1
    := this
  We claim that ∀ j : Fin (n + 1), j.val + 1 = n → b j = -(∑ k, A k k)
    Let j ∈ Fin (n + 1)
    Suppose j.val + 1 = n
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_single_value,
        (∑ σ, a σ j) = -(∑ k, A k k) using coefficients
      := by
        rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ)
          (fun σ _ ↦ (coefficients σ).2.2 j ‹j.val + 1 = n›)]
        exact Arta.Almanac.FiniteSums.sum_single_value ι (-(∑ k, A k k))
  Take b
  Then the desired result holds using expansion
    := ⟨expansion, ‹b (Fin.last n) = 1›, this⟩

Theorem matrixDet_scalar
  Let n ∈ ℕ and A : Fin n → Fin n → F and c ∈ F.
  Suppose 0 < n.
  Then matrixDet (fun j k ↦ c ⋅ A j k) = c ^ n ⋅ matrixDet A.
Proof
  We claim that ∀ σ : Permutation n,
      permutationSign σ.val ⋅ (∏ k, c ⋅ A (σ.val k) k) =
      c ^ n ⋅ (permutationSign σ.val ⋅ ∏ k, A (σ.val k) k)
    Let σ ∈ Permutation n
    By Arta.Almanac.FiniteSums.product_multiply and Arta.Almanac.FiniteSums.product_constant,
        (∏ k, c ⋅ A (σ.val k) k) = c ^ n ⋅ ∏ k, A (σ.val k) k
      := by rw [Arta.Almanac.FiniteSums.product_multiply,
        Arta.Almanac.FiniteSums.product_constant]
    Then permutationSign σ.val ⋅ (∏ k, c ⋅ A (σ.val k) k) = c ^ n ⋅ (permutationSign σ.val ⋅ ∏ k, A (σ.val k) k)
      := by rw [this]; ring
  By Arta.Almanac.FiniteSums.sum_equal,
      (∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, c ⋅ A (σ.val k) k) =
      ∑ σ : Permutation n, c ^ n ⋅ (permutationSign σ.val ⋅ ∏ k, A (σ.val k) k)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)
  By 9.46 and Arta.Almanac.FiniteSums.mul_sum, the desired result holds
    := by rw [determinant_formula _ ‹0 < n›, this,
      ← Arta.Almanac.FiniteSums.mul_sum, ← determinant_formula A ‹0 < n›]

Theorem basis_vector_coordinates
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then ∃ L : LinearMap V (Fin n → F), ∀ v, L v = vectorMatrix v e.
Proof
  Define standard = col (identity_matrix (F := F) n)
  By 3.4, ∃! L : LinearMap V (Fin n → F), ∀ k, L (e k) = standard k
    := linear_map_lemma standard ‹e is a basis of V›
  By Arta.Almanac.Logic.unique_exists, choose L ∈ LinearMap V (Fin n → F) such that
      ∀ k, L (e k) = standard k, and call this images
    := Arta.Almanac.Logic.unique_exists this
  Take L
  Let v ∈ V
  By vectorMatrix_equation, v = ∑ k, vectorMatrix v e k • e k
    := vectorMatrix_equation (x := v) (v := e) ‹e is a basis of V›
  We have L v = L (∑ k, vectorMatrix v e k • e k)
    := congrArg L this
  By linear_map_combination, L v = ∑ k, vectorMatrix v e k • L (e k)
    := by rw [this]; exact linear_map_combination L e (vectorMatrix v e)
  We claim that ∀ k, vectorMatrix v e k • L (e k) = vectorMatrix v e k • standard k
    Let k ∈ Fin n
    Then the desired result holds using images
      := by rw [images k]
  By Arta.Almanac.FiniteSums.sum_equal, L v = ∑ k, vectorMatrix v e k • standard k
    := by
      rw [‹L v = ∑ k, vectorMatrix v e k • L (e k)›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By Arta.Almanac.FiniteSums.coordinate_sum, the desired result holds
    := by rw [this]; exact Arta.Almanac.FiniteSums.coordinate_sum (vectorMatrix v e)

Theorem complexified_matrix_action
  Let n ∈ ℕ and f : F →+* ℂ and A : Fin n → Fin n → F and x ∈ Fin n → F.
  Then matrix_vec (fun j k ↦ f (A j k)) (fun k ↦ f (x k)) = fun j ↦ f (matrix_vec A x j).
Proof
  It suffices to show that ∀ j, matrix_vec (F := ℂ) (fun j k ↦ f (A j k)) (fun k ↦ f (x k)) j =
      f (matrix_vec A x j)
    := funext
  Let j ∈ Fin n
  We claim that ∀ k, f (A j k ⋅ x k) = f (A j k) ⋅ f (x k)
    Let k ∈ Fin n
    By scalar_embedding_multiply, the desired result holds
      := scalar_embedding_multiply f _ _
  By Arta.Almanac.FiniteSums.sum_equal, (∑ k, f (A j k ⋅ x k)) = ∑ k, f (A j k) ⋅ f (x k)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By scalar_embedding_sum, f (∑ k, A j k ⋅ x k) = ∑ k, f (A j k) ⋅ f (x k)
    := by rw [scalar_embedding_sum f (fun k ↦ A j k ⋅ x k)]; exact this
  Then matrix_vec (F := ℂ) (fun j k ↦ f (A j k)) (fun k ↦ f (x k)) j = f (matrix_vec A x j)
    := this.symm

Theorem matrixDet_embedding
  Let n ∈ ℕ and f : F →+* ℂ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then f (matrixDet A) = matrixDet (fun j k ↦ f (A j k)).
Proof
  Define term = fun σ : Permutation n ↦ permutationSign σ.val ⋅ ∏ k, A (σ.val k) k
  We claim that ∀ σ : Permutation n,
      f (term σ) = permutationSign σ.val ⋅ ∏ k, f (A (σ.val k) k)
    Let σ ∈ Permutation n
    By scalar_embedding_multiply, scalar_embedding_integer and scalar_embedding_product,
        the desired result holds
      := by unfold term; rw [scalar_embedding_multiply, scalar_embedding_integer, scalar_embedding_product]
  By Arta.Almanac.FiniteSums.sum_equal,
      (∑ σ, f (term σ)) = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, f (A (σ.val k) k)
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)
  By scalar_embedding_sum, f (∑ σ, term σ) =
      ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, f (A (σ.val k) k)
    := by rw [scalar_embedding_sum f term]; exact this
  By 9.46, the desired result holds
    := by rw (transparency := .default) [determinant_formula A ‹0 < n›, this, determinant_formula (F := ℂ) _ ‹0 < n›]; exact rfl

Theorem complex_matrix_characteristic
  Let n ∈ ℕ and A : Fin n → Fin n → ℂ.
  Suppose 0 < n.
  Then ∀ z : ℂ, characteristicPolynomial (matrixOperator A) z =
    matrixDet (fun j k ↦ (if j = k then z else 0) - A j k).
Proof
  Define S : LinearMap (F := ℂ) (Fin n → ℂ) (Fin n → ℂ) = matrixOperator A
  We have (Set.univ : Set (Fin n → ℂ)) is finite-dimensional, and call this finiteSpace using coordinate_dimension
    := (coordinate_dimension (F := ℂ) n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → ℂ)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  By finite_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ,
      μ lists the distinct eigenvalues of S using finiteSpace
    := finite_eigenvalue_list finiteSpace S
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of S, and call this eigenvalueList
    := this
  Let z ∈ ℂ
  By 8.26, characteristicPolynomial S z = ∏ k, (z - μ k) ^ eigenvalueMultiplicity S (μ k)
      using finiteSpace and eigenvalueList
    := (characteristicPolynomial_spec S).1 finiteSpace m μ eigenvalueList z
  By 9.62, characteristicPolynomial S z = det (z • I - S) using finiteSpace, nonzeroSpace and eigenvalueList
    := by rw [this]; exact (det_shift_eigenvalues finiteSpace nonzeroSpace eigenvalueList z).symm
  By coordinate_basis, (col (identity_matrix (F := ℂ) n)) is a basis of (Set.univ : Set (Fin n → ℂ))
    := coordinate_basis n
  By 9.53, det (z • I - S) = matrixDet ℳ(z • I - S, col (identity_matrix (F := ℂ) n))
      using finiteSpace and nonzeroSpace
    := determinant_matrix finiteSpace nonzeroSpace (z • I - S) this
  By matrix_shift and matrixOperator_coordinates, the desired result holds
    := by rw (transparency := .default) [‹characteristicPolynomial S z = det (z • I - S)›, this,
      matrix_shift S ‹IsBasis (col (identity_matrix (F := ℂ) n)) Set.univ› z, matrixOperator_coordinates]; exact rfl

Theorem embedded_linear_combination
  Let n, m ∈ ℕ and f : F →+* ℂ.
  Let L be a linear map from V to (Fin n → F).
  Let a : Fin m → F and v : Fin m → V and j ∈ Fin n.
  Then f (L (∑ i, a i • v i) j) = ∑ i, f (a i) ⋅ f (L (v i) j).
Proof
  Define images = fun i ↦ L (v i)
  By linear_map_combination, L (∑ i, a i • v i) = ∑ i, a i • L (v i)
    := linear_map_combination L v a
  Define evaluate = fun x : Fin n → F ↦ f (x j)
  We have f (L (∑ i, a i • v i) j) = f ((∑ i, a i • L (v i)) j)
    := congrArg evaluate ‹L (∑ i, a i • v i) = ∑ i, a i • L (v i)›
  By scalar_embedding_combination, the desired result holds
    := by rw [this]; exact scalar_embedding_combination f a images j

section CharacteristicPolynomials

Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

@[junk_condition]
Theorem determinant_characteristic_polynomial
  Let T be a linear map from V to V.
  Let q : F → F.
  Suppose q = determinantCharacteristicPolynomial T.
  Then q is a polynomial.
Proof
  Define n = dim V
  By basis_at_dimension, choose e ∈ Fin n → V such that e is a basis of V,
      and call this basis
    := basis_at_dimension ‹IsFiniteDimensional V›
  By finite_dimension_positive, 0 < n
    := finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  Define A = ℳ(T, e)
  We claim that ∀ z : F, q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k),
      and call this matrixPolynomial
    Let z ∈ F
    By 9.63, q z = det (z • I - T)
      := by rw [‹q = determinantCharacteristicPolynomial T›]; exact rfl
    By 9.53, q z = matrixDet ℳ(z • I - T, e) using basis
      := by
        rw [this]
        exact determinant_matrix ‹IsFiniteDimensional V›
          ‹V ≠ {0}› (z • I - T) basis
    By matrix_shift, ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - A j k
        using basis
      := matrix_shift T basis z
    Then q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k)
      := by rw [‹q z = matrixDet ℳ(z • I - T, e)›, this]
  By matrix_shift_coefficients, choose a ∈ Fin (n + 1) → F such that
      (∀ z : F, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last n) = 1 ∧ ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ k, A k k),
      and call this coefficients
    := matrix_shift_coefficients A ‹0 < n›
  We claim that ∀ z : F, q z = ∑ j, a j ⋅ z ^ j.val, and call this representation
    Let z ∈ F
    Then the desired result holds using matrixPolynomial and coefficients
      := by rw [matrixPolynomial z]; exact coefficients.1 z
  Then q is a polynomial, as desired using representation
    := ⟨n, a, representation⟩

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem 9.64 cayley_hamilton_real_or_complex (Cayley–Hamilton theorem)
  Let T be a linear map from V to V.
  Let q : F → F.
  Suppose q = determinantCharacteristicPolynomial T.
  Then q(T) = 0.
Proof
  By determinant_characteristic_polynomial, q is a polynomial
    := determinant_characteristic_polynomial ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹q = determinantCharacteristicPolynomial T›
  Define n = dim V
  By basis_at_dimension, choose e ∈ Fin n → V such that e is a basis of V,
      and call this basis
    := basis_at_dimension ‹IsFiniteDimensional V›
  By finite_dimension_positive, 0 < n
    := finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  Define A = ℳ(T, e)
  We claim that ∀ z : F, q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k),
      and call this matrixPolynomial
    Let z ∈ F
    By 9.63, q z = det (z • I - T)
      := by rw [‹q = determinantCharacteristicPolynomial T›]; exact rfl
    By 9.53, q z = matrixDet ℳ(z • I - T, e) using basis
      := by
        rw [this]
        exact determinant_matrix ‹IsFiniteDimensional V›
          ‹V ≠ {0}› (z • I - T) basis
    By matrix_shift, ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - A j k
        using basis
      := matrix_shift T basis z
    Then q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k)
      := by rw [‹q z = matrixDet ℳ(z • I - T, e)›, this]
  By matrix_shift_coefficients, choose a ∈ Fin (n + 1) → F such that
      (∀ z : F, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last n) = 1 ∧ ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ k, A k k),
      and call this coefficients
    := matrix_shift_coefficients A ‹0 < n›
  We claim that ∀ z : F, q z = ∑ j, a j ⋅ z ^ j.val, and call this representation
    Let z ∈ F
    Then the desired result holds using matrixPolynomial and coefficients
      := by rw [matrixPolynomial z]; exact coefficients.1 z
  By complex_scalar_embedding, choose f ∈ F →+* ℂ such that (f is injective) ∧
      ∀ x : ℝ, f x = x, and call this embedding
    := complex_scalar_embedding
  Define B = fun j k ↦ f (A j k)
  Define C : LinearMap (F := ℂ) (Fin n → ℂ) (Fin n → ℂ) = matrixOperator B
  Define aComplex = fun j : Fin (n + 1) ↦ f (a j)
  Define P = fun z : ℂ ↦ ∑ j, aComplex j ⋅ z ^ j.val
  We claim that ∀ z : F, P (f z) = f (q z), and call this scalarValues
    Let z ∈ F
    We claim that ∀ j : Fin (n + 1), f (a j ⋅ z ^ j.val) = f (a j) ⋅ f z ^ j.val
      Let j ∈ Fin (n + 1)
      By scalar_embedding_multiply and scalar_embedding_power, the desired result holds
        := by rw [scalar_embedding_multiply, scalar_embedding_power]
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ j, f (a j ⋅ z ^ j.val)) = P (f z)
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    By scalar_embedding_sum, P (f z) = f (∑ j, a j ⋅ z ^ j.val)
      := by rw [scalar_embedding_sum f (fun j ↦ a j ⋅ z ^ j.val)]; exact this.symm
    Then the desired result holds using representation
      := by rw [this, representation z]
  We claim that ∀ x : ℝ, P x = characteristicPolynomial C x,
      and call this realValues
    Let x ∈ ℝ
    Define shifted = fun j k ↦ (if j = k then (x : F) else 0) - A j k
    We claim that ∀ j k : Fin n, f (shifted j k) = (if j = k then (x : ℂ) else 0) - B j k
      Let j, k ∈ Fin n
      We consider the cases of j = k
      Case j = k
        By scalar_embedding_subtract, the desired result holds using embedding
          := by simp only [shifted, ite_eq_left ‹j = k›, scalar_embedding_subtract, embedding.2 x, B]
      Case j ≠ k
        By scalar_embedding_subtract and scalar_embedding_zero, the desired result holds
          := by simp only [shifted, ite_eq_right ‹j ≠ k›, scalar_embedding_subtract, scalar_embedding_zero, B]
    By Arta.Almanac.Functions.equal_two_variables,
        (fun j k ↦ f (shifted j k)) = fun j k ↦ (if j = k then (x : ℂ) else 0) - B j k,
        and call this shiftedEmbedding
      := Arta.Almanac.Functions.equal_two_variables this
    By matrixPolynomial, q x = matrixDet shifted
      := matrixPolynomial x
    Hence f (q x) = f (matrixDet shifted)
      := congrArg f this
    By matrixDet_embedding, f (q x) = matrixDet (fun j k ↦ f (shifted j k))
      := by rw [this]; exact matrixDet_embedding f shifted ‹0 < n›
    We have f (q x) = matrixDet (fun j k ↦ (if j = k then (x : ℂ) else 0) - B j k)
        using shiftedEmbedding
      := by rw [this, shiftedEmbedding]
    By complex_matrix_characteristic, f (q x) = characteristicPolynomial C x
      := by rw [this]; exact (complex_matrix_characteristic B ‹0 < n› x).symm
    We have P x = f (q x) using scalarValues and embedding
      := by rw [← embedding.2 x]; exact scalarValues x
    Then P x = characteristicPolynomial C x
      := this.trans ‹f (q x) = characteristicPolynomial C x›
  We have (Set.univ : Set (Fin n → ℂ)) is finite-dimensional, and call this finiteSpace using coordinate_dimension
    := (coordinate_dimension (F := ℂ) n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → ℂ)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  By 8.28, (characteristicPolynomial C) has degree (dim (Set.univ : Set (Fin n → ℂ)))
      using finiteSpace and nonzeroSpace
    := (characteristicPolynomial_degree_zeros finiteSpace nonzeroSpace C).1
  Choose b ∈ Fin (dim (Set.univ : Set (Fin n → ℂ)) + 1) → ℂ such that
      b (Fin.last (dim (Set.univ : Set (Fin n → ℂ)))) ≠ 0 ∧
      ∀ z : ℂ, characteristicPolynomial C z = ∑ j, b j ⋅ z ^ j.val,
      and call this complexCoefficients
    := this
  We have (characteristicPolynomial C) is a polynomial using complexCoefficients
    := ⟨dim (Set.univ : Set (Fin n → ℂ)), b, complexCoefficients.2⟩
  By finite_polynomial_sum, P is a polynomial
    := finite_polynomial_sum aComplex
  By complex_polynomials_equal_on_reals, P = characteristicPolynomial C using realValues
    := complex_polynomials_equal_on_reals this ‹PolynomialFunction (characteristicPolynomial C)› realValues
  By 8.29, P(C) = 0, and call this complexCayleyHamilton using finiteSpace and nonzeroSpace
    := cayley_hamilton finiteSpace nonzeroSpace this
  By basis_vector_coordinates, choose L ∈ LinearMap V (Fin n → F) such that
      ∀ v, L v = vectorMatrix v e, and call this coordinates using basis
    := basis_vector_coordinates basis
  Define complexify = fun x : Fin n → F ↦ fun j ↦ f (x j)
  Define E = fun v : V ↦ complexify (L v)
  We claim that ∀ v : V, L (T v) = matrix_vec A (L v), and call this coordinateAction
    Let v ∈ V
    By 3.76, vectorMatrix (T v) e = matrix_vec A (vectorMatrix v e) using basis
      := matrixOf_mulVec (T := T) (x := v) basis basis
    Then the desired result holds using coordinates
      := by rw [coordinates (T v), this, coordinates v]
  We claim that ∀ v : V, C (E v) = E (T v), and call this intertwining
    Let v ∈ V
    By matrixOperator and complexified_matrix_action, C (E v) = complexify (matrix_vec A (L v))
      := by rw (transparency := .default) [matrixOperator_spec B (E v)]; exact complexified_matrix_action f A (L v)
    By coordinateAction, L (T v) = matrix_vec A (L v)
      := coordinateAction v
    Hence E (T v) = complexify (matrix_vec A (L v))
      := congrArg complexify this
    Then C (E v) = E (T v)
      := by rw [‹C (E v) = complexify (matrix_vec A (L v))›]; exact this.symm
  We claim that ∀ d : ℕ, ∀ v : V, (C ^ d) (E v) = E ((T ^ d) v), and call this powers
    Let d ∈ ℕ
    We use induction on d
    Case 0
      Let v ∈ V
      By opPower_zero and I, the desired result holds
        := by rw [opPower_zero, opPower_zero, map_id_spec, map_id_spec]
    Case d + 1
      Let v ∈ V
      By the induction hypothesis, opPower_successor and operator_composition_apply, the desired result holds using intertwining
        := by rw [opPower_successor, operator_composition_apply, ih v, intertwining,
          opPower_successor, operator_composition_apply]
  By polynomialEvaluation_spec, q(T) = ∑ j, a j • T ^ j.val, and call this evaluation
      using representation
    := (polynomialEvaluation_spec q T) ‹PolynomialFunction q› n a representation
  We claim that ∀ v : V, q(T) v = 0
    Let v ∈ V
    Define u = q(T) v
    By operator_sum_apply and map_smul_apply, u = ∑ j, a j • (T ^ j.val) v using evaluation
      := by simp only [u]; rw [evaluation, operator_sum_apply]; simp only [map_smul_apply]
    We claim that ∀ j : Fin n, E u j = ∑ i, f (a i) ⋅ E ((T ^ i.val) v) j,
        and call this polynomialCoordinates
      Let j ∈ Fin n
      Define evaluate = fun w : V ↦ E w j
      We have E u j = E (∑ i, a i • (T ^ i.val) v) j
        := congrArg evaluate ‹u = ∑ j, a j • (T ^ j.val) v›
      Define orbit = fun i : Fin (n + 1) ↦ (T ^ i.val) v
      By embedded_linear_combination, the desired result holds
        := by rw [this]; exact embedded_linear_combination f L a orbit j
    By polyApply_apply, P(C) (E v) = ∑ i, f (a i) • (C ^ i.val) (E v)
      := polyApply_apply C (a := aComplex) (fun _ ↦ rfl) (E v)
    We claim that ∀ i : Fin (n + 1), f (a i) • (C ^ i.val) (E v) = f (a i) • E ((T ^ i.val) v)
      Let i ∈ Fin (n + 1)
      Then the desired result holds using powers
        := by rw [powers i.val v]
    By Arta.Almanac.FiniteSums.sum_equal,
        P(C) (E v) = ∑ i, f (a i) • E ((T ^ i.val) v)
      := by
        rw [‹P(C) (E v) = ∑ i, f (a i) • (C ^ i.val) (E v)›]
        exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By map_zero, (∑ i, f (a i) • E ((T ^ i.val) v)) = 0 using complexCayleyHamilton
      := by rw [← this, complexCayleyHamilton]; exact map_zero_spec (E v)
    Define terms = fun i : Fin (n + 1) ↦ f (a i) • E ((T ^ i.val) v)
    We claim that ∀ j : Fin n, L u j = 0
      Let j ∈ Fin n
      We have (∑ i, f (a i) • E ((T ^ i.val) v)) j = 0
        := congrFun ‹(∑ i, f (a i) • E ((T ^ i.val) v)) = 0› j
      By Arta.Almanac.FiniteSums.sum_function_apply, (∑ i, f (a i) ⋅ E ((T ^ i.val) v) j) = 0
        := by rw [Arta.Almanac.FiniteSums.sum_function_apply Finset.univ terms j] at this; exact this
      We have f (L u j) = 0 using polynomialCoordinates
        := by rw [← this]; exact polynomialCoordinates j
      By scalar_embedding_zero, f (L u j) = f 0
        := by rw [this, scalar_embedding_zero f]
      Then L u j = 0 using embedding
        := embedding.1 this
    We have L u = 0
      := funext this
    By vectorMatrix_equation, u = ∑ j, L u j • e j using basis and coordinates
      := by rw [coordinates]; exact vectorMatrix_equation (x := u) basis
    We claim that ∀ j : Fin n, L u j • e j = 0
      Let j ∈ Fin n
      By zero_smul, the desired result holds
        := by rw [‹L u = 0›]; exact zero_smul (e j)
    By Arta.Almanac.FiniteSums.sum_equal and Arta.Almanac.FiniteSums.sum_zero,
        (∑ j, L u j • e j) = 0
      := by
        rw [Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
        exact Arta.Almanac.FiniteSums.sum_zero Finset.univ
    Then q(T) v = 0
      := ‹u = ∑ j, L u j • e j›.trans this
  We claim that ∀ v : V, q(T) v = (0 : LinearMap V V) v
    Let v ∈ V
    By map_zero, (0 : LinearMap V V) v = 0
      := map_zero_spec v
    Then q(T) v = (0 : LinearMap V V) v
      := by rw [this]; exact ‹∀ v : V, q(T) v = 0› v
  By linear_map_ext, the desired result holds
    := linear_map_ext this

end

Theorem 9.65 characteristicPolynomial_coefficients (characteristic polynomial, trace, and determinant)
  Let T be a linear map from V to V.
  Let n ∈ ℕ.
  Suppose n = dim V.
  Then (determinantCharacteristicPolynomial T) is a polynomial ∧
    degree (determinantCharacteristicPolynomial T) = n ∧
    polynomialCoefficient (determinantCharacteristicPolynomial T) n = 1 ∧
    polynomialCoefficient (determinantCharacteristicPolynomial T) 0 = (-1) ^ n ⋅ det T ∧
    ∀ k : ℕ, n = k + 1 → polynomialCoefficient (determinantCharacteristicPolynomial T) k = -trace T.
Proof
  By basis_at_dimension, choose e ∈ Fin n → V such that e is a basis of V,
      and call this basis
    := by rw [‹n = dim V›]; exact
      basis_at_dimension ‹IsFiniteDimensional V›
  By finite_dimension_positive, 0 < n
    := by rw [‹n = dim V›]; exact
      finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  Define A = ℳ(T, e)
  Define q = determinantCharacteristicPolynomial T
  We claim that ∀ z : F, q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k),
      and call this matrixPolynomial
    Let z ∈ F
    By 9.53, det (z • I - T) = matrixDet ℳ(z • I - T, e) using basis
      := determinant_matrix ‹IsFiniteDimensional V› ‹V ≠ {0}›
        (z • I - T) basis
    By matrix_shift, ℳ(z • I - T, e) = fun j k ↦ (if j = k then z else 0) - A j k
        using basis
      := matrix_shift T basis z
    Then q z = matrixDet (fun j k ↦ (if j = k then z else 0) - A j k)
      := by rw [← this]; exact ‹det (z • I - T) = matrixDet ℳ(z • I - T, e)›
  By matrix_shift_coefficients, choose a ∈ Fin (n + 1) → F such that
      (∀ z : F, matrixDet (fun j k ↦ (if j = k then z else 0) - A j k) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last n) = 1 ∧ ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ k, A k k),
      and call this coefficients
    := matrix_shift_coefficients A ‹0 < n›
  We claim that ∀ z : F, q z = ∑ j, a j ⋅ z ^ j.val, and call this representation
    Let z ∈ F
    Then the desired result holds using matrixPolynomial and coefficients
      := by rw [matrixPolynomial z]; exact coefficients.1 z
  We have q is a polynomial, and call this polynomial using representation
    := ⟨n, a, representation⟩
  We have a (Fin.last n) ≠ 0 using coefficients
    := by rw [coefficients.2.1]; norm_num
  We have q has degree n using representation
    := ⟨a, this, representation⟩
  By 2.11, degree q = n, and call this degreeValue
    := by rw [← (degree_spec q).2.1 n]; exact this
  By represented_polynomial_coefficient,
      polynomialCoefficient q n = a (Fin.last n) using representation
    := represented_polynomial_coefficient representation (Fin.last n)
  We have polynomialCoefficient q n = 1, and call this leadingCoefficient using coefficients
    := this.trans coefficients.2.1
  We claim that ∀ j k : Fin n, (if j = k then 0 else 0) - A j k = (-1) ⋅ A j k
    Let j, k ∈ Fin n
    Clearly, (if j = k then 0 else 0) - A j k = (-1) ⋅ A j k
      := by rw [ite_self]; ring
  By Arta.Almanac.Functions.equal_two_variables,
      (fun j k ↦ (if j = k then 0 else 0) - A j k) = fun j k ↦ (-1) ⋅ A j k,
      and call this constantMatrix
    := Arta.Almanac.Functions.equal_two_variables this
  We have q 0 = matrixDet (fun j k ↦ (-1) ⋅ A j k) using matrixPolynomial and constantMatrix
    := by rw [matrixPolynomial 0, constantMatrix]
  By matrixDet_scalar, q 0 = (-1) ^ n ⋅ matrixDet A
    := by rw [this]; exact matrixDet_scalar A (-1) ‹0 < n›
  By 9.53, det T = matrixDet A using basis
    := determinant_matrix ‹IsFiniteDimensional V› ‹V ≠ {0}› T basis
  We have q 0 = (-1) ^ n ⋅ det T
    := by rw [this]; exact ‹q 0 = (-1) ^ n ⋅ matrixDet A›
  By polynomial_at_zero, q 0 = a 0 using representation
    := by rw [representation 0]; exact polynomial_at_zero a
  By represented_polynomial_coefficient, polynomialCoefficient q 0 = a 0 using representation
    := represented_polynomial_coefficient representation 0
  We have polynomialCoefficient q 0 = (-1) ^ n ⋅ det T, and call this constantCoefficient
    := by rw [this, ← ‹q 0 = a 0›]; exact ‹q 0 = (-1) ^ n ⋅ det T›
  We claim that ∀ k : ℕ, n = k + 1 → polynomialCoefficient q k = -trace T
    Let k ∈ ℕ
    Suppose n = k + 1
    Choose j ∈ Fin (n + 1) such that j.val = k
      := ⟨⟨k, by omega⟩, rfl⟩
    We have j.val + 1 = n
      := by omega
    We have a j = -(∑ i, A i i) using coefficients
      := coefficients.2.2 j this
    By represented_polynomial_coefficient, polynomialCoefficient q k = a j using representation
      := by rw [← ‹j.val = k›]; exact represented_polynomial_coefficient representation j
    By trace_matrix, trace T = ∑ i, A i i using basis
      := trace_matrix T basis
    Then polynomialCoefficient q k = -trace T
      := by rw [‹polynomialCoefficient q k = a j›, ‹a j = -(∑ i, A i i)›, this]
  Then the desired result holds using polynomial, degreeValue, leadingCoefficient and constantCoefficient
    := ⟨polynomial, degreeValue, leadingCoefficient, constantCoefficient, this⟩

end CharacteristicPolynomials

Theorem coordinate_norm_bound
  Let n ∈ ℕ and x ∈ Fin n → F and k ∈ Fin n.
  Then ‖x k‖ ≤ ‖x‖.
Proof
  Define e = col (identity_matrix (F := F) n)
  By coordinate_basis_orthonormal, e is orthonormal
    := (coordinate_basis_orthonormal n).1
  By Arta.Almanac.FiniteSums.coordinate_sum, x = ∑ j, x j • e j
    := (Arta.Almanac.FiniteSums.coordinate_sum x).symm
  Define innerWithBasisVector = fun v : Fin n → F ↦
    InnerProductSpace.inner_product (self := euclideanInnerSpace n) v (e k)
  We have InnerProductSpace.inner_product (self := euclideanInnerSpace n) x (e k) =
      InnerProductSpace.inner_product (self := euclideanInnerSpace n) (∑ j, x j • e j) (e k)
    := congrArg innerWithBasisVector ‹x = ∑ j, x j • e j›
  By singular_orthonormal_coordinate, InnerProductSpace.inner_product (self := euclideanInnerSpace n) x (e k) = x k
    := by rw [this]; exact singular_orthonormal_coordinate x k ‹IsOrthonormal e›
  By 6.14, ‖x k‖ ≤ ‖x‖ ⋅ ‖e k‖, and call this innerBound
    := by rw [← this]; exact (cauchy_schwarz x (e k)).1
  By orthonormal_norm, ‖e k‖ = 1
    := orthonormal_norm k ‹IsOrthonormal e›
  Then ‖x k‖ ≤ ‖x‖ using Arta.Almanac.Reals.multiply_one and innerBound
    := by rw [this, Arta.Almanac.Reals.multiply_one] at innerBound; exact innerBound

Theorem 9.66 hadamard (Hadamard's inequality)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  Suppose 0 < n.
  Then ‖matrixDet A‖ ≤ ∏ k, ‖col A k‖.
Proof
  We have (Set.univ : Set (Fin n → F)) is finite-dimensional, and call this finiteSpace using coordinate_dimension
    := (coordinate_dimension n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  We claim that ∀ k, 0 ≤ ‖col A k‖, and call this nonnegativeColumns
    Let k ∈ Fin n
    By norm_nonnegative, 0 ≤ ‖col A k‖
      := norm_nonnegative (col A k)
  We consider the cases of matrixDet A = 0
  Case matrixDet A = 0
    By scalar_norm_zero, ‖matrixDet A‖ = 0
      := (scalar_norm_zero _).mpr this
    By Arta.Almanac.FiniteSums.product_nonnegative, 0 ≤ ∏ k, ‖col A k‖ using nonnegativeColumns
      := Arta.Almanac.FiniteSums.product_nonnegative nonnegativeColumns
    Then ‖matrixDet A‖ ≤ ∏ k, ‖col A k‖
      := by rw [‹‖matrixDet A‖ = 0›]; exact this
  Case matrixDet A ≠ 0
    By 9.50, (matrixOperator A) is invertible using finiteSpace and nonzeroSpace
      := (invertible_iff_det_ne_zero finiteSpace nonzeroSpace (matrixOperator A)).1.mpr ‹matrixDet A ≠ 0›
    By invertible_coordinate_columns and matrixOperator_coordinates, (col A) is linearly independent
      := by rw [← matrixOperator_coordinates A]; exact invertible_coordinate_columns this
    By 7.58, ∃! p : (Fin n → Fin n → F) × (Fin n → Fin n → F),
        p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
        (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
        A = matrix_product p.1 p.2
      := qr_factorization this
    By Arta.Almanac.Logic.unique_exists, choose p such that p.1 is a unitary matrix ∧ p.2 is upper triangular ∧
        (∀ k, im (p.2 k k) = 0 ∧ 0 < re (p.2 k k)) ∧
        A = matrix_product p.1 p.2, and call this factorization
      := Arta.Almanac.Logic.unique_exists this
    Define Q = p.1
    Define R = p.2
    We have Q is a unitary matrix ↔ ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖ using 7.57
      := (unitaryMatrix_characterizations Q).iff (i := 0) (j := 2)
        (by norm_num only [List.length_cons, List.length_nil])
        (by norm_num only [List.length_cons, List.length_nil])
    Hence ∀ v : Fin n → F, ‖matrix_vec Q v‖ = ‖v‖,
        and call this preservesNorm using factorization
      := this.mp factorization.1
    We claim that (matrixOperator Q) is an isometry
      Let v ∈ Fin n → F
      By matrixOperator and preservesNorm, ‖matrixOperator Q v‖ = ‖v‖
        := by rw [matrixOperator_spec]; exact preservesNorm v
    By isometry_invertible, (matrixOperator Q) is invertible using finiteSpace
      := isometry_invertible finiteSpace ‹IsIsometry (matrixOperator Q)›
    We have (matrixOperator Q) is unitary
      := ⟨this, ‹IsIsometry (matrixOperator Q)›⟩
    By 9.58, ‖matrixDet Q‖ = 1 using finiteSpace and nonzeroSpace
      := unitary_determinant_norm finiteSpace nonzeroSpace this
    By 9.49, matrixDet A = matrixDet Q ⋅ matrixDet R using finiteSpace, nonzeroSpace and factorization
      := by rw [factorization.2.2.2]; exact
        (determinant_multiplicative finiteSpace nonzeroSpace).2 n ‹0 < n› Q R
    By scalar_norm_product, ‖matrixDet A‖ = ‖matrixDet R‖
      := by rw [this, scalar_norm_product, ‹‖matrixDet Q‖ = 1›]; ring
    By 9.48, matrixDet R = ∏ k, R k k using factorization
      := determinant_upper_triangular ‹0 < n› factorization.2.1 (fun _ ↦ rfl)
    By scalar_norm_finite_product, ‖matrixDet A‖ = ∏ k, ‖R k k‖
      := by rw [‹‖matrixDet A‖ = ‖matrixDet R‖›, this, scalar_norm_finite_product]
    We claim that ∀ k, ‖col R k‖ = ‖col A k‖
      Let k ∈ Fin n
      We have col A k = matrix_vec Q (col R k) using factorization
        := congrArg (fun B ↦ col B k) factorization.2.2.2
      By preservesNorm, ‖col R k‖ = ‖col A k‖
        := by rw [this]; exact (preservesNorm (col R k)).symm
    We claim that ∀ k, ‖R k k‖ ≤ ‖col A k‖, and call this diagonalBounds
      Let k ∈ Fin n
      By coordinate_norm_bound, ‖R k k‖ ≤ ‖col R k‖
        := coordinate_norm_bound (col R k) k
      Then ‖R k k‖ ≤ ‖col A k‖
        := by rw [← ‹∀ k, ‖col R k‖ = ‖col A k‖› k]; exact this
    We claim that ∀ k, 0 ≤ ‖R k k‖
      Let k ∈ Fin n
      By scalar_norm_nonnegative, 0 ≤ ‖R k k‖
        := scalar_norm_nonnegative (R k k)
    By Arta.Almanac.FiniteSums.product_monotone, (∏ k, ‖R k k‖) ≤ ∏ k, ‖col A k‖
        using diagonalBounds
      := Arta.Almanac.FiniteSums.product_monotone this diagonalBounds
    Then ‖matrixDet A‖ ≤ ∏ k, ‖col A k‖
      := by rw [‹‖matrixDet A‖ = ∏ k, ‖R k k‖›]; exact this

Theorem newton_coefficients
  Let n ∈ ℕ and β : Fin n → F and k ∈ Fin n.
  Then ∃ b : Fin n → F,
    (∀ z : F, (∏ i : Fin k.val, (z - β (Arta.Almanac.FiniteSets.lowerIndex k i))) =
      ∑ j, b j ⋅ z ^ j.val) ∧ b k = 1 ∧ ∀ j, k < j → b j = 0.
Proof
  Define μ = fun i : Fin k.val ↦ β (Arta.Almanac.FiniteSets.lowerIndex k i)
  By linear_factors_coefficients, choose a ∈ Fin (k.val + 1) → F such that
      (∀ z : F, (∏ i, (z - μ i)) = ∑ j, a j ⋅ z ^ j.val) ∧
      a (Fin.last k.val) = 1 ∧
      ∀ j : Fin (k.val + 1), j.val + 1 = k.val → a j = -(∑ i, μ i),
      and call this coefficients
    := linear_factors_coefficients μ
  Define b = Arta.Almanac.FiniteSets.padFinite a n
  We claim that ∀ z : F, (∏ i, (z - μ i)) = ∑ j, b j ⋅ z ^ j.val, and call this expansion
    Let z ∈ F
    By Arta.Almanac.FiniteSums.sum_padFinite, (∑ j, b j ⋅ z ^ j.val) = ∑ j, a j ⋅ z ^ j.val
      := Arta.Almanac.FiniteSums.sum_padFinite (a := a) (f := fun m ↦ z ^ m) (by omega)
    Then the desired result holds using coefficients
      := by rw [coefficients.1 z]; exact this.symm
  By Arta.Almanac.FiniteSets.padFinite_value, b k = a (Fin.last k.val)
    := Arta.Almanac.FiniteSets.padFinite_value (a := a) rfl
  We have b k = 1 using coefficients
    := this.trans coefficients.2.1
  We claim that ∀ j, k < j → b j = 0
    Let j ∈ Fin n
    Suppose k < j
    By Arta.Almanac.FiniteSets.padFinite_zero, b j = 0
      := Arta.Almanac.FiniteSets.padFinite_zero (a := a) (by omega)
  Take b
  Then the desired result holds using expansion
    := ⟨expansion, ‹b k = 1›, this⟩

Theorem 9.67 vandermonde_determinant (determinant of Vandermonde matrix)
  Let n ∈ ℕ and β : Fin n → F.
  Suppose 1 < n.
  Then matrixDet (fun j k ↦ (β j) ^ k.val) =
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (β p.2 - β p.1).
Proof
  We have 0 < n
    := by omega
  We have (Set.univ : Set (Fin n → F)) is finite-dimensional,
      and call this finiteSpace using coordinate_dimension
    := (coordinate_dimension n).1
  By coordinate_nonzero, (Set.univ : Set (Fin n → F)) ≠ {0}, and call this nonzeroSpace
    := coordinate_nonzero ‹0 < n›
  Define A = fun j k : Fin n ↦ (β j) ^ k.val
  Define p = fun k : Fin n ↦ fun z : F ↦
    ∏ i : Fin k.val, (z - β (Arta.Almanac.FiniteSets.lowerIndex k i))
  We claim that ∀ k : Fin n, ∃ b : Fin n → F,
      (∀ z : F, p k z = ∑ j, b j ⋅ z ^ j.val) ∧ b k = 1 ∧ ∀ j, k < j → b j = 0
    Let k ∈ Fin n
    By newton_coefficients, the desired result holds
      := newton_coefficients β k
  Choose b ∈ Fin n → Fin n → F such that ∀ k,
      (∀ z : F, p k z = ∑ j, b k j ⋅ z ^ j.val) ∧ b k k = 1 ∧ ∀ j, k < j → b k j = 0,
      and call this coefficients
    := Classical.axiomOfChoice this
  Define B = fun j k ↦ b k j
  Define C = matrix_product A B
  We claim that ∀ j k : Fin n, C j k = p k (β j), and call this evaluations
    Let j, k ∈ Fin n
    We claim that ∀ i : Fin n, A j i ⋅ B i k = b k i ⋅ (β j) ^ i.val
      Let i ∈ Fin n
      By the definitions of A and B, A j i ⋅ B i k = b k i ⋅ (β j) ^ i.val
        := by rw [A_def, B_def]; ring
    By Arta.Almanac.FiniteSums.sum_equal, C j k = ∑ i, b k i ⋅ (β j) ^ i.val
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    Then C j k = p k (β j) using coefficients
      := by rw [this, (coefficients k).1 (β j)]
  We claim that B is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    Then B j k = 0 using coefficients
      := (coefficients k).2.2 j this
  By 9.48, matrixDet B = ∏ _k : Fin n, 1 using coefficients
    := determinant_upper_triangular ‹0 < n› this (fun k ↦ (coefficients k).2.1)
  By Arta.Almanac.FiniteSums.product_is_one, matrixDet B = 1
    := by rw [this]; exact Arta.Almanac.FiniteSums.product_is_one (fun _ ↦ rfl)
  By 9.49, matrixDet C = matrixDet A ⋅ matrixDet B using finiteSpace and nonzeroSpace
    := (determinant_multiplicative finiteSpace nonzeroSpace).2 n ‹0 < n› A B
  We have matrixDet C = matrixDet A
    := by rw [this, ‹matrixDet B = 1›]; ring
  We claim that ∀ j k : Fin n, j < k → C j k = 0, and call this belowDegree
    Let j, k ∈ Fin n
    Suppose j < k
    Choose i ∈ Fin k.val such that Arta.Almanac.FiniteSets.lowerIndex k i = j
      := ⟨⟨j.val, ‹j < k›⟩, rfl⟩
    We have β j - β (Arta.Almanac.FiniteSets.lowerIndex k i) = 0
      := by rw [this]; ring
    By Arta.Almanac.FiniteSums.product_is_zero, p k (β j) = 0
      := Arta.Almanac.FiniteSums.product_is_zero this
    Then C j k = 0 using evaluations
      := by rw [evaluations j k]; exact this
  We claim that (transpose C) is upper triangular
    Let j, k ∈ Fin n
    Suppose k < j
    Then transpose C j k = 0 using belowDegree
      := belowDegree k j this
  By 9.48, matrixDet (transpose C) = ∏ j, p j (β j) using evaluations
    := determinant_upper_triangular ‹0 < n› this (fun j ↦ evaluations j j)
  By determinant_transpose, matrixDet A = ∏ j, p j (β j)
    := by rw [← ‹matrixDet C = matrixDet A›, ← determinant_transpose C ‹0 < n›]; exact this
  By Arta.Almanac.FiniteSums.product_lower_pairs, the desired result holds
    := by rw [this]; exact Arta.Almanac.FiniteSums.product_lower_pairs (fun i j ↦ β j - β i)

end Corpus.Axler
