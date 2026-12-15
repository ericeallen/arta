import Corpus.Axler.Ch8B

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, we apply polynomial functions to operators.

Throughout, let F be ℝ or ℂ.

section Powers

Throughout, let V be a vector space over F.

Theorem operator_power_zero
  Let T be a linear map from V to V.
  Then T ^ 0 = I.
Proof
  Then T ^ 0 = I
    := rfl

Theorem operator_power_successor
  Let T be a linear map from V to V.
  Let k ∈ ℕ.
  Then T ^ (k + 1) = T ⋅ (T ^ k).
Proof
  Then T ^ (k + 1) = T ⋅ (T ^ k)
    := opPower_successor T k

Theorem operator_power_one
  Let T be a linear map from V to V.
  Then T ^ 1 = T.
Proof
  We claim that ∀ x : V, (T ^ 1) x = T x
    Let x ∈ V
    Then (T ^ 1) x = T x
      := by rw [operator_power_successor, operator_power_zero, operator_composition_apply, map_id_spec]
  By linear_map_ext, T ^ 1 = T
    := linear_map_ext this

Theorem operator_power_two
  Let T be a linear map from V to V.
  Then T ^ 2 = T ⋅ T.
Proof
  Then T ^ 2 = T ⋅ T
    := by rw [operator_power_successor, operator_power_one]

Theorem operator_power_add
  Let T be a linear map from V to V.
  Let j, k ∈ ℕ.
  Then T ^ (j + k) = (T ^ j) ⋅ (T ^ k).
Proof
  We use induction on j
  Case 0
    We claim that ∀ x : V, (T ^ (0 + k)) x = ((T ^ 0) ⋅ (T ^ k)) x
      Let x ∈ V
      Then (T ^ (0 + k)) x = ((T ^ 0) ⋅ (T ^ k)) x
        := by rw [Nat.zero_add, operator_power_zero, operator_composition_apply, map_id_spec]
    By linear_map_ext, T ^ (0 + k) = (T ^ 0) ⋅ (T ^ k), as desired
      := linear_map_ext this
  Case j + 1
    By the induction hypothesis, T ^ (j + k) = (T ^ j) ⋅ (T ^ k)
      := ih
    We have (j + 1) + k = (j + k) + 1
      := by omega
    We claim that ∀ x : V, (T ^ ((j + 1) + k)) x =
        ((T ^ (j + 1)) ⋅ (T ^ k)) x
      Let x ∈ V
      Then (T ^ ((j + 1) + k)) x = ((T ^ (j + 1)) ⋅ (T ^ k)) x
        := by rw [‹(j + 1) + k = (j + k) + 1›, operator_power_successor,
          ‹T ^ (j + k) = (T ^ j) ⋅ (T ^ k)›,
          operator_power_successor, operator_composition_apply, operator_composition_apply, operator_composition_apply, operator_composition_apply]
    By linear_map_ext, T ^ ((j + 1) + k) =
        (T ^ (j + 1)) ⋅ (T ^ k), as desired
      := linear_map_ext this

Theorem operator_power_vanishes
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Suppose T ^ m = 0.
  Then for all k ∈ ℕ such that m ≤ k, T ^ k = 0.
Proof
  Let k ∈ ℕ
  Suppose m ≤ k
  Then k = (k - m) + m
    := by omega
  By operator_power_add, T ^ k = (T ^ (k - m)) ⋅ (T ^ m)
    := by rw [← operator_power_add, ← this]
  We claim that ∀ x : V, (T ^ k) x = 0
    Let x ∈ V
    By 3.10, (T ^ k) x = 0
      := by rw [‹T ^ k = (T ^ (k - m)) ⋅ (T ^ m)›,
        operator_composition_apply, ‹T ^ m = 0›, map_zero_apply]; exact linear_map_zero _
  We claim that ∀ x : V, (T ^ k) x = (0 : LinearMap V V) x
    Let x ∈ V
    Then (T ^ k) x = (0 : LinearMap V V) x
      := by rw [map_zero_apply]; exact ‹∀ x : V, (T ^ k) x = 0› x
  By linear_map_ext, T ^ k = 0, as desired
    := linear_map_ext this

Theorem operator_power_smul
  Let T be a linear map from V to V.
  Let a ∈ F and k ∈ ℕ.
  Then (a • T) ^ k = a ^ k • T ^ k.
Proof
  We use induction on k
  Case 0
    We have a ^ 0 = 1
      := by ring
    Then (a • T) ^ 0 = a ^ 0 • T ^ 0
      := by rw [operator_power_zero, operator_power_zero, this, VectorSpace.multiplicative_identity]
  Case k + 1
    By the induction hypothesis, (a • T) ^ k = a ^ k • T ^ k
      := ih
    We have a ⋅ a ^ k = a ^ (k + 1)
      := by ring
    We claim that ∀ x : V, ((a • T) ^ (k + 1)) x = (a ^ (k + 1) • T ^ (k + 1)) x
      Let x ∈ V
      Then ((a • T) ^ (k + 1)) x = (a ^ (k + 1) • T ^ (k + 1)) x
        := by rw [operator_power_successor,
          ‹(a • T) ^ k = a ^ k • T ^ k›, operator_composition_apply,
          map_smul_apply, map_smul_apply, LinearMap.homogeneity,
          ← VectorSpace.scalar_associativity, ‹a ⋅ a ^ k = a ^ (k + 1)›,
          map_smul_apply, operator_power_successor, operator_composition_apply]
    By linear_map_ext, (a • T) ^ (k + 1) = a ^ (k + 1) • T ^ (k + 1)
      := linear_map_ext this

Theorem scalar_multiple_nilpotent
  Let T be a linear map from V to V.
  Let a ∈ F.
  Suppose T is nilpotent.
  Then (a • T) is nilpotent.
Proof
  Choose k ∈ ℕ such that 0 < k ∧ T ^ k = 0
    := ‹T is nilpotent›
  By operator_power_smul, (a • T) ^ k = a ^ k • T ^ k
    := operator_power_smul T a k
  Then (a • T) ^ k = 0
    := by rw [this, ‹0 < k ∧ T ^ k = 0›.2, smul_zero]
  Then (a • T) is nilpotent
    := ⟨k, ‹0 < k ∧ T ^ k = 0›.1, this⟩

end Powers

section SquareRootSubspaces

Throughout, let V be a vector space over F.

Throughout, let U ⊆ V, and suppose U is a subspace of V.

Theorem subspace_carrier_combination
  Let n ∈ ℕ and u : Fin n → U and a : Fin n → F.
  Then (∑ k, a k • u k).val = ∑ k, a k • (u k : V).
Proof
  Then (∑ k, a k • u k).val = ∑ k, a k • (u k : V)
    := sum_map (S := Finset.univ) (f := fun x : U ↦ (x : V))
      (g := fun k ↦ a k • u k) rfl (fun _ _ ↦ rfl)

Theorem subspace_carrier_basis
  Let n ∈ ℕ and u : Fin n → U.
  Suppose (fun k ↦ (u k : V)) is a basis of U.
  Then u is a basis of U.
Proof
  We claim that u is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • u k) = 0
    By subspace_carrier_combination, (∑ k, a k • (u k : V)) = 0
      := by rw [← subspace_carrier_combination (U := U) ‹Subspace U› u a]; exact
        congrArg (fun x : U ↦ (x : V)) this
    Because (fun k ↦ (u k : V)) is a basis of U, ∀ k, a k = 0
      := ‹IsBasis (fun k ↦ (u k : V)) U›.1 a this
  We claim that ∀ x, x ∈ span u
    Let x : U
    Because (fun k ↦ (u k : V)) is a basis of U, (x : V) ∈ span (fun k ↦ (u k : V))
      := by rw [‹IsBasis (fun k ↦ (u k : V)) U›.2]; exact x.property
    Choose a ∈ Fin n → F such that x = ∑ k, a k • (u k : V)
      := this
    By subspace_carrier_combination, x = (∑ k, a k • u k).val
      := by rw [subspace_carrier_combination (U := U) ‹Subspace U› u a]; exact
        ‹x = ∑ k, a k • (u k : V)›
    Then x = ∑ k, a k • u k
      := Subtype.ext this
    Then x ∈ span u
      := ⟨a, this⟩
  By Arta.Almanac.Sets.eq_univ_of_forall, span u = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  Then u is a basis of U, as desired
    := ⟨‹LinIndep u›, this⟩

Theorem subspace_carrier_finite
  Suppose U is finite-dimensional.
  Then (Set.univ : Set U) is finite-dimensional.
Proof
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose u ∈ Fin n → V such that u is a basis of U
     := ‹∃ u : Fin n → V, IsBasis u U›
  By basis_vectors_mem, ∀ k, u k ∈ U
    := basis_vectors_mem (v := u) ‹IsBasis u U›
  Choose b ∈ Fin n → U such that ∀ k, b k = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ U› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k : V)) = u
    := funext ‹∀ k, b k = u k›
  We have (fun k ↦ (b k : V)) is a basis of U
    := by rw [this]; exact ‹IsBasis u U›
  By subspace_carrier_basis, b is a basis of U
    := subspace_carrier_basis (U := U) (u := b) ‹Subspace U› this
  Then (Set.univ : Set U) is finite-dimensional, as desired
    := ⟨n, b, this.2⟩

Theorem subspace_carrier_dimension
  Suppose U is finite-dimensional.
  Then dim (Set.univ : Set U) = dim U.
Proof
  Choose n ∈ ℕ such that ∃ u : Fin n → V, u is a basis of U using finite_basis
    := finite_basis ‹IsFiniteDimensional U›
  Choose u ∈ Fin n → V such that u is a basis of U
     := ‹∃ u : Fin n → V, IsBasis u U›
  By basis_vectors_mem, ∀ k, u k ∈ U
    := basis_vectors_mem (v := u) ‹IsBasis u U›
  Choose b ∈ Fin n → U such that ∀ k, b k = u k
    := ⟨fun k ↦ ⟨u k, ‹∀ k, u k ∈ U› k⟩, fun _ ↦ rfl⟩
  We have (fun k ↦ (b k : V)) = u
    := funext ‹∀ k, b k = u k›
  We have (fun k ↦ (b k : V)) is a basis of U
    := by rw [this]; exact ‹IsBasis u U›
  By subspace_carrier_basis, b is a basis of U
    := subspace_carrier_basis (U := U) (u := b) ‹Subspace U› this
  By dim_eq_length, dim (Set.univ : Set U) = n
    := dim_eq_length (U := Set.univ) (v := b) this
  By dim_eq_length, dim (Set.univ : Set U) = dim U, as desired
    := by rw [dim_eq_length (v := u) ‹IsBasis u U›]; exact this

Theorem subspace_carrier_basis_out
  Let n ∈ ℕ and u ∈ Fin n → U.
  Suppose u is a basis of U.
  Then (fun k ↦ (u k : V)) is a basis of U.
Proof
  Define v = fun k ↦ (u k : V)
  We claim that v is linearly independent
    Let a ∈ Fin n → F
    Suppose (∑ k, a k • v k) = 0
    By subspace_carrier_combination, (∑ k, a k • u k).val = 0
      := by rw [subspace_carrier_combination (U := U) ‹Subspace U› u a]; exact this
    Then (∑ k, a k • u k) = 0
      := Subtype.ext this
    Because u is a basis of U, ∀ k, a k = 0, as desired
      := ‹IsBasis u (Set.univ : Set U)›.1 a this
  We claim that ∀ k, v k ∈ U
    Let k ∈ Fin n
    Then v k ∈ U, as desired
      := (u k).property
  By 2.6, span v ⊆ U
    := (span_smallest v).2.2 U ‹Subspace U› this
  We claim that U ⊆ span v
    Let x ∈ U
    Choose y : U such that y = x
      := ⟨⟨x, ‹x ∈ U›⟩, rfl⟩
    Because u is a basis of U, y ∈ span u
      := by rw [‹IsBasis u (Set.univ : Set U)›.2]; exact True.intro
    Choose a ∈ Fin n → F such that y = ∑ k, a k • u k
      := this
    By subspace_carrier_combination, x = ∑ k, a k • v k
      := by rw [← ‹y = x›, this]; exact
        subspace_carrier_combination (U := U) ‹Subspace U› u a
    Thus x ∈ span v, as desired
      := ⟨a, this⟩
  Then span v = U
    := Arta.Almanac.Sets.subset_antisymm ‹span v ⊆ U› this
  Thus v is a basis of U, as desired
    := ⟨‹LinIndep v›, this⟩

Theorem subspace_carrier_nonzero
  Let v ∈ U.
  Suppose v ≠ 0.
  Then (Set.univ : Set U) ≠ {0}.
Proof
  Suppose (Set.univ : Set U) = {0}
  Define w = (⟨v, ‹v ∈ U›⟩ : U)
  By Arta.Almanac.Sets.equal_singleton, 0 ∈ (Set.univ : Set U) ∧
      ∀ x : U, x ∈ (Set.univ : Set U) → x = 0
    := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mp
      ‹(Set.univ : Set U) = {0}›
  Then w = 0
    := this.2 w True.intro
  Then v = 0
    := congrArg (fun x : U ↦ x.val) this
  This is a contradiction

Theorem subspace_carrier_nontrivial
  Suppose U ≠ {0}.
  Then (Set.univ : Set U) ≠ {0}.
Proof
  Suppose (Set.univ : Set U) = {0}, and call this zero_space
  We claim that ∀ v ∈ U, v = 0
    Let v ∈ U
    Choose u : U such that u = v
      := ⟨⟨v, ‹v ∈ U›⟩, rfl⟩
    We have u ∈ (Set.univ : Set U)
      := True.intro
    By zero_space, u = 0
      := by rw [zero_space] at this; exact this
    Thus v = 0, as desired
      := by rw [← ‹u = v›]; exact congrArg Subtype.val this
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  Then U = {0}
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨this, ‹∀ v ∈ U, v = 0›⟩
  This is a contradiction

Theorem restriction_power_apply
  Let T be a linear map from V to V.
  Suppose U is invariant under T.
  Let k ∈ ℕ and x : U.
  Then ((T|_U) ^ k) x = (T ^ k) x.
Proof
  We use induction on k
  Case 0
    Then ((T|_U) ^ 0) x = (T ^ 0) x
      := by rw [operator_power_zero, map_id_spec, operator_power_zero, map_id_spec]
  Case k + 1
    By the induction hypothesis, ((T|_U) ^ k) x = (T ^ k) x
      := ih
    By operator_power_successor, ((T|_U) ^ (k + 1)) x =
        T (((T|_U) ^ k) x)
      := by rw [operator_power_successor, operator_composition_apply]; exact restrictOp_spec T U ‹Subspace U› ‹invariant_subspace U T› _
    Then ((T|_U) ^ (k + 1)) x = (T ^ (k + 1)) x
      := by rw [this, ‹(((T|_U) ^ k) x : V) = (T ^ k) x›,
        operator_power_successor, operator_composition_apply]

Theorem restriction_nilpotent
  Let T be a linear map from V to V.
  Suppose U is invariant under T.
  Suppose T is nilpotent.
  Then (T|_U) is nilpotent.
Proof
  Choose k ∈ ℕ such that 0 < k ∧ T ^ k = 0
    := ‹T is nilpotent›
  We claim that ∀ x : U, ((T|_U) ^ k) x = 0
    Let x : U
    By restriction_power_apply, ((T|_U) ^ k) x = (T ^ k) x
      := restriction_power_apply U ‹Subspace U› ‹invariant_subspace U T› k x
    Then (((T|_U) ^ k) x : V) = 0
      := by rw [this, ‹0 < k ∧ T ^ k = 0›.2, map_zero_apply]
    Then ((T|_U) ^ k) x = 0
      := Subtype.ext this
  We claim that ∀ x : U, ((T|_U) ^ k) x = (0 : LinearMap U U) x
    Let x : U
    Then ((T|_U) ^ k) x = (0 : LinearMap U U) x
      := by rw [map_zero_apply]; exact ‹∀ x : U, ((T|_U) ^ k) x = 0› x
  By linear_map_ext, (T|_U) ^ k = 0
    := linear_map_ext this
  Then (T|_U) is nilpotent
    := ⟨k, ‹0 < k ∧ T ^ k = 0›.1, this⟩

end SquareRootSubspaces

noncomputable abbrev componentOperator {F : RealOrComplex} {V : Type*} [VectorSpace V F]
    {m : ℕ} (T : LinearMap V V) (U : Fin m → Set V) (k : Fin m)
    (hU : ∀ j, Subspace (U j) := by all_goals assumption)
    (hT : ∀ j, invariant_subspace (U j) T := by all_goals assumption) :=
  let subspace := hU k
  let invariant := hT k
  (T|_(U k))

section DirectSumSquareRoots

Throughout, let V be a vector space over F.
Throughout, let m ∈ ℕ and U : Fin m → Set V.
Throughout, suppose ∀ k, (U k) is a subspace of V.

Theorem direct_sum_representations
  Suppose sum_space U = Set.univ.
  Suppose U is a direct sum.
  Then ∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k.
Proof
  Let x ∈ V
  We have x ∈ sum_space U
    := by rw [‹sum_space U = Set.univ›]; exact True.intro
  We have ∃! w : Fin m → V, (∀ k, w k ∈ U k) ∧ x = ∑ k, w k
    := ‹direct_sum U› x this
  Choose w ∈ Fin m → V such that (∀ k, w k ∈ U k) ∧ x = ∑ k, w k
    := Arta.Almanac.Logic.unique_exists this
  We claim that ∀ k, ∃ u : (U k), u = w k
    Let k ∈ Fin m
    Then ∃ u : (U k), u = w k
      := ⟨⟨w k, ‹(∀ k, w k ∈ U k) ∧ x = ∑ k, w k›.1 k⟩, rfl⟩
  Choose u ∈ productSpace (fun k : Fin m ↦ U k) such that ∀ k, u k = w k, and call this values
    := Classical.axiomOfChoice this
  Take u
  By sum_equal and values, (∑ k, u k) = ∑ k, w k
    := sum_equal (fun k _ ↦ values k)
  Then x = ∑ k, u k, as desired
    := ‹(∀ k, w k ∈ U k) ∧ x = ∑ k, w k›.2.trans this.symm
  Let v ∈ productSpace (fun k : Fin m ↦ U k)
    Suppose x = ∑ k, v k
    We have (∀ k, (v k : V) ∈ U k) ∧ x = ∑ k, v k
      := ⟨fun k ↦ (v k).property, this⟩
    We have (fun k ↦ (v k : V)) = w, and call this representations_equal
      := Arta.Almanac.Logic.unique_equal ‹∃! w : Fin m → V, (∀ k, w k ∈ U k) ∧ x = ∑ k, w k› this
        ‹(∀ k, w k ∈ U k) ∧ x = ∑ k, w k›
    We claim that ∀ k, v k = u k
      Let k ∈ Fin m
      By representations_equal and values, (v k : V) = (u k : V)
        := by rw [values k]; exact congrFun representations_equal k
      Then v k = u k
        := Subtype.ext this
    Then v = u
      := funext this

Theorem direct_sum_square_root
  Let T be a linear map from V to V.
  Suppose sum_space U = Set.univ.
  Suppose U is a direct sum.
  Let S : (k : Fin m) → LinearMap (U k) (U k).
  Suppose ∀ k u, S k (S k u) = T u.
  Then ∃ R : LinearMap V V, R ^ 2 = T.
Proof
  By direct_sum_representations, ∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k
    := direct_sum_representations U ‹∀ k, Subspace (U k)› ‹sum_space U = Set.univ› ‹direct_sum U›
  Define assemble = fun u : productSpace (fun k : Fin m ↦ U k) ↦ ∑ k, (u k : V)
  Define image = fun u : productSpace (fun k : Fin m ↦ U k) ↦ ∑ k, (S k (u k) : V)
  Choose f ∈ V → V such that ∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)
      using Arta.Almanac.Functions.function_of_unique_representation
    := Arta.Almanac.Functions.function_of_unique_representation (f := assemble) this image
  We claim that ∀ x y : V, f (x + y) = f x + f y
    Let x, y ∈ V
    We have ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k
      := ‹∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k› x
    Choose u ∈ productSpace (fun k : Fin m ↦ U k) such that x = ∑ k, u k
      := Arta.Almanac.Logic.unique_exists this
    We have ∃! v : productSpace (fun k : Fin m ↦ U k), y = ∑ k, v k
      := ‹∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k› y
    Choose v ∈ productSpace (fun k : Fin m ↦ U k) such that y = ∑ k, v k
      := Arta.Almanac.Logic.unique_exists this
    Define w = fun k : Fin m ↦ u k + v k
    By sum_add_distrib, (∑ k, w k) = x + y
      := by rw [‹x = ∑ k, u k›, ‹y = ∑ k, v k›]; exact sum_add_distrib _ _ _
    We have f (x + y) = ∑ k, S k (w k)
      := by rw [← this]; exact ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)› w
    We claim that ∀ k, S k (w k) = (S k (u k) : V) + S k (v k)
      Let k ∈ Fin m
      We have S k (w k) = S k (u k) + S k (v k)
        := (S k).additivity (u k) (v k)
      Then (S k (w k) : V) = (S k (u k) : V) + (S k (v k) : V)
        := congrArg (fun z : U k ↦ (z : V)) this
    By sum_equal and sum_add_distrib, (∑ k, S k (w k)) =
        (∑ k, (S k (u k) : V)) + ∑ k, S k (v k)
      := by rw [← sum_add_distrib]; exact sum_equal (fun k _ ↦ this k)
    Then f (x + y) = f x + f y
      := by rw [‹f (x + y) = ∑ k, S k (w k)›, this,
        ‹x = ∑ k, u k›, ‹y = ∑ k, v k›,
        ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)›,
        ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)›]
  We claim that ∀ a : F, ∀ x : V, f (a • x) = a • f x
    Let a ∈ F
    Let x ∈ V
    We have ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k
      := ‹∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k› x
    Choose u ∈ productSpace (fun k : Fin m ↦ U k) such that x = ∑ k, u k
      := Arta.Almanac.Logic.unique_exists this
    Define w = fun k : Fin m ↦ a • u k
    By 1.31, a • (0 : V) = 0
      := smul_zero a
    We have ∀ y z : V, a • (y + z) = a • y + a • z
      := VectorSpace.distributivity_over_vectors a
    By sum_map, a • (∑ k, u k) = ∑ k, (w k : V)
      := sum_map Finset.univ (f := fun z : V ↦ a • z) _ ‹a • (0 : V) = 0› this
    Then a • x = ∑ k, w k
      := by rw [‹x = ∑ k, u k›]; exact this
    We have f (a • x) = ∑ k, S k (w k)
      := by rw [this]; exact ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)› w
    We claim that ∀ k, S k (w k) = a • (S k (u k) : V)
      Let k ∈ Fin m
      We have S k (w k) = a • S k (u k)
        := (S k).homogeneity a (u k)
      Then (S k (w k) : V) = a • (S k (u k) : V)
        := congrArg (fun z : U k ↦ (z : V)) this
    By sum_map, a • (∑ k, S k (u k)) = ∑ k, a • (S k (u k) : V)
      := sum_map Finset.univ (f := fun z : V ↦ a • z) _ ‹a • (0 : V) = 0›
        ‹∀ y z : V, a • (y + z) = a • y + a • z›
    By sum_equal, (∑ k, S k (w k)) = a • ∑ k, (S k (u k) : V)
      := by rw [this]; exact sum_equal (fun k _ ↦ ‹∀ k, (S k (w k) : V) = a • (S k (u k) : V)› k)
    Then f (a • x) = a • f x
      := by rw [‹f (a • x) = ∑ k, S k (w k)›, this,
        ‹x = ∑ k, u k›,
        ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)›]
  Choose R ∈ LinearMap V V such that ∀ x : V, R x = f x
    := ⟨⟨f, ‹∀ x y : V, f (x + y) = f x + f y›, this⟩, fun _ ↦ rfl⟩
  We claim that ∀ x : V, (R ^ 2) x = T x
    Let x ∈ V
    We have ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k
      := ‹∀ x : V, ∃! u : productSpace (fun k : Fin m ↦ U k), x = ∑ k, u k› x
    Choose u ∈ productSpace (fun k : Fin m ↦ U k) such that x = ∑ k, u k
      := Arta.Almanac.Logic.unique_exists this
    Define w = fun k : Fin m ↦ S k (u k)
    We have R x = ∑ k, w k
      := by rw [‹∀ x : V, R x = f x›, ‹x = ∑ k, u k›]; exact
        ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)› u
    By operator_power_two, (R ^ 2) x = ∑ k, S k (w k)
      := by rw [operator_power_two, operator_composition_apply, this, ‹∀ x : V, R x = f x›]; exact
        ‹∀ u : productSpace (fun k : Fin m ↦ U k), f (∑ k, u k) = ∑ k, S k (u k)› w
    We claim that ∀ k, S k (w k) = T (u k)
      Let k ∈ Fin m
      Because ∀ j x, S j (S j x) = T x, S k (w k) = T (u k)
        := ‹∀ k u, S k (S k u) = T u› k (u k)
    By sum_equal, (∑ k, S k (w k)) = ∑ k, T (u k)
      := sum_equal (fun k _ ↦ this k)
    By 3.10, T 0 = 0
      := linear_map_zero T
    By sum_map, T (∑ k, u k) = ∑ k, T (u k)
      := sum_map Finset.univ (f := T) _ this T.additivity
    Then (R ^ 2) x = T x
      := by rw [‹(R ^ 2) x = ∑ k, S k (w k)›,
        ‹(∑ k, S k (w k)) = ∑ k, T (u k)›, ← this,
        ← ‹x = ∑ k, u k›]
  Take R
  By linear_map_ext, R ^ 2 = T
    := linear_map_ext this

end DirectSumSquareRoots

Definition squareConvolution
  Let m ∈ ℕ and a : ℕ → F.
  Define squareConvolution m a = fun k : ℕ ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i.val + j.val = k then a i.val ⋅ a j.val else 0.

Theorem square_expansion
  Let m ∈ ℕ and a : ℕ → F and z ∈ F.
  Then (∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ^ 2 =
    ∑ k : Fin (2 ⋅ m + 1), squareConvolution m a k.val ⋅ z ^ k.val.
Proof
  By product_of_sums,
      (∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ⋅
        (∑ j : Fin (m + 1), a j.val ⋅ z ^ j.val) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (a i.val ⋅ z ^ i.val) ⋅ (a j.val ⋅ z ^ j.val)
    := product_of_sums _ _
  Then (∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ^ 2 =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (a i.val ⋅ z ^ i.val) ⋅ (a j.val ⋅ z ^ j.val)
    := by rw [← this]; ring
  We claim that ∀ i j : Fin (m + 1),
      (a i.val ⋅ z ^ i.val) ⋅ (a j.val ⋅ z ^ j.val) =
        (a i.val ⋅ a j.val) ⋅ z ^ (i.val + j.val)
    Let i, j ∈ Fin (m + 1)
    Then (a i.val ⋅ z ^ i.val) ⋅ (a j.val ⋅ z ^ j.val) =
        (a i.val ⋅ a j.val) ⋅ z ^ (i.val + j.val)
      := by ring
  By sum_equal, (∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ^ 2 =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (a i.val ⋅ a j.val) ⋅ z ^ (i.val + j.val)
    := by rw [‹(∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ^ 2 =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (a i.val ⋅ z ^ i.val) ⋅ (a j.val ⋅ z ^ j.val)›]; exact
          sum_equal (fun i _ ↦ sum_equal (fun j _ ↦ this i j))
  Define f = fun i j : ℕ ↦ a i ⋅ a j
  Define g = fun k : ℕ ↦ z ^ k
  By sum_pairs_weighted_by_total,
      (∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val) ^ 2 =
        ∑ k : Fin (2 ⋅ m + 1), squareConvolution m a k.val ⋅ z ^ k.val
    := by rw [this]; exact sum_pairs_weighted_by_total m f g

Theorem square_convolution_zero
  Let m ∈ ℕ and a : ℕ → F.
  Then squareConvolution m a 0 = a 0 ⋅ a 0.
Proof
  We have 0 ≤ m
    := by omega
  By sum_convolution, squareConvolution m a 0 = ∑ i : Fin 1, if i.val ≤ 0 then a i.val ⋅ a (0 - i.val) else 0
    := sum_convolution (fun i j ↦ a i ⋅ a j) this
  By sum_initial_last and sum_fin_zero, squareConvolution m a 0 = a 0 ⋅ a 0
    := by rw [this, sum_initial_last, sum_fin_zero]; simp only [Fin.val_last, Nat.le_refl, ite_eq_left]; ring

Theorem square_convolution_positive
  Let m, k ∈ ℕ and a : ℕ → F.
  Suppose 0 < k.
  Suppose k ≤ m.
  Suppose a 0 = 1.
  Then squareConvolution m a k =
    2 ⋅ a k + ∑ i : Fin k, if i.val = 0 then 0 else a i.val ⋅ a (k - i.val).
Proof
  Define f = fun i : ℕ ↦ if i ≤ k then a i ⋅ a (k - i) else 0
  Define s = ∑ i : Fin k, if i.val = 0 then 0 else f i.val
  We claim that ∀ i : Fin k, (if i.val = 0 then 0 else f i.val) =
      if i.val = 0 then 0 else a i.val ⋅ a (k - i.val), and call this terms
    Let i ∈ Fin k
    We have i.val ≤ k
      := by omega
    We have f i.val = a i.val ⋅ a (k - i.val)
      := ite_eq_left this
    Then (if i.val = 0 then 0 else f i.val) = if i.val = 0 then 0 else a i.val ⋅ a (k - i.val)
      := by rw [this]
  We claim that s = ∑ i : Fin k, if i.val = 0 then 0 else a i.val ⋅ a (k - i.val), and call this middle_sum
    By terms and sum_equal, s = ∑ i : Fin k, if i.val = 0 then 0 else a i.val ⋅ a (k - i.val)
      := sum_equal (fun i _ ↦ terms i)
  By sum_convolution, squareConvolution m a k = ∑ i : Fin (k + 1), f i.val
    := sum_convolution (fun i j ↦ a i ⋅ a j) ‹k ≤ m›
  By sum_initial_last, squareConvolution m a k = (∑ i : Fin k, f i.val) + f k
    := by rw [this, sum_initial_last]; exact rfl
  By sum_split_zero, (∑ i : Fin k, f i.val) = f 0 + s
    := sum_split_zero f ‹0 < k›
  Then squareConvolution m a k = f 0 + s + f k
    := by rw [‹squareConvolution m a k = (∑ i : Fin k, f i.val) + f k›, this]
  By middle_sum, squareConvolution m a k =
      2 ⋅ a k + ∑ i : Fin k, if i.val = 0 then 0 else a i.val ⋅ a (k - i.val)
    := by rw [this, ← middle_sum]; simp only [f, Nat.zero_le, Nat.le_refl, ite_eq_left, Nat.sub_zero, Nat.sub_self, ‹a 0 = 1›]; ring

Theorem square_root_coefficients
  Let m ∈ ℕ.
  Then ∃ a : ℕ → F, a 0 = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ m →
    2 ⋅ a j + (∑ i : Fin j, if i.val = 0 then 0 else a i.val ⋅ a (j - i.val)) =
      if j = 1 then 1 else 0.
Proof
  We use induction on m
  Case 0
    Take fun _ ↦ 1
    We claim that ∀ j : ℕ, 0 < j → j ≤ 0 →
        2 ⋅ 1 + (∑ i : Fin j, if i.val = 0 then 0 else (1 : F) ⋅ 1) =
          if j = 1 then 1 else 0
      Let j ∈ ℕ
      Suppose 0 < j
      Suppose j ≤ 0
      Thus (2 ⋅ 1 + (∑ i : Fin j, if i.val = 0 then 0 else (1 : F) ⋅ 1) =
          if j = 1 then 1 else 0)
        := by omega
    Then ((1 : F) = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ 0 →
        2 ⋅ 1 + (∑ i : Fin j, if i.val = 0 then 0 else (1 : F) ⋅ 1) =
          if j = 1 then 1 else 0)
      := ⟨rfl, this⟩
  Case m + 1
    By the induction hypothesis, choose a : ℕ → F such that
        a 0 = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ m →
          2 ⋅ a j + (∑ i : Fin j, if i.val = 0 then 0 else a i.val ⋅ a (j - i.val)) =
            if j = 1 then 1 else 0, and call this coefficients
      := ih
    Define c = ((if m + 1 = 1 then 1 else 0) -
      (∑ i : Fin (m + 1), if i.val = 0 then 0 else a i.val ⋅ a (m + 1 - i.val))) / 2
    Define b = fun j : ℕ ↦ if j < m + 1 then a j else c
    We have 0 < m + 1
      := by omega
    By coefficients, b 0 = 1
      := by simp only [b, ite_eq_left this]; exact coefficients.1
    We claim that ∀ j : ℕ, 0 < j → j ≤ m + 1 →
        2 ⋅ b j + (∑ i : Fin j, if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
          if j = 1 then 1 else 0
      Let j ∈ ℕ
      Suppose 0 < j
      Suppose j ≤ m + 1
      We claim that ∀ i : Fin j,
          (if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
            if i.val = 0 then 0 else a i.val ⋅ a (j - i.val)
        Let i ∈ Fin j
        We consider the cases of i.val = 0
        Case i.val ≠ 0
          We have i.val < m + 1
            := by omega
          Then b i.val = a i.val
            := by simp only [b, ite_eq_left this]
          We have j - i.val < m + 1
            := by omega
          Then b (j - i.val) = a (j - i.val)
            := by simp only [b, ite_eq_left this]
          Then b i.val ⋅ b (j - i.val) = a i.val ⋅ a (j - i.val)
            := by rw [‹b i.val = a i.val›, this]
      By sum_equal, (∑ i : Fin j, if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
          ∑ i : Fin j, if i.val = 0 then 0 else a i.val ⋅ a (j - i.val), and call this lower_terms
        := sum_equal (fun i _ ↦ this i)
      We consider the cases of j = m + 1
      Case j = m + 1
        We have ¬ j < m + 1
          := by omega
        Then b j = c
          := by simp only [b, ite_eq_right this]
        By lower_terms, (2 ⋅ b j +
            (∑ i : Fin j, if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
              if j = 1 then 1 else 0)
          := by rw [this, lower_terms, ‹j = m + 1›]; simp only [c]; ring
      Case j ≠ m + 1
        We have j ≤ m
          := by omega
        We have j < m + 1
          := by omega
        Then b j = a j
          := by simp only [b, ite_eq_left this]
        By lower_terms and coefficients,
            (2 ⋅ b j + (∑ i : Fin j, if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
              if j = 1 then 1 else 0)
          := by rw [this, lower_terms]; exact coefficients.2 j ‹0 < j› ‹j ≤ m›
    Take b
    Then (b 0 = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ m + 1 →
        2 ⋅ b j + (∑ i : Fin j, if i.val = 0 then 0 else b i.val ⋅ b (j - i.val)) =
          if j = 1 then 1 else 0)
      := ⟨‹b 0 = 1›, this⟩

section NilpotentSquareRoots

Throughout, let V be a vector space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

Theorem 8.39 identity_add_nilpotent_sqrt (identity plus nilpotent has a square root)
  Let T be a linear map from V to V.
  Suppose T is nilpotent.
  Then ∃ R : LinearMap V V, R ^ 2 = I + T.
Proof
  Choose r ∈ ℕ such that 0 < r ∧ T ^ r = 0
    := ‹T is nilpotent›
  Define m = r + 1
  We claim that ∀ k : ℕ, m < k → T ^ k = 0, and call this higher_powers
    Let k ∈ ℕ
    Suppose m < k
    Then r ≤ k
      := by simp only [m] at this; omega
    By operator_power_vanishes, T ^ k = 0
      := operator_power_vanishes ‹0 < r ∧ T ^ r = 0›.2 k this
  By square_root_coefficients, choose a : ℕ → F such that
      a 0 = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ m →
        2 ⋅ a j + (∑ i : Fin j, if i.val = 0 then 0 else a i.val ⋅ a (j - i.val)) =
          if j = 1 then 1 else 0, and call this chosen_coefficients
    := square_root_coefficients m
  Define c = squareConvolution m a
  By square_convolution_zero and chosen_coefficients, c 0 = 1
    := by simp only [c]; rw [square_convolution_zero, chosen_coefficients.1]; ring
  We claim that ∀ k : ℕ, 0 < k → k ≤ m → c k = if k = 1 then 1 else 0,
      and call this lower_coefficients
    Let k ∈ ℕ
    Suppose 0 < k
    Suppose k ≤ m
    By square_convolution_positive and chosen_coefficients,
        (c k = if k = 1 then 1 else 0)
      := by rw [← chosen_coefficients.2 k ‹0 < k› ‹k ≤ m›]; exact
        square_convolution_positive ‹0 < k› ‹k ≤ m› chosen_coefficients.1
  Define p = fun z : F ↦ ∑ i : Fin (m + 1), a i.val ⋅ z ^ i.val
  We have p is a polynomial
    := ⟨m, (fun i ↦ a i.val), fun _ ↦ rfl⟩
  Define q = (p ⋅ p)
  By polynomial_product_polynomial, q is a polynomial
    := polynomial_product_polynomial ‹p is a polynomial› ‹p is a polynomial›
  We claim that ∀ z : F, q z = ∑ k : Fin (2 ⋅ m + 1), c k.val ⋅ z ^ k.val
    Let z ∈ F
    By square_expansion, (p z) ^ 2 = ∑ k : Fin (2 ⋅ m + 1), c k.val ⋅ z ^ k.val
      := square_expansion m a z
    We have q z = (p z) ^ 2
      := by exact (show p z ⋅ p z = p z ^ 2 from by ring)
    Then q z = ∑ k : Fin (2 ⋅ m + 1), c k.val ⋅ z ^ k.val
      := this.trans ‹(p z) ^ 2 = ∑ k : Fin (2 ⋅ m + 1), c k.val ⋅ z ^ k.val›
  Define R = p(T)
  By operator_power_two, R ^ 2 = R ⋅ R
    := operator_power_two R
  By 5.17, R ^ 2 = q(T)
    := by rw [this]; exact (polyApply_mul (q := p) (T := T)
      ‹p is a polynomial› ‹p is a polynomial›).1.symm
  By polynomialEvaluation_spec, R ^ 2 = ∑ k : Fin (2 ⋅ m + 1), c k.val • T ^ k.val
    := by
      rw [this]
      exact (polynomialEvaluation_spec q T) ‹q is a polynomial› (2 ⋅ m)
        (fun k ↦ c k.val) ‹∀ z : F, q z = ∑ k : Fin (2 ⋅ m + 1), c k.val ⋅ z ^ k.val›
  Define f = fun k : Fin (2 ⋅ m + 1) ↦ c k.val • T ^ k.val
  Choose u ∈ Fin (2 ⋅ m + 1) such that u.val = 0
    := ⟨⟨0, by omega⟩, rfl⟩
  Choose v ∈ Fin (2 ⋅ m + 1) such that v.val = 1
    := ⟨⟨1, by omega⟩, rfl⟩
  We claim that u ≠ v
    Suppose u = v
    This is a contradiction
  We have f u = I
    := by simp only [f]; rw [‹u.val = 0›, ‹c 0 = 1›, operator_power_zero,
      VectorSpace.multiplicative_identity]
  We have 1 ≤ m
    := by omega
  We have 0 < 1
    := by omega
  By lower_coefficients, c 1 = 1
    := by rw [lower_coefficients 1 this ‹1 ≤ m›]; exact rfl
  Then f v = T
    := by simp only [f]; rw [‹v.val = 1›, this, operator_power_one,
      VectorSpace.multiplicative_identity]
  We claim that ∀ k : Fin (2 ⋅ m + 1), k ≠ u ∧ k ≠ v → f k = 0
    Let k ∈ Fin (2 ⋅ m + 1)
    Suppose k ≠ u ∧ k ≠ v
    We claim that k.val ≠ 0
      Suppose k.val = 0
      Then k = u
        := Fin.ext (by rw [this, ‹u.val = 0›])
      This is a contradiction
    We claim that k.val ≠ 1
      Suppose k.val = 1
      Then k = v
        := Fin.ext (by rw [this, ‹v.val = 1›])
      This is a contradiction
    We consider the cases of k.val ≤ m
    Case k.val ≤ m
      We have 0 < k.val
        := by omega
      By lower_coefficients, c k.val = 0
        := by rw [lower_coefficients k.val this ‹k.val ≤ m›, ite_eq_right ‹k.val ≠ 1›]
      Then f k = 0
        := by simp only [f]; rw [this, zero_smul]
    Case ¬ k.val ≤ m
      We have m < k.val
        := by omega
      By higher_powers, T ^ k.val = 0
        := higher_powers k.val this
      Then f k = 0
        := by simp only [f]; rw [this, smul_zero]
  By sum_two_entries, (∑ k, f k) = f u + f v
    := sum_two_entries ‹u ≠ v› this
  Then (∑ k, f k) = I + T
    := by rw [this, ‹f u = I›, ‹f v = T›]
  Then R ^ 2 = I + T
    := ‹R ^ 2 = ∑ k : Fin (2 ⋅ m + 1), c k.val • T ^ k.val›.trans this
  Take R
  Then R ^ 2 = I + T
    := this

end NilpotentSquareRoots

section ComplexSquareRoots

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

section
open Corpus.Axler hiding Injective
open Arta.Almanac.Functions
Theorem exists_eigenvalue_list
  Let T be a linear map from W to W.
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T.
Proof
  By 5.47, choose n ∈ ℕ and v : Fin n → W such that
      v is a basis of W ∧ (ℳ(T, v)) is upper triangular
    := complex_upper_triangular ‹IsFiniteDimensional W› T
  Define S = Finset.univ.image (fun j : Fin n ↦ ℳ(T, v) j j)
  By Arta.Almanac.FiniteSets.enumerate_finset, Nonempty (Fin S.card ≃ S)
    := Arta.Almanac.FiniteSets.enumerate_finset (s := S) rfl
  Define e = Classical.choice this
  Define μ = fun k : Fin S.card ↦ (e k).val
  We claim that μ is injective
    Let i, j ∈ Fin S.card
    Suppose μ i = μ j
    Then e i = e j
      := Subtype.ext this
    By Arta.Almanac.FiniteSets.equiv_injective, i = j
      := Arta.Almanac.FiniteSets.equiv_injective e this
  We claim that ∀ a : ℂ, a is an eigenvalue of T → ∃ k, μ k = a
    Let a ∈ ℂ
    Suppose a is an eigenvalue of T
    By 5.41, choose j ∈ Fin n such that ℳ(T, v) j j = a
      := (eigenvalues_upper_triangular
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.1
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.2 a).mp
          ‹a is an eigenvalue of T›
    We have ∃ j ∈ (Finset.univ : Finset (Fin n)), ℳ(T, v) j j = a
      := ⟨j, Arta.Almanac.FiniteSets.member_univ j, this⟩
    By Arta.Almanac.FiniteSets.member_image, a ∈ S
      := (Arta.Almanac.FiniteSets.member_image _ _ _).mpr this
    Define b = (⟨a, this⟩ : S)
    By Arta.Almanac.FiniteSets.apply_inverse, e (e.symm b) = b
      := Arta.Almanac.FiniteSets.apply_inverse e b
    Then μ (e.symm b) = a
      := congrArg Subtype.val this
    Take e.symm b
    Then μ (e.symm b) = a
      := this
  We claim that ∀ a : ℂ, (∃ k, μ k = a) → a is an eigenvalue of T
    Let a ∈ ℂ
    Suppose ∃ k, μ k = a
    Choose k ∈ Fin S.card such that μ k = a
      := this
    We have μ k ∈ S
      := (e k).property
    Then a ∈ S
      := by rw [← ‹μ k = a›]; exact this
    By Arta.Almanac.FiniteSets.member_image, choose j ∈ Fin n such that
        j ∈ Finset.univ ∧ ℳ(T, v) j j = a
      := (Arta.Almanac.FiniteSets.member_image _ _ _).mp this
    By 5.41, a is an eigenvalue of T
      := (eigenvalues_upper_triangular
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.1
        ‹IsBasis v Set.univ ∧ upper_triangular_matrix ℳ(T, v)›.2 a).mpr
          ⟨j, this.2⟩
  Take S.card
  Take μ
  Then μ lists the distinct eigenvalues of T
    := ⟨‹Function.Injective μ›, fun a ↦
      ⟨‹∀ a : ℂ, a is an eigenvalue of T → ∃ k, μ k = a› a,
        ‹∀ a : ℂ, (∃ k, μ k = a) → a is an eigenvalue of T› a⟩⟩

end

Theorem shifted_nilpotent_square_root
  Let N be a linear map from W to W.
  Let a ∈ ℂ.
  Suppose a ≠ 0.
  Suppose N is nilpotent.
  Then ∃ R : LinearMap (F := ℂ) W W, R ^ 2 = a • I + N.
Proof
  By scalar_multiple_nilpotent, (a⁻¹ • N) is nilpotent
    := scalar_multiple_nilpotent (T := N) a⁻¹ ‹N is nilpotent›
  By 8.39, choose S ∈ LinearMap (F := ℂ) W W such that S ^ 2 = I + a⁻¹ • N
    := identity_add_nilpotent_sqrt ‹IsFiniteDimensional W›
      ‹W ≠ {0}› this
  By Arta.Almanac.Complex.square_root, choose r ∈ ℂ such that r ^ 2 = a
    := Arta.Almanac.Complex.square_root a
  By operator_power_smul, (r • S) ^ 2 = r ^ 2 • S ^ 2
    := operator_power_smul S r 2
  We have a ⋅ a⁻¹ = 1
    := ScalarField.multiplicative_inverse a ‹a ≠ 0›
  Take r • S
  Then (r • S) ^ 2 = a • I + N
    := by rw (transparency := .default) [‹(r • S) ^ 2 = r ^ 2 • S ^ 2›, ‹r ^ 2 = a›,
      ‹S ^ 2 = I + a⁻¹ • N›, VectorSpace.distributivity_over_vectors (F := ℂ),
      ← VectorSpace.scalar_associativity (F := ℂ), ‹a ⋅ a⁻¹ = 1›, VectorSpace.multiplicative_identity (F := ℂ)]

Theorem 8.41 invertible_has_sqrt (over ℂ, invertible operators have square roots)
  Let T be a linear map from W to W.
  Suppose T is invertible.
  Then ∃ R : LinearMap (F := ℂ) W W, R ^ 2 = T.
Proof
  By exists_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
    := exists_eigenvalue_list ‹IsFiniteDimensional W› ‹W ≠ {0}› T
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
    := ‹∃ μ : Fin m → ℂ, eigenvalues μ T›
  Define U = fun k : Fin m ↦ G(μ k, T)
  We claim that ∀ k, (U k) is a subspace of W, and call this hU
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  By 8.22, (∀ k, (U k) is invariant under T) ∧
      (∀ k, (generalizedRestriction T (μ k)) is nilpotent) ∧
      sum_space U = Set.univ ∧ U is a direct sum, and call this decomposition
    := generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›
  By 3.63, T is injective
    := ((invertible_iff T).mp ‹T is invertible›).1
  We claim that (∀ k, ∃ R : LinearMap (F := ℂ) (U k) (U k),
      ∀ u, R (R u) = T u)
    Let k ∈ Fin m
    By hU, (U k) is a subspace of W
      := hU k
    We have (μ k) is an eigenvalue of T
      := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
    Choose v ∈ W such that v ≠ 0 ∧ T v = μ k • v
      := this
    We claim that μ k ≠ 0
      Suppose μ k = 0
      Then T v = 0
        := by rw (transparency := .default) [‹v ≠ 0 ∧ T v = μ k • v›.2, this, zero_smul (F := ℂ)]
      By 3.10, T v = T 0
        := by rw [linear_map_zero T]; exact this
      Then v = 0
        := ‹Function.Injective T› this
      This is a contradiction
    By eigenspace_subset_generalized, v ∈ U k
      := eigenspace_subset_generalized ‹IsFiniteDimensional W›
        ‹W ≠ {0}› (μ k) T ‹v ≠ 0 ∧ T v = μ k • v›.2
    By subspace_carrier_nonzero, (Set.univ : Set (U k)) ≠ {0}
      := subspace_carrier_nonzero (U := U k) ‹Subspace (U k)› this ‹v ≠ 0 ∧ T v = μ k • v›.1
    By 2.25, (U k) is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional W› ‹Subspace (U k)›
    By subspace_carrier_finite, (Set.univ : Set (U k)) is finite-dimensional
      := subspace_carrier_finite (U := U k) ‹Subspace (U k)› this
    Define M = T - μ k • I
    Define N = generalizedRestriction T (μ k)
    By decomposition, N is nilpotent
      := decomposition.2.1 k
    By shifted_nilpotent_square_root, choose R ∈ LinearMap (F := ℂ) (U k) (U k)
        such that R ^ 2 = μ k • I (F := ℂ) (V := U k) + N
      := shifted_nilpotent_square_root ‹IsFiniteDimensional (Set.univ : Set (U k))›
        ‹(Set.univ : Set (U k)) ≠ {0}› ‹μ k ≠ 0› this
    Define A = μ k • I (F := ℂ) (V := U k) + N
    Take R
    Let u : U k
    By operator_power_two, R (R u) = A u
      := by rw [← operator_composition_apply, ← operator_power_two, ‹R ^ 2 = μ k • I (F := ℂ) (V := U k) + N›]
    By generalizedEigenspace_shift_invariant, (U k) is invariant under M
      := generalizedEigenspace_shift_invariant ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
    We have N u = M u
      := restrictOp_spec M (U k) ‹Subspace (U k)› this u
    By operator_difference_apply, N u = T u - μ k • u
      := by rw (transparency := .default) [this, operator_difference_apply, map_smul_apply (F := ℂ), map_id_spec]; exact rfl
    We have R (R u) = μ k • u + (T u - μ k • u)
      := by
        rw (transparency := .default) [‹R (R u) = A u›, map_add_apply, map_smul_apply (F := ℂ), map_id_spec]
        exact congrArg (fun z : W ↦ μ k • (u : W) + z) this
    By VectorSpace.associativity,
        μ k • u + (T u - μ k • u) = μ k • u + T u - μ k • u
      := (VectorSpace.associativity (μ k • (u : W)) (T u) (-(μ k • (u : W)))).symm
    By translate_difference, R (R u) = T u
      := by rw [‹(R (R u) : W) = μ k • (u : W) + (T u - μ k • (u : W))›, this]; exact
        translate_difference (μ k • (u : W)) (T u)
  Choose S : (k : Fin m) → LinearMap (F := ℂ) (U k) (U k)
      such that ∀ k u, S k (S k u) = T u
    := Classical.axiomOfChoice this
  By direct_sum_square_root and decomposition, ∃ R : LinearMap (F := ℂ) W W, R ^ 2 = T
    := direct_sum_square_root U hU decomposition.2.2.1 decomposition.2.2.2 this

end ComplexSquareRoots

section JordanBases

Throughout, let V be a vector space over F.

Definition 8.44 IsJordanBasis (Jordan basis)
  Let n ∈ ℕ and v : Fin n → V.
  Let T be a linear map from V to V.
  v is a Jordan basis for T iff v is a basis of V ∧
    ∃ m : ℕ, ∃ d : Fin m → ℕ, ∃ μ : Fin m → F,
      ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → F,
        (ℳ(T, v)) has diagonal blocks B of sizes d ∧
        ∀ k i j, B k i j = if i = j then μ k else if i.val + 1 = j.val then 1 else 0.

Definition JordanChains
  Let T be a linear map from V to V.
  T has Jordan chains iff
    ∃ m : ℕ, ∃ d : Fin m → ℕ, ∃ μ : Fin m → F,
      ∃ b : (k : Fin m) → Fin (d k) → V,
        (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
        ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i.

Theorem jordan_basis_reindex
  Let n, r ∈ ℕ and v : Fin r → V and e : Fin n ≃ Fin r.
  Suppose v is a basis of V.
  Then (fun i ↦ v (e i)) is a basis of V.
Proof
  By 2.28, ∀ x : V, ∃! a : Fin r → F, x = ∑ j, a j • v j
    := (isBasis_iff_unique v).mp ‹IsBasis v Set.univ›
  We claim that ∀ x : V, ∃! b : Fin n → F, x = ∑ i, b i • v (e i)
    Let x ∈ V
    We have ∃! a : Fin r → F, x = ∑ j, a j • v j
      := ‹∀ x : V, ∃! a : Fin r → F, x = ∑ j, a j • v j› x
    Choose a ∈ Fin r → F such that x = ∑ j, a j • v j
      := Arta.Almanac.Logic.unique_exists this
    Define b = fun i : Fin n ↦ a (e i)
    Take b
    By sum_reindex, x = ∑ i, b i • v (e i), as desired
      := by rw [‹x = ∑ j, a j • v j›]; exact (sum_reindex e (fun j ↦ a j • v j)).symm
    Let c ∈ Fin n → F
      Suppose x = ∑ i, c i • v (e i)
      Define d = fun j : Fin r ↦ c (e.symm j)
      We claim that ∀ j, c (e.symm j) • v (e (e.symm j)) = d j • v j
        Let j ∈ Fin r
        By Arta.Almanac.FiniteSets.apply_inverse, c (e.symm j) • v (e (e.symm j)) = d j • v j
          := by rw [Arta.Almanac.FiniteSets.apply_inverse]
      By sum_reindex, (∑ i, c i • v (e i)) = ∑ j, c (e.symm j) • v (e (e.symm j))
        := (sum_reindex e.symm (fun i ↦ c i • v (e i))).symm
      By sum_equal, (∑ i, c i • v (e i)) = ∑ j, d j • v j
        := by rw [this]; exact
          sum_equal (fun j _ ↦ ‹∀ j, c (e.symm j) • v (e (e.symm j)) = d j • v j› j)
      Then x = ∑ j, d j • v j
        := ‹x = ∑ i, c i • v (e i)›.trans this
      We have d = a
        := Arta.Almanac.Logic.unique_equal ‹∃! a : Fin r → F, x = ∑ j, a j • v j›
          this ‹x = ∑ j, a j • v j›
      We claim that ∀ i, c i = b i
        Let i ∈ Fin n
        We have c (e.symm (e i)) = a (e i)
          := congrFun ‹d = a› (e i)
        By Arta.Almanac.FiniteSets.inverse_apply, c i = b i
          := by rw [Arta.Almanac.FiniteSets.inverse_apply] at this; exact this
      Then c = b
        := funext this
  By 2.28, (fun i ↦ v (e i)) is a basis of V
    := (isBasis_iff_unique _).mpr this

Theorem jordan_direct_sum_basis
  Suppose V is finite-dimensional.
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let U ∈ Fin m → Set V.
  Let b ∈ (k : Fin m) → Fin (d k) → V.
  Suppose ∀ k, (U k) is a subspace of V.
  Suppose ∀ k, (b k) is a basis of (U k).
  Suppose U is a direct sum.
  Suppose dim V = ∑ k, d k.
  Then (Arta.Almanac.FiniteSums.concat b) is a basis of V.
Proof
  Define v = Arta.Almanac.FiniteSums.concat b
  We claim that v is linearly independent
    Let a ∈ Fin (∑ k, d k) → F
    Suppose (∑ i, a i • v i) = 0
    Define u = fun k : Fin m ↦ ∑ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j
    We claim that ∀ k, u k ∈ U k
      Let k ∈ Fin m
      We have (b k) is a basis of (U k)
        := ‹∀ k, IsBasis (b k) (U k)› k
      We have (U k) is a subspace of V
        := ‹∀ k, Subspace (U k)› k
      We claim that ∀ j, a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ U k
        Let j ∈ Fin (d k)
        By basis_vectors_mem, b k j ∈ U k
         := basis_vectors_mem ‹IsBasis (b k) (U k)› j
        Then a (finSigmaFinEquiv ⟨k, j⟩) • b k j ∈ U k, as desired
         := ‹Subspace (U k)›.2.1 _ _ this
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
  By isBasis_of_linIndep, v is a basis of V, as desired
    := isBasis_of_linIndep ‹IsFiniteDimensional V›
      ‹dim V = ∑ k, d k›.symm this

Theorem jordan_matrix_of_blocks
  Let T be a linear map from V to V.
  Let m ∈ ℕ.
  Let d ∈ Fin m → ℕ.
  Let b ∈ (k : Fin m) → Fin (d k) → V.
  Let B ∈ (k : Fin m) → Fin (d k) → Fin (d k) → F.
  Suppose (Arta.Almanac.FiniteSums.concat b) is a basis of V.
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
    Define action = fun i : Fin (∑ k, d k) ↦ fun c : F ↦ c • v i
    We claim that ∀ i, action i 0 = 0
      Let i ∈ Fin (∑ k, d k)
      By zero_smul, action i 0 = 0, as desired
        := zero_smul (v i)
    We claim that ∀ i a c, action i (a + c) = action i a + action i c
      Let i ∈ Fin (∑ k, d k)
      Let a, c ∈ F
      By VectorSpace.distributivity_over_scalars, action i (a + c) = action i a + action i c, as desired
        := VectorSpace.distributivity_over_scalars a c (v i)
    By Arta.Almanac.FiniteSums.sum_inserted_terms,
        (∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩)
      := by
        rw [‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ i, column i • v i›]
        exact Arta.Almanac.FiniteSums.sum_inserted_terms (e := embedding) (b := coefficients)
         (h := action) ‹∀ i, action i 0 = 0› this
    We claim that ∀ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩) = B k r s • b k r
      Let r ∈ Fin (d k)
      By Arta.Almanac.FiniteSums.concat_at, v (finSigmaFinEquiv ⟨k, r⟩) = b k r
        := Arta.Almanac.FiniteSums.concat_at b r
      Then B k r s • v (finSigmaFinEquiv ⟨k, r⟩) = B k r s • b k r, as desired
        := congrArg (fun w : V ↦ B k r s • w) this
    By Arta.Almanac.FiniteSums.sum_equal,
        (∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • b k r
      := by rw [‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • v (finSigmaFinEquiv ⟨k, r⟩)›]; exact
        Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    By Arta.Almanac.FiniteSums.concat_at, v (finSigmaFinEquiv ⟨k, s⟩) = b k s
      := Arta.Almanac.FiniteSums.concat_at b s
    Then T (v (finSigmaFinEquiv ⟨k, s⟩)) = ∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i, as desired
      := by rw [this, ‹∀ k s, T (b k s) = ∑ r, B k r s • b k r› k s,
        ‹(∑ i, A i (finSigmaFinEquiv ⟨k, s⟩) • v i) = ∑ r, B k r s • b k r›]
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

Theorem jordan_basis_of_chains
  Let T be a linear map from V to V.
  Suppose T has Jordan chains.
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a Jordan basis for T.
Proof
  Choose m ∈ ℕ such that ∃ d : Fin m → ℕ, ∃ μ : Fin m → F,
      ∃ b : (k : Fin m) → Fin (d k) → V,
        (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
        ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := ‹JordanChains T›
  Choose d ∈ Fin m → ℕ such that ∃ μ : Fin m → F,
      ∃ b : (k : Fin m) → Fin (d k) → V,
        (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
        ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := this
  Choose μ ∈ Fin m → F such that ∃ b : (k : Fin m) → Fin (d k) → V,
      (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
      ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := this
  Choose b : (k : Fin m) → Fin (d k) → V such that
      (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
      ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i,
      and call this chains
    := this
  Define B = fun k : Fin m ↦ fun i j : Fin (d k) ↦ if i = j then μ k else if i.val + 1 = j.val then 1 else 0
  By jordan_matrix_of_blocks and chains, ℳ(T, concat b) has diagonal blocks B of sizes d
    := jordan_matrix_of_blocks chains.2.1 chains.1 chains.2.2
  Take ∑ k, d k
  Take concat b
  By chains, (concat b) is a Jordan basis for T
    := ⟨chains.2.1, m, d, μ, B, this, fun _ _ _ ↦ rfl⟩

Theorem jordan_chains_of_basis
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V.
  Suppose v is a Jordan basis for T.
  Then T has Jordan chains.
Proof
  We have v is a basis of V
    := ‹IsJordanBasis v T›.1
  Choose m ∈ ℕ such that ∃ d : Fin m → ℕ, ∃ μ : Fin m → F,
      ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → F,
        ℳ(T, v) has diagonal blocks B of sizes d ∧
        ∀ k i j, B k i j = if i = j then μ k else if i.val + 1 = j.val then 1 else 0
    := ‹IsJordanBasis v T›.2
  Choose d ∈ Fin m → ℕ such that ∃ μ : Fin m → F,
      ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → F,
        ℳ(T, v) has diagonal blocks B of sizes d ∧
        ∀ k i j, B k i j = if i = j then μ k else if i.val + 1 = j.val then 1 else 0
    := this
  Choose μ ∈ Fin m → F such that ∃ B : (k : Fin m) → Fin (d k) → Fin (d k) → F,
      ℳ(T, v) has diagonal blocks B of sizes d ∧
      ∀ k i j, B k i j = if i = j then μ k else if i.val + 1 = j.val then 1 else 0
    := this
  Choose B : (k : Fin m) → Fin (d k) → Fin (d k) → F such that
      ℳ(T, v) has diagonal blocks B of sizes d ∧
      (∀ k i j, B k i j = if i = j then μ k else if i.val + 1 = j.val then 1 else 0),
      and call this blocks
    := this
  By blocks, n = ∑ k, d k
    := blocks.1.1
  Choose e ∈ Fin (∑ k, d k) ≃ Fin n such that ∀ i, (e i).val = i.val
    := ⟨finCongr this.symm, fun _ ↦ rfl⟩
  Define b = fun k : Fin m ↦ fun j : Fin (d k) ↦ v (e (finSigmaFinEquiv ⟨k, j⟩))
  We claim that ∀ i, concat b i = v (e i)
    Let i ∈ Fin (∑ k, d k)
    By Arta.Almanac.FiniteSets.apply_inverse, concat b i = v (e i)
      := by simp only [concat, b]; rw [Arta.Almanac.FiniteSets.apply_inverse]
  We have concat b = fun i ↦ v (e i)
    := funext this
  By jordan_basis_reindex, (concat b) is a basis of V
    := by rw [this]; exact jordan_basis_reindex e ‹IsBasis v Set.univ›
  We claim that ∀ i : Fin (∑ k, d k), ∀ k : Fin m, ∀ r : Fin (d k),
      (e i).val = blockOffset d k + r.val ↔ i = finSigmaFinEquiv ⟨k, r⟩, and call this positions
    Let i ∈ Fin (∑ k, d k)
    Let k ∈ Fin m
    Let r ∈ Fin (d k)
    By block_index_value, (finSigmaFinEquiv ⟨k, r⟩).val = blockOffset d k + r.val
      := block_index_value r
    Then (e i).val = blockOffset d k + r.val ↔ i = finSigmaFinEquiv ⟨k, r⟩
      := by rw [‹∀ i, (e i).val = i.val› i, ← this]; exact Fin.ext_iff.symm
  We claim that ∀ i j, ℳ(T, v) (e i) (e j) = ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
      if i = finSigmaFinEquiv ⟨k, r⟩ ∧ j = finSigmaFinEquiv ⟨k, s⟩ then B k r s else 0, and call this reindexed_matrix
    Let i, j ∈ Fin (∑ k, d k)
    Define f = fun k : Fin m ↦ fun r s : Fin (d k) ↦
      if (e i).val = blockOffset d k + r.val ∧ (e j).val = blockOffset d k + s.val then B k r s else 0
    Define g = fun k : Fin m ↦ fun r s : Fin (d k) ↦
      if i = finSigmaFinEquiv ⟨k, r⟩ ∧ j = finSigmaFinEquiv ⟨k, s⟩ then B k r s else 0
    We claim that ∀ k r s, f k r s = g k r s
      Let k ∈ Fin m
      Let r, s ∈ Fin (d k)
      By positions, f k r s = g k r s
        := by simp only [f, g, positions]
    By sum_triple_equal, (∑ k, ∑ r, ∑ s, f k r s) = ∑ k, ∑ r, ∑ s, g k r s
      := sum_triple_equal this
    By blocks, ℳ(T, v) (e i) (e j) = ∑ k, ∑ r : Fin (d k), ∑ s : Fin (d k),
        if i = finSigmaFinEquiv ⟨k, r⟩ ∧ j = finSigmaFinEquiv ⟨k, s⟩ then B k r s else 0
      := by rw [blocks.1.2.2 (e i) (e j)]; exact this
  We claim that ∀ k s, T (b k s) = ∑ r, B k r s • b k r, and call this block_action
    Let k ∈ Fin m
    Let s ∈ Fin (d k)
    Define column = fun i : Fin (∑ k, d k) ↦ ∑ r : Fin (d k), if i = finSigmaFinEquiv ⟨k, r⟩ then B k r s else 0
    We claim that ∀ i, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) = column i
      Let i ∈ Fin (∑ k, d k)
      By reindexed_matrix and block_column, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) = column i
        := by rw [reindexed_matrix i (finSigmaFinEquiv ⟨k, s⟩)]; exact
          block_column (B := B) (s := s) i
    By matrixOf_equation, T (b k s) = ∑ i, ℳ(T, v) i (e (finSigmaFinEquiv ⟨k, s⟩)) • v i
      := matrixOf_equation T ‹IsBasis v Set.univ› ‹IsBasis v Set.univ› _
    By sum_reindex, T (b k s) = ∑ i, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) • v (e i)
      := by rw [this]; exact (sum_reindex e _).symm
    We claim that ∀ i, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) • v (e i) = column i • v (e i)
      Let i ∈ Fin (∑ k, d k)
      Then ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) • v (e i) = column i • v (e i)
        := by rw [‹∀ i, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) = column i› i]
    By sum_equal, T (b k s) = ∑ i, column i • v (e i)
      := by rw [‹T (b k s) = ∑ i, ℳ(T, v) (e i) (e (finSigmaFinEquiv ⟨k, s⟩)) • v (e i)›]; exact
        sum_equal (fun i _ ↦ this i)
    Define embedding = fun r : Fin (d k) ↦ finSigmaFinEquiv ⟨k, r⟩
    Define coefficients = fun r : Fin (d k) ↦ B k r s
    Define action = fun i : Fin (∑ k, d k) ↦ fun a : F ↦ a • v (e i)
    We claim that ∀ i, action i 0 = 0
      Let i ∈ Fin (∑ k, d k)
      Then action i 0 = 0
        := zero_smul _
    We claim that ∀ i a c, action i (a + c) = action i a + action i c
      Let i ∈ Fin (∑ k, d k)
      Let a, c ∈ F
      Then action i (a + c) = action i a + action i c
        := VectorSpace.distributivity_over_scalars a c (v (e i))
    By sum_inserted_terms, T (b k s) = ∑ r, B k r s • b k r
      := by
        rw [‹T (b k s) = ∑ i, column i • v (e i)›]
        exact sum_inserted_terms (e := embedding) (b := coefficients) (h := action)
          ‹∀ i, action i 0 = 0› this
  We claim that ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    Let k ∈ Fin m
    Let j ∈ Fin (d k)
    We claim that ∀ i, B k i j • b k i = (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
      Let i ∈ Fin (d k)
      By blocks, B k i j • b k i = (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
        := by rw [blocks.2 k i j]
    By block_action and sum_equal, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
      := by rw [block_action k j]; exact sum_equal (fun i _ ↦ this i)
  By blocks, T has Jordan chains
    := ⟨m, d, μ, b, blocks.1.2.1, ‹IsBasis (concat b) Set.univ›, this⟩

Theorem jordan_chains_direct_sum
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and U : Fin m → Set V.
  Suppose ∀ k, (U k) is a subspace of V.
  Suppose sum_space U = Set.univ.
  Suppose U is a direct sum.
  Let T be a linear map from V to V.
  Let S : (k : Fin m) → LinearMap (U k) (U k).
  Suppose ∀ k x, S k x = T x.
  Suppose ∀ k, (S k) has Jordan chains.
  Then T has Jordan chains.
Proof
  Because ∀ k, (S k) has Jordan chains, choose p ∈ Fin m → ℕ such that ∀ k,
      ∃ d : Fin (p k) → ℕ, ∃ μ : Fin (p k) → F,
        ∃ c : (j : Fin (p k)) → Fin (d j) → U k,
          (∀ j, 0 < d j) ∧ (concat c) is a basis of (U k) ∧
          ∀ j s, S k (c j s) = ∑ r, (if r = s then μ j else if r.val + 1 = s.val then 1 else 0) • c j r
    := Classical.axiomOfChoice ‹∀ k, JordanChains (S k)›
  Choose d : (k : Fin m) → Fin (p k) → ℕ such that ∀ k,
      ∃ μ : Fin (p k) → F,
        ∃ c : (j : Fin (p k)) → Fin (d k j) → U k,
          (∀ j, 0 < d k j) ∧ (concat c) is a basis of (U k) ∧
          ∀ j s, S k (c j s) = ∑ r, (if r = s then μ j else if r.val + 1 = s.val then 1 else 0) • c j r
    := Classical.axiomOfChoice this
  Choose μ : (k : Fin m) → Fin (p k) → F such that ∀ k,
      ∃ c : (j : Fin (p k)) → Fin (d k j) → U k,
        (∀ j, 0 < d k j) ∧ (concat c) is a basis of (U k) ∧
        ∀ j s, S k (c j s) = ∑ r, (if r = s then μ k j else if r.val + 1 = s.val then 1 else 0) • c j r
    := Classical.axiomOfChoice this
  Choose c : (k : Fin m) → (j : Fin (p k)) → Fin (d k j) → U k such that ∀ k,
      (∀ j, 0 < d k j) ∧ (concat (c k)) is a basis of (U k) ∧
      (∀ j s, S k (c k j s) = ∑ r, (if r = s then μ k j else if r.val + 1 = s.val then 1 else 0) • c k j r),
      and call this local_chains
    := Classical.axiomOfChoice this
  Define b = fun k : Fin m ↦ fun j : Fin (p k) ↦ fun r : Fin (d k j) ↦ (c k j r : V)
  Define n = fun k : Fin m ↦ ∑ j, d k j
  Define v = fun k : Fin m ↦ concat (b k)
  We claim that ∀ k, (v k) is a basis of (U k)
    Let k ∈ Fin m
    By local_chains, (concat (c k)) is a basis of (U k)
      := (local_chains k).2.1
    By subspace_carrier_basis_out, (v k) is a basis of (U k)
      := subspace_carrier_basis_out (U := U k) _ this
  We claim that ∀ k, dim (U k) = n k
    Let k ∈ Fin m
    We have (v k) is a basis of (U k)
      := ‹∀ k, IsBasis (v k) (U k)› k
    By dim_eq_length, dim (U k) = n k
      := dim_eq_length this
  By sum_equal, (∑ k, dim (U k)) = ∑ k, n k
    := sum_equal (fun k _ ↦ this k)
  By 3.94, dim (sum_space U) = ∑ k, dim (U k)
    := (direct_sum_iff_dim ‹IsFiniteDimensional V› ‹∀ k, Subspace (U k)›).mp ‹direct_sum U›
  Then dim V = ∑ k, n k
    := by rw [← ‹sum_space U = Set.univ›]; exact this.trans ‹(∑ k, dim (U k)) = ∑ k, n k›
  By jordan_direct_sum_basis, (concat v) is a basis of V
    := jordan_direct_sum_basis ‹IsFiniteDimensional V› ‹∀ k, Subspace (U k)›
      ‹∀ k, IsBasis (v k) (U k)› ‹direct_sum U› this
  Define D = concat d
  Define w = flatten_blocks b
  By concat_flatten_reindex, choose e ∈ Fin (∑ h, D h) ≃ Fin (∑ k, n k)
      such that ∀ i, concat w i = concat v (e i)
    := concat_flatten_reindex b
  We have concat w = fun i ↦ concat v (e i)
    := funext this
  By jordan_basis_reindex, (concat w) is a basis of V
    := by rw [this]; exact jordan_basis_reindex e ‹IsBasis (concat v) Set.univ›
  We claim that ∀ k j s, T (b k j s) = ∑ r,
      (if r = s then μ k j else if r.val + 1 = s.val then 1 else 0) • b k j r, and call this local_action
    Let k ∈ Fin m
    Let j ∈ Fin (p k)
    Let s ∈ Fin (d k j)
    Define a = fun r : Fin (d k j) ↦ if r = s then μ k j else if r.val + 1 = s.val then 1 else 0
    Because ∀ ℓ x, S ℓ x = T x, T (b k j s) = S k (c k j s)
      := (‹∀ k x, S k x = T x› k (c k j s)).symm
    By local_chains, S k (c k j s) = ∑ r, a r • c k j r
      := (local_chains k).2.2 j s
    Then S k (c k j s) = (∑ r, a r • c k j r).val
      := congrArg Subtype.val this
    By subspace_carrier_combination, (∑ r, a r • c k j r).val = ∑ r, a r • b k j r
      := subspace_carrier_combination (U := U k) _ (c k j) a
    Then T (b k j s) = ∑ r, (if r = s then μ k j else if r.val + 1 = s.val then 1 else 0) • b k j r
      := by rw [‹T (b k j s) = S k (c k j s)›,
        ‹(S k (c k j s) : V) = (∑ r, a r • c k j r).val›]; exact this
  We claim that ∀ h, 0 < D h
    Let h ∈ Fin (∑ k, p k)
    By local_chains, 0 < D h
      := (local_chains (finSigmaFinEquiv.symm h).1).1 (finSigmaFinEquiv.symm h).2
  We claim that ∀ h s, T (w h s) = ∑ r,
      (if r = s then concat μ h else if r.val + 1 = s.val then 1 else 0) • w h r
    Let h ∈ Fin (∑ k, p k)
    Let s ∈ Fin (D h)
    By local_action, T (w h s) = ∑ r,
        (if r = s then concat μ h else if r.val + 1 = s.val then 1 else 0) • w h r, as desired
      := local_action (finSigmaFinEquiv.symm h).1 (finSigmaFinEquiv.symm h).2 s
  Take ∑ k, p k
  Take D
  Take concat μ
  Take w
  Then (∀ h, 0 < D h) ∧ (concat w) is a basis of V ∧
      ∀ h s, T (w h s) = ∑ r, (if r = s then concat μ h else if r.val + 1 = s.val then 1 else 0) • w h r, as desired
    := ⟨‹∀ h, 0 < D h›, ‹IsBasis (concat w) Set.univ›, this⟩

Theorem jordan_chains_shift
  Let T be a linear map from V to V.
  Let a ∈ F.
  Suppose T has Jordan chains.
  Then (T + a • I (V := V)) has Jordan chains.
Proof
  Choose m ∈ ℕ such that ∃ d : Fin m → ℕ, ∃ μ : Fin m → F,
      ∃ b : (k : Fin m) → Fin (d k) → V,
        (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
        ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := ‹JordanChains T›
  Choose d ∈ Fin m → ℕ such that ∃ μ : Fin m → F,
      ∃ b : (k : Fin m) → Fin (d k) → V,
        (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
        ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := this
  Choose μ ∈ Fin m → F such that ∃ b : (k : Fin m) → Fin (d k) → V,
      (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
      ∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i
    := this
  Choose b : (k : Fin m) → Fin (d k) → V such that
      (∀ k, 0 < d k) ∧ (concat b) is a basis of V ∧
      (∀ k j, T (b k j) = ∑ i, (if i = j then μ k else if i.val + 1 = j.val then 1 else 0) • b k i),
      and call this chains
    := this
  Define ν = fun k : Fin m ↦ μ k + a
  We claim that (∀ k j, (T + a • I (V := V)) (b k j) = ∑ i,
      (if i = j then ν k else if i.val + 1 = j.val then 1 else 0) • b k i)
    Let k ∈ Fin m
    Let j ∈ Fin (d k)
    Define old = fun i : Fin (d k) ↦ if i = j then μ k else if i.val + 1 = j.val then 1 else 0
    Define shifted = fun i : Fin (d k) ↦ if i = j then ν k else if i.val + 1 = j.val then 1 else 0
    We claim that ∀ i, shifted i • b k i = old i • b k i + (if i = j then a • b k j else 0), and call this terms
      Let i ∈ Fin (d k)
      We consider the cases of i = j
      Case i = j
        Then shifted i • b k i = old i • b k i + a • b k j
          := by simp only [shifted, old, ν, ‹i = j›, ite_true]; exact VectorSpace.distributivity_over_scalars _ _ _
      Case i ≠ j
        We have shifted i = old i
          := by simp only [shifted, old, ‹¬ i = j›, ite_false]
        Then shifted i • b k i = old i • b k i + 0
          := by rw [this, VectorSpace.additive_identity]
    By terms, sum_equal and sum_add_distrib, (∑ i, shifted i • b k i) =
        (∑ i, old i • b k i) + ∑ i, (if i = j then a • b k j else 0)
      := by rw [← sum_add_distrib]; exact sum_equal (fun i _ ↦ terms i)
    By sum_single and chains, (∑ i, shifted i • b k i) = T (b k j) + a • b k j
      := by rw [this, sum_single, ← chains.2.2 k j]
    Then (T + a • I (V := V)) (b k j) = ∑ i,
        (if i = j then ν k else if i.val + 1 = j.val then 1 else 0) • b k i
      := by rw [map_add_apply, map_smul_apply, map_id_spec]; exact this.symm
  By chains, (T + a • I (V := V)) has Jordan chains
    := ⟨m, d, ν, b, chains.1, chains.2.1, this⟩

Theorem single_jordan_block
  Let T be a linear map from V to V.
  Let n ∈ ℕ and v : Fin n → V and a ∈ F.
  Suppose 0 < n.
  Suppose v is a basis of V.
  Suppose ∀ j, T (v j) = ∑ i, (if i = j then a else if i.val + 1 = j.val then 1 else 0) • v i.
  Then ∃ r : ℕ, ∃ w : Fin r → V, w is a Jordan basis for T.
Proof
  Define d = fun _k : Fin 1 ↦ n
  Define b = fun _k : Fin 1 ↦ v
  Define B = fun _k : Fin 1 ↦ fun i j : Fin n ↦ if i = j then a else if i.val + 1 = j.val then 1 else 0
  Define e = (finSigmaFinEquiv.symm.trans (Equiv.sigmaEquivProd (Fin 1) (Fin n))).trans
    (Equiv.uniqueProd (Fin n) (Fin 1))
  We claim that ∀ i : Fin (∑ k, d k), concat b i = v (e i)
    Let i ∈ Fin (∑ k, d k)
    Then concat b i = v (e i)
      := rfl
  We claim that (fun i ↦ v (e i)) is a basis of V, and call this transported_basis
    By jordan_basis_reindex, (fun i ↦ v (e i)) is a basis of V
      := jordan_basis_reindex e ‹IsBasis v Set.univ›
  We have concat b = fun i ↦ v (e i)
    := funext ‹∀ i, concat b i = v (e i)›
  By transported_basis, (concat b) is a basis of V
    := by rw [this]; exact transported_basis
  We claim that ∀ k, 0 < d k
    Let k ∈ Fin 1
    Then 0 < d k
      := ‹0 < n›
  We claim that ∀ k j, T (b k j) = ∑ i, B k i j • b k i
    Let k ∈ Fin 1
    Let j ∈ Fin n
    Because ∀ l, T (v l) = ∑ i, (if i = l then a else if i.val + 1 = l.val then 1 else 0) • v i,
        T (b k j) = ∑ i, B k i j • b k i
      := ‹∀ j, T (v j) = ∑ i, (if i = j then a else if i.val + 1 = j.val then 1 else 0) • v i› j
  By jordan_matrix_of_blocks, ℳ(T, concat b) has diagonal blocks B of sizes d
    := jordan_matrix_of_blocks ‹IsBasis (concat b) Set.univ› ‹∀ k, 0 < d k› this
  Take ∑ k, d k
  Take concat b
  Then (concat b) is a Jordan basis for T
    := ⟨‹IsBasis (concat b) Set.univ›, 1, d, (fun _ ↦ a), B, this, fun _ _ _ ↦ rfl⟩

Theorem reversed_chain_jordan_basis
  Let T be a linear map from V to V.
  Let m ∈ ℕ and u ∈ V.
  Suppose 0 < m.
  Suppose T ^ m = 0.
  Suppose (the list u, T u, …, (T ^ (m - 1)) u) is a basis of V.
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a Jordan basis for T.
Proof
  Define v = the list u, T u, …, (T ^ (m - 1)) u
  Define w = fun i : Fin m ↦ (T ^ (m - 1 - i.val)) u
  We claim that ∀ i, w i = v (Fin.revPerm i)
    Let i ∈ Fin m
    By reverse_fin_value, w i = v (Fin.revPerm i)
      := by simp only [w, v]; rw [reverse_fin_value]
  We have w = fun i ↦ v (Fin.revPerm i)
    := funext this
  By jordan_basis_reindex, w is a basis of V
    := by rw [this]; exact jordan_basis_reindex Fin.revPerm ‹IsBasis v Set.univ›
  We claim that ∀ j, T (w j) = ∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i, and call this columns
    Let j ∈ Fin m
    We have j.val < m
      := j.isLt
    We consider the cases of j.val = 0
    Case j.val = 0
      We have (m - 1 - j.val) + 1 = m
        := by omega
      By operator_power_successor, T (w j) = 0
        := by simp only [w]; rw [← operator_composition_apply, ← operator_power_successor,
          this, ‹T ^ m = 0›, map_zero_apply]
      We claim that ∀ i : Fin m, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i = 0, and call this zero_column
        Let i ∈ Fin m
        We have i.val + 1 ≠ j.val
          := by omega
        Then (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i = 0
          := by simp only [this, ite_false, ite_self]; exact zero_smul _
      By zero_column and sum_equal,
          (∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i) = ∑ _i : Fin m, 0
        := sum_equal (fun i _ ↦ zero_column i)
      By sum_zero, (∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i) = 0
        := by rw [this]; exact sum_zero Finset.univ
      Then T (w j) = ∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i
        := ‹T (w j) = 0›.trans this.symm
    Case j.val ≠ 0
      Choose p ∈ Fin m such that p.val = j.val - 1
        := ⟨⟨j.val - 1, by omega⟩, rfl⟩
      We have (m - 1 - j.val) + 1 = m - 1 - p.val
        := by omega
      By operator_power_successor, T (w j) = w p
        := by simp only [w]; rw [← operator_composition_apply, ← operator_power_successor, this]
      We claim that ∀ i : Fin m, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i =
          if i = p then w p else 0, and call this selected_column
        Let i ∈ Fin m
        We consider the cases of i = p
        Case i = p
          We have i ≠ j
            := by omega
          We have i.val + 1 = j.val
            := by omega
          Then (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i = w p
            := by rw [ite_eq_right ‹i ≠ j›, ite_eq_left this, ‹i = p›, VectorSpace.multiplicative_identity]
        Case i ≠ p
          We have i.val + 1 ≠ j.val
            := by omega
          Then (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i = 0
            := by simp only [this, ite_false, ite_self]; exact zero_smul _
      By selected_column, sum_equal and sum_single,
          (∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i) = w p
        := by rw [← sum_single p (w p)]; exact sum_equal (fun i _ ↦ selected_column i)
      Then T (w j) = ∑ i, (if i = j then 0 else if i.val + 1 = j.val then 1 else 0) • w i
        := ‹T (w j) = w p›.trans this.symm
  By single_jordan_block and columns, ∃ n : ℕ, ∃ v : Fin n → V, v is a Jordan basis for T
    := single_jordan_block ‹0 < m› ‹IsBasis w Set.univ› columns

Theorem chain_lowest_coefficient
  Let T be a linear map from V to V.
  Let m ∈ ℕ and u ∈ V and a : Fin m → F and j ∈ Fin m.
  Suppose T ^ m = 0.
  Suppose ∀ i : Fin m, i < j → a i = 0.
  Then (T ^ (m - j.val - 1)) (∑ i, a i • (T ^ i.val) u) = a j • (T ^ (m - 1)) u.
Proof
  We claim that ∀ i : Fin m, a i • (T ^ (m - j.val - 1)) ((T ^ i.val) u) =
      if i = j then a j • (T ^ (m - 1)) u else 0, and call this terms
    Let i ∈ Fin m
    We consider the cases of i = j
    Case i = j
      We have (m - j.val - 1) + j.val = m - 1
        := by omega
      By operator_power_add, a i • (T ^ (m - j.val - 1)) ((T ^ i.val) u) = a j • (T ^ (m - 1)) u
        := by rw [‹i = j›, ← operator_composition_apply, ← operator_power_add, this]
    Case i ≠ j
      We consider the cases of i < j
      Case i < j
        Because i < j, a i = 0
          := ‹∀ i : Fin m, i < j → a i = 0› i this
        Then a i • (T ^ (m - j.val - 1)) ((T ^ i.val) u) = 0
          := by rw [this, zero_smul]
      Case ¬ i < j
        We have m ≤ (m - j.val - 1) + i.val
          := by omega
        By operator_power_vanishes, T ^ ((m - j.val - 1) + i.val) = 0
          := operator_power_vanishes ‹T ^ m = 0› _ this
        By operator_power_add, a i • (T ^ (m - j.val - 1)) ((T ^ i.val) u) = 0
          := by rw [← operator_composition_apply, ← operator_power_add, this, map_zero_apply, smul_zero]
  By linear_map_combination, (T ^ (m - j.val - 1)) (∑ i, a i • (T ^ i.val) u) =
      ∑ i, a i • (T ^ (m - j.val - 1)) ((T ^ i.val) u)
    := linear_map_combination _ _ _
  By terms, sum_equal and sum_single,
      (T ^ (m - j.val - 1)) (∑ i, a i • (T ^ i.val) u) = a j • (T ^ (m - 1)) u
    := by rw [this, ← sum_single j (a j • (T ^ (m - 1)) u)]; exact
      sum_equal (fun i _ ↦ terms i)

Theorem nilpotent_chain_independent
  Let T be a linear map from V to V.
  Let m ∈ ℕ and u ∈ V.
  Suppose 0 < m.
  Suppose T ^ m = 0.
  Suppose (T ^ (m - 1)) u ≠ 0.
  Then (the list u, T u, …, (T ^ (m - 1)) u) is linearly independent.
Proof
  Let a ∈ Fin m → F
  Suppose (∑ i, a i • (T ^ i.val) u) = 0
  We claim that ∀ t : ℕ, ∀ j : Fin m, j.val = t → a j = 0
    Let t ∈ ℕ
    We use strong induction on t
    Let j ∈ Fin m
    Suppose j.val = t
    We claim that ∀ i : Fin m, i < j → a i = 0
      Let i ∈ Fin m
      Suppose i < j
      By the induction hypothesis, a i = 0
        := ih i.val (by omega) i rfl
    By chain_lowest_coefficient, (T ^ (m - j.val - 1)) (∑ i, a i • (T ^ i.val) u) =
        a j • (T ^ (m - 1)) u
      := chain_lowest_coefficient u ‹T ^ m = 0› this
    By 3.10, a j • (T ^ (m - 1)) u = 0
      := by rw [← this, ‹(∑ i, a i • (T ^ i.val) u) = 0›]; exact linear_map_zero _
    We claim that ¬ a j ≠ 0
      Suppose a j ≠ 0
      We have (a j)⁻¹ ⋅ a j = 1
        := by rw [ScalarField.multiplicative_commutativity (a j)⁻¹ (a j)]; exact
          ScalarField.multiplicative_inverse (a j) this
      We have (a j)⁻¹ • (a j • (T ^ (m - 1)) u) = (T ^ (m - 1)) u
        := by rw [← VectorSpace.scalar_associativity, this, VectorSpace.multiplicative_identity]
      Then (T ^ (m - 1)) u = 0
        := by rw [← this, ‹a j • (T ^ (m - 1)) u = 0›, smul_zero]
      This is a contradiction
    Then a j = 0
      := Classical.not_not.mp this
  Let j ∈ Fin m
  Then a j = 0
    := ‹∀ t : ℕ, ∀ j : Fin m, j.val = t → a j = 0› j.val j rfl

Theorem cyclic_span_invariant
  Let T be a linear map from V to V.
  Let m ∈ ℕ and u ∈ V.
  Suppose T ^ m = 0.
  Then (span (the list u, T u, …, (T ^ (m - 1)) u)) is invariant under T.
Proof
  Define v = the list u, T u, …, (T ^ (m - 1)) u
  By 2.6, (span v) is a subspace of V
    := (span_smallest v).1
  We claim that ∀ j, T (v j) ∈ span v
    Let j ∈ Fin m
    We have j.val < m
      := j.isLt
    By operator_power_successor, T (v j) = (T ^ (j.val + 1)) u
      := by rw [operator_power_successor, operator_composition_apply]
    We consider the cases of j.val + 1 < m
    Case j.val + 1 < m
      Choose i ∈ Fin m such that i.val = j.val + 1
        := ⟨⟨j.val + 1, this⟩, rfl⟩
      We have T (v j) = v i
        := by simp only [v]; rw [← operator_composition_apply, ← operator_power_successor, this]
      By 2.6, T (v j) ∈ span v
        := by rw [this]; exact (span_smallest v).2.1 i
    Case ¬ j.val + 1 < m
      We have j.val + 1 = m
        := by omega
      Then T (v j) = 0
        := by rw [‹T (v j) = (T ^ (j.val + 1)) u›, this, ‹T ^ m = 0›, map_zero_apply]
      Then T (v j) ∈ span v
        := by rw [this]; exact ‹Subspace (span v)›.2.2.1
  We claim that ∀ x ∈ span v, T x ∈ span v
    Let x ∈ span v
    Choose a ∈ Fin m → F such that x = ∑ i, a i • v i
      := ‹x ∈ span v›
    By linear_map_combination, T x = ∑ i, a i • T (v i)
      := by rw [this]; exact linear_map_combination T v a
    We claim that ∀ i, a i • T (v i) ∈ span v
      Let i ∈ Fin m
      We have T (v i) ∈ span v
        := ‹∀ j, T (v j) ∈ span v› i
      Then a i • T (v i) ∈ span v
        := ‹Subspace (span v)›.2.1 (a i) (T (v i)) this
    By subspace_sum, (∑ i, a i • T (v i)) ∈ span v
      := subspace_sum ‹Subspace (span v)› this
    Then T x ∈ span v
      := by rw [‹T x = ∑ i, a i • T (v i)›]; exact this
  Then (span v) is invariant under T
    := ⟨‹Subspace (span v)›, this⟩

Theorem functional_nonzero_at_vector
  Suppose V is finite-dimensional.
  Let u ∈ V.
  Suppose u ≠ 0.
  Then ∃ φ : Dual, φ u ≠ 0.
Proof
  By 2.31, choose n ∈ ℕ such that ∃ v : Fin n → V, v is a basis of V
    := exists_basis ‹IsFiniteDimensional V›
  Choose v ∈ Fin n → V such that v is a basis of V
    := ‹∃ v : Fin n → V, IsBasis v Set.univ›
  Define φ = dualBasis v
  We claim that ¬ (∀ j, φ j u = 0)
    Suppose ∀ j, φ j u = 0
    By 3.114, u = ∑ j, φ j u • v j
      := dualBasis_coefficients ‹IsBasis v Set.univ› u
    We claim that ∀ j, φ j u • v j = 0
      Let j ∈ Fin n
      By 1.30, φ j u • v j = 0
        := by rw [‹∀ j, φ j u = 0› j, zero_smul]
    By sum_equal, (∑ j, φ j u • v j) = ∑ _j : Fin n, 0
      := sum_equal (fun j _ ↦ this j)
    By sum_zero, (∑ j, φ j u • v j) = 0
      := by rw [this]; exact sum_zero Finset.univ
    Then u = 0
      := ‹u = ∑ j, φ j u • v j›.trans this
    This is a contradiction
  Choose j ∈ Fin n such that φ j u ≠ 0
    := Classical.not_forall.mp ‹¬ (∀ j, φ j u = 0)›
  Take φ j
  Then φ j u ≠ 0
    := this

Theorem cyclic_invariant_complement
  Suppose V is finite-dimensional.
  Let T be a linear map from V to V.
  Let m ∈ ℕ and u ∈ V.
  Suppose 0 < m.
  Suppose T ^ m = 0.
  Suppose (T ^ (m - 1)) u ≠ 0.
  Then ∃ W : Set V, W is invariant under T ∧
    sum_space ![span (the list u, T u, …, (T ^ (m - 1)) u), W] = Set.univ ∧
    ![span (the list u, T u, …, (T ^ (m - 1)) u), W] is a direct sum.
Proof
  Define v = the list u, T u, …, (T ^ (m - 1)) u
  Define U = span v
  By 2.6, U is a subspace of V
    := (span_smallest v).1
  By nilpotent_chain_independent, v is linearly independent
    := nilpotent_chain_independent ‹0 < m› ‹T ^ m = 0› ‹(T ^ (m - 1)) u ≠ 0›
  We have v is a basis of U
    := ⟨this, rfl⟩
  By dim_eq_length, dim U = m
    := dim_eq_length this
  By functional_nonzero_at_vector, choose φ ∈ Dual (V := V) such that φ ((T ^ (m - 1)) u) ≠ 0
    := functional_nonzero_at_vector ‹IsFiniteDimensional V› ‹(T ^ (m - 1)) u ≠ 0›
  Define f = fun x : V ↦ the list φ x, φ (T x), …, φ ((T ^ (m - 1)) x)
  We claim that ∀ x y : V, f (x + y) = f x + f y
    Let x, y ∈ V
    We claim that ∀ k : Fin m, f (x + y) k = (f x + f y) k
      Let k ∈ Fin m
      Then f (x + y) k = (f x + f y) k
        := by simp only [f]; rw [LinearMap.additivity, LinearMap.additivity]; exact rfl
    Then f (x + y) = f x + f y
      := funext this
  We claim that ∀ a : F, ∀ x : V, f (a • x) = a • f x
    Let a ∈ F
    Let x ∈ V
    We claim that ∀ k : Fin m, f (a • x) k = (a • f x) k
      Let k ∈ Fin m
      Then f (a • x) k = (a • f x) k
        := by simp only [f]; rw [LinearMap.homogeneity, LinearMap.homogeneity]; exact rfl
    Then f (a • x) = a • f x
      := funext this
  Choose S ∈ LinearMap V (Fin m → F) such that ∀ x, S x = f x
    := ⟨⟨f, ‹∀ x y : V, f (x + y) = f x + f y›, this⟩, fun _ ↦ rfl⟩
  Define W = null S
  By 3.13, W is a subspace of V
    := null_subspace S
  We claim that ∀ x, x ∈ W ↔ ∀ k : Fin m, φ ((T ^ k.val) x) = 0, and call this membership
    Let x ∈ V
    First suppose x ∈ W
      We have f x = 0
        := by rw [← ‹∀ x, S x = f x› x]; exact this
      Let k ∈ Fin m
      Then φ ((T ^ k.val) x) = 0
        := congrFun ‹f x = 0› k
    Conversely, suppose ∀ k : Fin m, φ ((T ^ k.val) x) = 0
      We have f x = 0
        := funext this
      Then S x = 0
        := by rw [‹∀ x, S x = f x› x]; exact this
      Then x ∈ W
        := this
  We claim that ∀ x ∈ W, T x ∈ W
    Let x ∈ W
    By membership, ∀ k : Fin m, φ ((T ^ k.val) x) = 0
      := (membership x).mp ‹x ∈ W›
    We claim that ∀ k : Fin m, φ ((T ^ k.val) (T x)) = 0
      Let k ∈ Fin m
      We have k.val < m
        := k.isLt
      By operator_power_add and operator_power_one, (T ^ k.val) (T x) = (T ^ (k.val + 1)) x
        := by rw [operator_power_add, operator_composition_apply, operator_power_one]
      We consider the cases of k.val + 1 < m
      Case k.val + 1 < m
        Choose j ∈ Fin m such that j.val = k.val + 1
          := ⟨⟨k.val + 1, this⟩, rfl⟩
        Then φ ((T ^ k.val) (T x)) = 0
          := by rw [‹(T ^ k.val) (T x) = (T ^ (k.val + 1)) x›, ← this]; exact
            ‹∀ k : Fin m, φ ((T ^ k.val) x) = 0› j
      Case ¬ k.val + 1 < m
        We have k.val + 1 = m
          := by omega
        By 3.10, φ ((T ^ k.val) (T x)) = 0
          := by rw [‹(T ^ k.val) (T x) = (T ^ (k.val + 1)) x›,
            this, ‹T ^ m = 0›, map_zero_apply]; exact linear_map_zero φ
    By membership, T x ∈ W
      := (membership (T x)).mpr this
  Then W is invariant under T
    := ⟨‹Subspace W›, this⟩
  We claim that ∀ x ∈ U ∩ W, x = 0
    Let x ∈ U ∩ W
    We claim that ¬ x ≠ 0
      Suppose x ≠ 0
      Choose a ∈ Fin m → F such that x = ∑ i, a i • v i
        := ‹x ∈ U ∩ W›.1
      We claim that ¬ (∀ i, a i = 0)
        Suppose ∀ i, a i = 0
        We claim that ∀ i, a i • v i = 0
          Let i ∈ Fin m
          Then a i • v i = 0
            := by rw [‹∀ i, a i = 0› i, zero_smul]
        By sum_equal, (∑ i, a i • v i) = ∑ _i : Fin m, 0
          := sum_equal (fun i _ ↦ this i)
        By sum_zero, (∑ i, a i • v i) = 0
          := by rw [this]; exact sum_zero Finset.univ
        Then x = 0
          := ‹x = ∑ i, a i • v i›.trans this
        This is a contradiction
      Choose i ∈ Fin m such that a i ≠ 0
        := Classical.not_forall.mp ‹¬ (∀ i, a i = 0)›
      Define P = fun t : ℕ ↦ ∃ j : Fin m, j.val = t ∧ a j ≠ 0
      We have ∃ t, P t
        := ⟨i.val, i, rfl, ‹a i ≠ 0›⟩
      By Arta.Almanac.Naturals.least_witness, choose t ∈ ℕ such that P t ∧ ∀ s, s < t → ¬ P s
        := Arta.Almanac.Naturals.least_witness this
      Choose j ∈ Fin m such that j.val = t ∧ a j ≠ 0
        := ‹P t ∧ ∀ s, s < t → ¬ P s›.1
      We claim that ∀ i : Fin m, i < j → a i = 0
        Let i ∈ Fin m
        Suppose i < j
        We have i.val < t
          := by omega
        We claim that ¬ a i ≠ 0
          Suppose a i ≠ 0
          We have P i.val
            := ⟨i, rfl, this⟩
          Because i.val < t, ¬ P i.val, a contradiction
            := ‹P t ∧ ∀ s, s < t → ¬ P s›.2 i.val ‹i.val < t›
        Then a i = 0
          := Classical.not_not.mp this
      By chain_lowest_coefficient, (T ^ (m - j.val - 1)) x = a j • (T ^ (m - 1)) u
        := by rw [‹x = ∑ i, a i • v i›]; exact
          chain_lowest_coefficient u ‹T ^ m = 0› this
      We have φ ((T ^ (m - j.val - 1)) x) = a j • φ ((T ^ (m - 1)) u)
        := by rw [this]; exact φ.homogeneity (a j) ((T ^ (m - 1)) u)
      Choose k ∈ Fin m such that k.val = m - j.val - 1
        := ⟨⟨m - j.val - 1, by omega⟩, rfl⟩
      By membership, φ ((T ^ (m - j.val - 1)) x) = 0
        := by rw [← this]; exact (membership x).mp ‹x ∈ U ∩ W›.2 k
      Then a j • φ ((T ^ (m - 1)) u) = 0
        := ‹φ ((T ^ (m - j.val - 1)) x) = a j • φ ((T ^ (m - 1)) u)›.symm.trans this
      We have (a j)⁻¹ ⋅ a j = 1
        := by rw [ScalarField.multiplicative_commutativity (a j)⁻¹ (a j)]; exact
          ScalarField.multiplicative_inverse (a j) ‹j.val = t ∧ a j ≠ 0›.2
      We have (a j)⁻¹ • (a j • φ ((T ^ (m - 1)) u)) = φ ((T ^ (m - 1)) u)
        := by rw [← VectorSpace.scalar_associativity, this, VectorSpace.multiplicative_identity]
      Then φ ((T ^ (m - 1)) u) = 0
        := by rw [← this, ‹a j • φ ((T ^ (m - 1)) u) = 0›, smul_zero]
      This is a contradiction
    Then x = 0
      := Classical.not_not.mp this
  We have 0 ∈ U ∩ W
    := ⟨‹Subspace U›.2.2.1, ‹Subspace W›.2.2.1⟩
  By Arta.Almanac.Sets.equal_singleton, U ∩ W = {0}
    := (Arta.Almanac.Sets.equal_singleton (U ∩ W) 0).mpr ⟨this, ‹∀ x ∈ U ∩ W, x = 0›⟩
  By 1.46, ![U, W] is a direct sum
    := (direct_sum_two_iff ‹Subspace U› ‹Subspace W›).mpr this
  We claim that ∀ k : Fin 2, (![U, W] k) is a subspace of V
    By Arta.Almanac.FiniteSets.forall_two, ∀ k : Fin 2, (![U, W] k) is a subspace of V
      := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹Subspace U›, ‹Subspace W›⟩
  By 3.94, dim (sum_space ![U, W]) = dim U + dim W
    := by rw [(direct_sum_iff_dim ‹IsFiniteDimensional V› this).mp ‹direct_sum ![U, W]›, sum_two]; exact rfl
  By 3.21, dim V = dim W + dim (range S)
    := (fundamental_theorem ‹IsFiniteDimensional V› S).2
  By coordinate_dimension, (Set.univ : Set (Fin m → F)) is finite-dimensional ∧ dim (Set.univ : Set (Fin m → F)) = m
    := coordinate_dimension m
  By 3.18, (range S) is a subspace of (Fin m → F)
    := range_subspace S
  By 2.37, dim (range S) ≤ m
    := by linarith [dim_le ‹(Set.univ : Set (Fin m → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin m → F)) = m›.1 this,
      ‹(Set.univ : Set (Fin m → F)) is finite-dimensional ∧
        dim (Set.univ : Set (Fin m → F)) = m›.2]
  By 1.40, (sum_space ![U, W]) is a subspace of V
    := (sum_smallest ‹∀ k : Fin 2, Subspace (![U, W] k)›).1
  By 2.37, dim (sum_space ![U, W]) ≤ dim V
    := dim_le ‹IsFiniteDimensional V› this
  Then dim (sum_space ![U, W]) = dim V
    := by omega
  By 2.39, sum_space ![U, W] = Set.univ
    := eq_univ_of_dim_eq ‹IsFiniteDimensional V› ‹Subspace (sum_space ![U, W])› this
  Take W
  Then W is invariant under T ∧ sum_space ![U, W] = Set.univ ∧ ![U, W] is a direct sum
    := ⟨‹invariant_subspace W T›, this, ‹direct_sum ![U, W]›⟩

Theorem nilpotent_longest_chain
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is nilpotent.
  Then ∃ m : ℕ, ∃ u : V, 0 < m ∧ T ^ m = 0 ∧ (T ^ (m - 1)) u ≠ 0.
Proof
  Define P = fun k : ℕ ↦ 0 < k ∧ T ^ k = 0
  By Arta.Almanac.Naturals.least_witness, choose m ∈ ℕ such that P m ∧ ∀ j, j < m → ¬ P j
    := Arta.Almanac.Naturals.least_witness ‹T is nilpotent›
  We have 0 < m ∧ T ^ m = 0
    := ‹P m ∧ ∀ j, j < m → ¬ P j›.1
  We claim that T ^ (m - 1) ≠ 0
    Suppose T ^ (m - 1) = 0
    We consider the cases of m = 1
    Case m = 1
      We have m - 1 = 0
        := by omega
      Then T ^ 0 = 0
        := by rw [← this]; exact ‹T ^ (m - 1) = 0›
      We claim that ∀ x : V, x = 0
        Let x ∈ V
        By operator_power_zero, x = 0
          := by rw [← map_id_spec x, ← operator_power_zero T, ‹T ^ 0 = 0›, map_zero_apply]
      By Arta.Almanac.Sets.equal_singleton, V = {0}
        := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mpr ⟨True.intro, fun x _ ↦ this x⟩
      This is a contradiction
    Case m ≠ 1
      We have 0 < m - 1
        := by omega
      We have P (m - 1)
        := ⟨this, ‹T ^ (m - 1) = 0›⟩
      We have m - 1 < m
        := by omega
      This is a contradiction
  We claim that ¬ (∀ x : V, (T ^ (m - 1)) x = 0)
    Suppose ∀ x : V, (T ^ (m - 1)) x = 0
    We claim that ∀ x : V, (T ^ (m - 1)) x = (0 : LinearMap V V) x
      Let x ∈ V
      Then (T ^ (m - 1)) x = (0 : LinearMap V V) x
        := by rw [map_zero_apply]; exact ‹∀ x : V, (T ^ (m - 1)) x = 0› x
    By linear_map_ext, T ^ (m - 1) = 0
      := linear_map_ext this
    This is a contradiction
  Choose u ∈ V such that (T ^ (m - 1)) u ≠ 0
    := Classical.not_forall.mp ‹¬ (∀ x : V, (T ^ (m - 1)) x = 0)›
  Take m
  Take u
  Then 0 < m ∧ T ^ m = 0 ∧ (T ^ (m - 1)) u ≠ 0
    := ⟨‹0 < m ∧ T ^ m = 0›.1, ‹0 < m ∧ T ^ m = 0›.2, this⟩

Theorem 8.45 nilpotent_has_jordan_basis (every nilpotent operator has a Jordan basis)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let T be a linear map from V to V.
  Suppose T is nilpotent.
  Then ∃ n : ℕ, ∃ v : Fin n → V, v is a Jordan basis for T.
Proof
  We use strong induction on dim V, for every V
  By nilpotent_longest_chain, choose m ∈ ℕ such that
      ∃ u : V, 0 < m ∧ T ^ m = 0 ∧ (T ^ (m - 1)) u ≠ 0
    := nilpotent_longest_chain ‹V ≠ {0}› ‹T is nilpotent›
  Choose u ∈ V such that 0 < m ∧ T ^ m = 0 ∧ (T ^ (m - 1)) u ≠ 0, and call this chain
    := this
  Define v = the list u, T u, …, (T ^ (m - 1)) u
  Define U = span v
  By 2.6, U is a subspace of V
    := (span_smallest v).1
  By nilpotent_chain_independent and chain, v is a basis of U
    := ⟨nilpotent_chain_independent chain.1 chain.2.1 chain.2.2, rfl⟩
  By dim_eq_length, dim U = m
    := dim_eq_length this
  By cyclic_span_invariant and chain, U is invariant under T
    := cyclic_span_invariant u chain.2.1
  We consider the cases of U = Set.univ
  Case U = Set.univ
    Then v is a basis of V
      := by rw [← this]; exact ‹IsBasis v U›
    By reversed_chain_jordan_basis and chain, ∃ n : ℕ, ∃ w : Fin n → V, w is a Jordan basis for T
      := reversed_chain_jordan_basis chain.1 chain.2.1 this
  Case U ≠ Set.univ
    By 2.37, dim U ≤ n
      := by rw [← ‹dim V = n›]; exact
        dim_le ‹IsFiniteDimensional V› ‹Subspace U›
    We claim that dim U ≠ n
      Suppose dim U = n
      Then dim U = dim V
        := by rw [‹dim V = n›]; exact this
      By 2.39, U = Set.univ
        := eq_univ_of_dim_eq ‹IsFiniteDimensional V› ‹Subspace U› this
      This is a contradiction
    Then dim U < n
      := by omega
    We claim that U ≠ {0}
      Suppose U = {0}
      Choose j ∈ Fin m such that j.val = m - 1
        := ⟨⟨m - 1, by omega⟩, rfl⟩
      By 2.6, (T ^ (m - 1)) u ∈ U
        := by rw [← this]; exact (span_smallest v).2.1 j
      Then (T ^ (m - 1)) u = 0
        := by rw [‹U = {0}›] at this; exact this
      By chain, (T ^ (m - 1)) u ≠ 0, a contradiction
        := chain.2.2
    By cyclic_invariant_complement and chain, choose W ∈ Set V such that
        W is invariant under T ∧ sum_space ![U, W] = Set.univ ∧ ![U, W] is a direct sum,
        and call this complement
      := cyclic_invariant_complement ‹IsFiniteDimensional V› chain.1 chain.2.1 chain.2.2
    By complement, W is a subspace of V
      := complement.1.1
    We claim that W ≠ {0}
      Suppose W = {0}
      We claim that ∀ x : V, x ∈ U
        Let x ∈ V
        By complement, x ∈ sum_space ![U, W]
          := by rw [complement.2.1]; exact True.intro
        Choose w ∈ Fin 2 → V such that (∀ k, w k ∈ ![U, W] k) ∧ x = ∑ k, w k
          := this
        We have w 1 ∈ W
          := ‹(∀ k, w k ∈ ![U, W] k) ∧ x = ∑ k, w k›.1 1
        Then w 1 = 0
          := by rw [‹W = {0}›] at this; exact this
        By sum_two, x = w 0 + 0
          := by rw [‹(∀ k, w k ∈ ![U, W] k) ∧ x = ∑ k, w k›.2, sum_two, this]
        Then x = w 0
          := by rw [this]; exact VectorSpace.additive_identity (w 0)
        Then x ∈ U
          := by rw [this]; exact ‹(∀ k, w k ∈ ![U, W] k) ∧ x = ∑ k, w k›.1 0
      By Arta.Almanac.Sets.eq_univ_of_forall, U = Set.univ
        := Arta.Almanac.Sets.eq_univ_of_forall this
      This is a contradiction
    Define Z = ![U, W]
    We claim that ∀ k, (Z k) is a subspace of V, and call this hZ
      By Arta.Almanac.FiniteSets.forall_two, ∀ k, (Z k) is a subspace of V
        := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹Subspace U›, ‹Subspace W›⟩
    We claim that ∀ k, (Z k) is invariant under T, and call this invariant
      By Arta.Almanac.FiniteSets.forall_two and complement, ∀ k, (Z k) is invariant under T
        := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹invariant_subspace U T›, complement.1⟩
    By 3.94, hZ and complement, dim (sum_space Z) = dim U + dim W
      := by rw [(direct_sum_iff_dim ‹IsFiniteDimensional V› hZ).mp complement.2.2, sum_two]; exact rfl
    By complement, n = m + dim W
      := by rw [complement.2.1, ‹dim U = m›, ‹dim V = n›] at this; exact this
    Then dim W < n
      := by omega
    We claim that ∀ k, dim (Z k) < n, and call this smaller
      By Arta.Almanac.FiniteSets.forall_two, ∀ k, dim (Z k) < n
        := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹dim U < n›, ‹dim W < n›⟩
    We claim that ∀ k, Z k ≠ {0}, and call this nonzero
      By Arta.Almanac.FiniteSets.forall_two, ∀ k, Z k ≠ {0}
        := (Arta.Almanac.FiniteSets.forall_two _).mpr ⟨‹U ≠ {0}›, ‹W ≠ {0}›⟩
    Define S = fun k : Fin 2 ↦ componentOperator T Z k
    We claim that ∀ k, (S k) has Jordan chains
      Let k ∈ Fin 2
      By hZ, (Z k) is a subspace of V
        := hZ k
      By 2.25, (Z k) is finite-dimensional
        := subspace_finite_dimensional ‹IsFiniteDimensional V› this
      By subspace_carrier_finite, (Set.univ : Set (Z k)) is finite-dimensional
        := subspace_carrier_finite (U := Z k) ‹Subspace (Z k)› this
      By nonzero, Z k ≠ {0}
        := nonzero k
      By subspace_carrier_nontrivial, (Set.univ : Set (Z k)) ≠ {0}
        := subspace_carrier_nontrivial (U := Z k) ‹Subspace (Z k)› this
      By invariant, (Z k) is invariant under T
        := invariant k
      By restriction_nilpotent, (S k) is nilpotent
        := restriction_nilpotent (Z k) ‹Subspace (Z k)› this ‹T is nilpotent›
      By subspace_carrier_dimension, dim (Set.univ : Set (Z k)) = dim (Z k)
        := subspace_carrier_dimension (U := Z k) ‹Subspace (Z k)› ‹IsFiniteDimensional (Z k)›
      By smaller, dim (Z k) < n
        := smaller k
      By the induction hypothesis, choose r ∈ ℕ such that
          ∃ b : Fin r → Z k, b is a Jordan basis for (S k)
        := ih (dim (Z k)) this
          ‹IsFiniteDimensional (Set.univ : Set (Z k))›
          ‹(Set.univ : Set (Z k)) ≠ {0}› ‹(S k) is nilpotent›
          ‹dim (Set.univ : Set (Z k)) = dim (Z k)›
      Choose b ∈ Fin r → Z k such that b is a Jordan basis for (S k)
        := this
      By jordan_chains_of_basis, (S k) has Jordan chains
        := jordan_chains_of_basis this
    We claim that ∀ k x, S k x = T x
      Let k ∈ Fin 2
      Let x : Z k
      By hZ, (Z k) is a subspace of V
        := hZ k
      By invariant, (Z k) is invariant under T
        := invariant k
      Then S k x = T x
        := restrictOp_spec T (Z k) ‹Subspace (Z k)› this x
    By jordan_chains_direct_sum, hZ and complement, T has Jordan chains
      := jordan_chains_direct_sum ‹IsFiniteDimensional V› hZ
        complement.2.1 complement.2.2 this ‹∀ k, JordanChains (S k)›
    By jordan_basis_of_chains, ∃ n : ℕ, ∃ w : Fin n → V, w is a Jordan basis for T
      := jordan_basis_of_chains this

end JordanBases

section ComplexJordanBases

Throughout, let W be a vector space over ℂ.
Throughout, suppose W is finite-dimensional.
Throughout, suppose W ≠ {0}.

Theorem 8.46 exists_jordan_basis (Jordan form)
  Let T be a linear map from W to W.
  Then ∃ n : ℕ, ∃ v : Fin n → W, v is a Jordan basis for T.
Proof
  By exists_eigenvalue_list, choose m ∈ ℕ such that ∃ μ : Fin m → ℂ, μ lists the distinct eigenvalues of T
    := exists_eigenvalue_list ‹IsFiniteDimensional W› ‹W ≠ {0}› T
  Choose μ ∈ Fin m → ℂ such that μ lists the distinct eigenvalues of T
    := this
  Define U = fun k : Fin m ↦ G(μ k, T)
  We claim that ∀ k, (U k) is a subspace of W, and call this hU
    Let k ∈ Fin m
    By generalizedEigenspace_subspace, (U k) is a subspace of W
      := generalizedEigenspace_subspace ‹IsFiniteDimensional W›
        ‹W ≠ {0}› T (μ k)
  By 8.22, (∀ k, (U k) is invariant under T) ∧
      (∀ k, (generalizedRestriction T (μ k)) is nilpotent) ∧
      sum_space U = Set.univ ∧ U is a direct sum, and call this decomposition
    := generalized_eigenspace_decomposition ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹eigenvalues μ T›
  We claim that (∀ k, ∃ S : LinearMap (F := ℂ) (U k) (U k),
      S has Jordan chains ∧ ∀ u, S u = T u)
    Let k ∈ Fin m
    By hU, (U k) is a subspace of W
      := hU k
    By 2.25, (U k) is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional W› this
    We claim that (Set.univ : Set (U k)) is finite-dimensional, and call this hfinite
      By subspace_carrier_finite, (Set.univ : Set (U k)) is finite-dimensional
        := subspace_carrier_finite (U := U k) ‹Subspace (U k)› ‹IsFiniteDimensional (U k)›
    We have (μ k) is an eigenvalue of T
      := (‹eigenvalues μ T›.2 (μ k)).mpr ⟨k, rfl⟩
    Choose v ∈ W such that v ≠ 0 ∧ T v = μ k • v
      := this
    By eigenspace_subset_generalized, v ∈ U k
      := eigenspace_subset_generalized ‹IsFiniteDimensional W›
        ‹W ≠ {0}› (μ k) T ‹v ≠ 0 ∧ T v = μ k • v›.2
    We claim that (Set.univ : Set (U k)) ≠ {0}, and call this nonzero
      By subspace_carrier_nonzero, (Set.univ : Set (U k)) ≠ {0}
        := subspace_carrier_nonzero (U := U k) ‹Subspace (U k)› ‹v ∈ U k› ‹v ≠ 0 ∧ T v = μ k • v›.1
    Define M = T - μ k • I
    Define N = generalizedRestriction T (μ k)
    By decomposition, N is nilpotent
      := decomposition.2.1 k
    By 8.45, hfinite and nonzero, choose r ∈ ℕ such that ∃ b : Fin r → U k, b is a Jordan basis for N
      := nilpotent_has_jordan_basis hfinite nonzero this
    Choose b ∈ Fin r → U k such that b is a Jordan basis for N
      := this
    By jordan_chains_of_basis, N has Jordan chains
      := jordan_chains_of_basis this
    Define S = N + μ k • I (F := ℂ) (V := U k)
    By jordan_chains_shift, S has Jordan chains
      := jordan_chains_shift (F := ℂ) (μ k) this
    We claim that ∀ u : U k, S u = T u
      Let u : U k
      By generalizedEigenspace_shift_invariant, (U k) is invariant under M
        := generalizedEigenspace_shift_invariant ‹IsFiniteDimensional W›
          ‹W ≠ {0}› T (μ k)
      We have N u = M u
        := restrictOp_spec M (U k) ‹Subspace (U k)› this u
      By operator_difference_apply, N u = T u - μ k • u
        := by rw (transparency := .default) [this, operator_difference_apply, map_smul_apply (F := ℂ), map_id_spec]; exact rfl
      We have S u = (T u - μ k • u) + μ k • u
        := by
          simp only [S]
          rw (transparency := .default) [map_add_apply, map_smul_apply (F := ℂ), map_id_spec]
          exact congrArg (fun x : W ↦ x + μ k • (u : W)) this
      By VectorSpace.associativity,
          μ k • u + (T u - μ k • u) = μ k • u + T u - μ k • u
        := (VectorSpace.associativity (μ k • (u : W)) (T u) (-(μ k • (u : W)))).symm
      By VectorSpace.commutativity and translate_difference, S u = T u
        := by rw [‹(S u : W) = (T u - μ k • (u : W)) + μ k • (u : W)›,
          VectorSpace.commutativity (T u - μ k • (u : W)) (μ k • (u : W)), this]; exact
          translate_difference (μ k • (u : W)) (T u)
    Take S
    Then S has Jordan chains ∧ ∀ u, S u = T u
      := ⟨‹JordanChains S›, this⟩
  Choose S : (k : Fin m) → LinearMap (F := ℂ) (U k) (U k)
      such that ∀ k, (S k) has Jordan chains ∧ ∀ u, S k u = T u, and call this local_choices
    := Classical.axiomOfChoice this
  We claim that ∀ k, (S k) has Jordan chains
    Let k ∈ Fin m
    By local_choices, (S k) has Jordan chains
      := (local_choices k).1
  We claim that ∀ k u, S k u = T u
    Let k ∈ Fin m
    Let u : U k
    By local_choices, S k u = T u
      := (local_choices k).2 u
  By jordan_chains_direct_sum, hU and decomposition, T has Jordan chains
    := jordan_chains_direct_sum ‹IsFiniteDimensional W› hU
      decomposition.2.2.1 decomposition.2.2.2 this ‹∀ k, JordanChains (S k)›
  By jordan_basis_of_chains, ∃ n : ℕ, ∃ v : Fin n → W, v is a Jordan basis for T
    := jordan_basis_of_chains this

end ComplexJordanBases

end Corpus.Axler
