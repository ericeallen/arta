import Corpus.Axler.Operations
import ArtaReader.Almanac.LeanLibrary.Fin
import ArtaReader.Almanac.LeanLibrary.Nat


open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteSets Arta.Almanac.Sets
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Definition 1.33 Subspace (subspace)
  Let U ⊆ V.
  U is a subspace of V iff
    U, with the additive identity, addition and scalar multiplication of V, is a vector space over F.

Theorem 1.34 subspace_iff (conditions for a subspace)
  Let U ⊆ V.
  Then U is a subspace of V iff
    (additive identity) 0 ∈ U;
    (closed under addition) for all u ∈ U and w ∈ U, u + w ∈ U;
    (closed under scalar multiplication) for all a ∈ F and u ∈ U, a • u ∈ U.
Proof
  First suppose U is a subspace of V
    By 1.33, (additive identity)–(closed under scalar multiplication) hold, as desired
      := by rw [Subspace] at this; exact ⟨this.2.2.1, this.1, this.2.1⟩
  Conversely, suppose (additive identity)–(closed under scalar multiplication) hold, and call this h
    We claim that for all u ∈ U, -u ∈ U
      Let u ∈ U
      By h and 1.32, -u ∈ U
        := by rw [← neg_one_smul u]; exact h.2.2 (-1) u ‹u ∈ U›
    Hence ∀ u ∈ U, ∃ w ∈ U, u + w = 0
      := fun u hu ↦ ⟨-u, this u hu, neg_spec u⟩
    Thus U is a subspace of V, as desired
      := ⟨h.2.1, h.2.2, h.1, fun u _ v _ ↦ VectorSpace.commutativity u v,
          fun u _ v _ w _ ↦ VectorSpace.associativity u v w,
          fun a b v _ ↦ VectorSpace.scalar_associativity a b v,
          fun v _ ↦ VectorSpace.additive_identity v, this,
          fun v _ ↦ VectorSpace.multiplicative_identity v,
          fun a u _ v _ ↦ VectorSpace.distributivity_over_vectors a u v,
          fun a b v _ ↦ VectorSpace.distributivity_over_scalars a b v⟩


Theorem subspace_neg
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let u ∈ U.
  Then -u ∈ U.
Proof
  By 1.34, for all a ∈ F and v ∈ U, a • v ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).2.2
  By 1.32, -u ∈ U, as desired
    := by rw [← neg_one_smul u]; exact this (-1) u ‹u ∈ U›

Theorem subspace_sub
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let u, w ∈ U.
  Then u - w ∈ U.
Proof
  By subspace_neg, -w ∈ U
    := subspace_neg ‹Subspace U› ‹w ∈ U›
  By 1.34, ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).2.1
  Hence u - w ∈ U, as desired
    := this u ‹u ∈ U› (-w) ‹-w ∈ U›

Theorem subspace_sum
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Let m ∈ ℕ and w : Fin m → V.
  Suppose for all k ∈ Fin m, w k ∈ U.
  Then ∑ k, w k ∈ U.
Proof
  By 1.34, 0 ∈ U ∧ (∀ u ∈ U, ∀ v ∈ U, u + v ∈ U) ∧
      (∀ a : F, ∀ u ∈ U, a • u ∈ U)
    := (subspace_iff U).mp ‹Subspace U›
  Hence ∑ k, w k ∈ U, as desired using sum_closed
    := sum_closed (S := Finset.univ) this.1 this.2.1
      (fun k _ ↦ ‹∀ k, w k ∈ U› k)

Definition 1.36 sum_space (sum of subspaces)
  Let m ∈ ℕ and U : Fin m → Set V.
  Define sum_space U = {u : V | ∃ w : Fin m → V, (∀ k, w k ∈ U k) ∧ u = ∑ k, w k}.

Theorem 1.40 sum_smallest (sum of subspaces is the smallest containing subspace)
  Let m ∈ ℕ and U : Fin m → Set V.
  Suppose for all k ∈ Fin m, (U k) is a subspace of V.
  Then (sum_space U) is a subspace of V ∧
    (∀ k, U k ⊆ sum_space U) ∧
    (for all W ⊆ V such that W is a subspace of V,
      (∀ k, U k ⊆ W) → sum_space U ⊆ W).
Proof
  We claim that 0 ∈ sum_space U
    We claim that for all k ∈ Fin m, 0 ∈ U k
      Let k ∈ Fin m
      Then (U k) is a subspace of V
        := ‹∀ k, Subspace (U k)› k
      By 1.34, 0 ∈ U k
        := ((subspace_iff (U k)).mp this).1
    We have 0 = ∑ _k : Fin m, (0 : V) using sum_zero
      := (sum_zero (A := V) Finset.univ).symm
    Then 0 ∈ sum_space U
      := ⟨fun _ ↦ 0, ‹∀ k, 0 ∈ U k›, this⟩
  We claim that for all u, v ∈ sum_space U, u + v ∈ sum_space U
    Let u, v ∈ sum_space U
    Choose w : Fin m → V such that (∀ k, w k ∈ U k) ∧ u = ∑ k, w k
      := ‹u ∈ sum_space U›
    Choose z : Fin m → V such that (∀ k, z k ∈ U k) ∧ v = ∑ k, z k
      := ‹v ∈ sum_space U›
    We claim that for all k ∈ Fin m, w k + z k ∈ U k
      Let k ∈ Fin m
      We have w k ∈ U k ∧ z k ∈ U k
        := ⟨‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.1 k, ‹(∀ k, z k ∈ U k) ∧ v = ∑ k, z k›.1 k⟩
      Then (U k) is a subspace of V
        := ‹∀ k, Subspace (U k)› k
      By 1.34, ∀ x ∈ U k, ∀ y ∈ U k, x + y ∈ U k
        := ((subspace_iff (U k)).mp this).2.1
      Hence w k + z k ∈ U k
        := this (w k) ‹w k ∈ U k ∧ z k ∈ U k›.1 (z k) ‹w k ∈ U k ∧ z k ∈ U k›.2
    We have u + v = ∑ k, (w k + z k) using sum_add_distrib
      := by rw [sum_add_distrib, ← ‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.2,
        ← ‹(∀ k, z k ∈ U k) ∧ v = ∑ k, z k›.2]
    Then u + v ∈ sum_space U
      := ⟨fun k ↦ w k + z k, ‹∀ k, w k + z k ∈ U k›, this⟩
  We claim that for all a ∈ F and u ∈ sum_space U, a • u ∈ sum_space U
    Let a ∈ F
    Let u ∈ sum_space U
    Choose w : Fin m → V such that (∀ k, w k ∈ U k) ∧ u = ∑ k, w k
      := ‹u ∈ sum_space U›
    We claim that for all k ∈ Fin m, a • w k ∈ U k
      Let k ∈ Fin m
      We have w k ∈ U k
        := ‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.1 k
      Then (U k) is a subspace of V
        := ‹∀ k, Subspace (U k)› k
      By 1.34, for all c ∈ F and x ∈ U k, c • x ∈ U k
        := ((subspace_iff (U k)).mp this).2.2
      Hence a • w k ∈ U k
        := this a (w k) ‹w k ∈ U k›
    By 1.31, a • (0 : V) = 0
      := smul_zero a
    We have a • u = ∑ k, a • w k using sum_map
      := by
        rw [‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.2]
        exact sum_map Finset.univ (f := fun v ↦ a • v) w ‹a • (0 : V) = 0›
          (fun x y ↦ VectorSpace.distributivity_over_vectors a x y)
    Then a • u ∈ sum_space U
      := ⟨fun k ↦ a • w k, ‹∀ k, a • w k ∈ U k›, this⟩
  Thus (sum_space U) is a subspace of V using 1.34
    := (subspace_iff (sum_space U)).mpr ⟨‹0 ∈ sum_space U›,
      ‹∀ u ∈ sum_space U, ∀ v ∈ sum_space U, u + v ∈ sum_space U›, this⟩
  We claim that for all k ∈ Fin m, U k ⊆ sum_space U
    Let k ∈ Fin m
    Let v ∈ U k
    Define w = fun j : Fin m ↦ if j = k then v else 0
    We claim that for all j ∈ Fin m, w j ∈ U j
      Let j ∈ Fin m
      We consider the cases of j = k
      Case j = k
        Then w j ∈ U j
          := by simp only [w, this]; exact ‹v ∈ U k›
      Case j ≠ k
        Then (U j) is a subspace of V
          := ‹∀ k, Subspace (U k)› j
        By 1.34, w j ∈ U j
          := by simp only [w, ite_eq_right ‹¬ j = k›]; exact ((subspace_iff (U j)).mp this).1
    We have v = ∑ j, w j using sum_single
      := (sum_single k v).symm
    Then v ∈ sum_space U
      := ⟨w, ‹∀ j, w j ∈ U j›, this⟩
  We claim that for all W ⊆ V such that W is a subspace of V,
      (∀ k, U k ⊆ W) → sum_space U ⊆ W
    Let W : Set V
    Suppose W is a subspace of V
    Suppose ∀ k, U k ⊆ W
    Let u ∈ sum_space U
    Choose w : Fin m → V such that (∀ k, w k ∈ U k) ∧ u = ∑ k, w k
      := ‹u ∈ sum_space U›
    We claim that for all k ∈ Fin m, w k ∈ W
      Let k ∈ Fin m
      We have w k ∈ U k
        := ‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.1 k
      Then w k ∈ W
        := ‹∀ k, U k ⊆ W› k this
    By subspace_sum, ∑ k, w k ∈ W
      := subspace_sum (U := W) ‹Subspace W› this
    Hence u ∈ W
      := by rw [‹(∀ k, w k ∈ U k) ∧ u = ∑ k, w k›.2]; exact this
  Thus (sum_space U) is a subspace of V ∧ (∀ k, U k ⊆ sum_space U) ∧
      (for all W ⊆ V such that W is a subspace of V,
        (∀ k, U k ⊆ W) → sum_space U ⊆ W), as desired
    := ⟨‹Subspace (sum_space U)›, ‹∀ k, U k ⊆ sum_space U›, this⟩

Definition 1.41 direct_sum (direct sum)
  Let m ∈ ℕ and U : Fin m → Set V.
  U is a direct sum iff
    ∀ u ∈ sum_space U, ∃! w : Fin m → V, (∀ k, w k ∈ U k) ∧ u = ∑ k, w k.

Theorem 1.45 direct_sum_iff (condition for a direct sum)
  Let m ∈ ℕ and U : Fin m → Set V.
  Suppose for all k ∈ Fin m, (U k) is a subspace of V.
  Then (U is a direct sum) ↔
    ∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0.
Proof
  First suppose U is a direct sum
    We claim that for all k ∈ Fin m, 0 ∈ U k
      Let k ∈ Fin m
      Then (U k) is a subspace of V
        := ‹∀ k, Subspace (U k)› k
      By 1.34, 0 ∈ U k
        := ((subspace_iff (U k)).mp this).1
    We have 0 = ∑ _k : Fin m, (0 : V) using sum_zero
      := (sum_zero (A := V) Finset.univ).symm
    We have 0 ∈ sum_space U
      := ⟨fun _ ↦ 0, ‹∀ k, 0 ∈ U k›, this⟩
    There is a unique w : Fin m → V such that
        (∀ k, w k ∈ U k) ∧ 0 = ∑ k, w k
      := ‹direct_sum U› 0 this
    Let w : Fin m → V
    Suppose ∀ k, w k ∈ U k
    Suppose (∑ k, w k) = 0
    We have w = fun _ ↦ 0
      := Arta.Almanac.Logic.unique_equal ‹∃! w : Fin m → V, (∀ k, w k ∈ U k) ∧ 0 = ∑ k, w k› ⟨‹∀ k, w k ∈ U k›, ‹(∑ k, w k) = 0›.symm⟩
        ⟨‹∀ k, (0 : V) ∈ U k›, ‹(0 : V) = ∑ _k : Fin m, (0 : V)›⟩
    Hence ∀ k, w k = 0, as desired
      := congrFun this
  Conversely, suppose ∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0
    Let v ∈ sum_space U
    Choose w : Fin m → V such that (∀ k, w k ∈ U k) ∧ v = ∑ k, w k
      := ‹v ∈ sum_space U›
    Take w
    Then (∀ k, w k ∈ U k) ∧ v = ∑ k, w k, as desired
      := ‹(∀ k, w k ∈ U k) ∧ v = ∑ k, w k›
    Let u : Fin m → V
      Suppose (∀ k, u k ∈ U k) ∧ v = ∑ k, u k
      We have v = ∑ k, w k
        := ‹(∀ k, w k ∈ U k) ∧ v = ∑ k, w k›.2
      Also v = ∑ k, u k
        := ‹(∀ k, u k ∈ U k) ∧ v = ∑ k, u k›.2
      Subtracting these two equations, we have 0 = ∑ k, (w k - u k)
        := by
          rw [sum_subtract Finset.univ w u, ← (sub_eq_zero v v).mpr rfl]
          exact this
      We claim that for all k ∈ Fin m, w k - u k ∈ U k
        Let k ∈ Fin m
        We have w k ∈ U k ∧ u k ∈ U k
          := ⟨‹(∀ k, w k ∈ U k) ∧ v = ∑ k, w k›.1 k, ‹(∀ k, u k ∈ U k) ∧ v = ∑ k, u k›.1 k⟩
        Then (U k) is a subspace of V
          := ‹∀ k, Subspace (U k)› k
        By subspace_sub, w k - u k ∈ U k
          := subspace_sub (U := U k) this ‹w k ∈ U k ∧ u k ∈ U k›.1 ‹w k ∈ U k ∧ u k ∈ U k›.2
      Because ∀ k, w k - u k ∈ U k, we have ∀ k, w k - u k = 0
        := ‹∀ w : Fin m → V, (∀ k, w k ∈ U k) → (∑ k, w k) = 0 → ∀ k, w k = 0›
          (fun k ↦ w k - u k) this ‹(0 : V) = ∑ k, (w k - u k)›.symm
      We claim that for all k ∈ Fin m, u k = w k
        Let k ∈ Fin m
        We have w k - u k = 0
          := ‹∀ k, w k - u k = 0› k
        By sub_eq_zero, u k = w k
          := ((sub_eq_zero (w k) (u k)).mp this).symm
      Thus u = w, as desired
        := funext this

Theorem 1.46 direct_sum_two_iff (direct sum of two subspaces)
  Let U, W ⊆ V.
  Suppose U is a subspace of V and W is a subspace of V.
  Then (![U, W] is a direct sum) ↔ U ∩ W = {0}.
Proof
  We have for all k ∈ Fin 2, (![U, W] k) is a subspace of V using forall_two
    := (forall_two _).mpr ⟨‹Subspace U›, ‹Subspace W›⟩
  First suppose ![U, W] is a direct sum
    We claim that for all v ∈ U ∩ W, v = 0
      Let v ∈ U ∩ W
      Then 0 = v + -v
        := (inverse_equation v).symm
      We have v ∈ U
        := ‹v ∈ U ∩ W›.1
      By subspace_neg, -v ∈ W
        := subspace_neg ‹Subspace W› ‹v ∈ U ∩ W›.2
      We have ∀ k : Fin 2, ![v, -v] k ∈ ![U, W] k using forall_two
        := (forall_two _).mpr ⟨‹v ∈ U›, this⟩
      We have (∑ k : Fin 2, ![v, -v] k) = 0 using sum_two
        := by rw [sum_two]; exact ‹(0 : V) = v + -v›.symm
      By 1.45, ∀ k : Fin 2, ![v, -v] k = 0
        := (direct_sum_iff (U := ![U, W]) ‹∀ k : Fin 2, Subspace (![U, W] k)›).mp
          ‹direct_sum ![U, W]› ![v, -v] ‹∀ k : Fin 2, ![v, -v] k ∈ ![U, W] k› this
      Hence v = 0
        := this 0
    By 1.34, 0 ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).1
    By 1.34, 0 ∈ W
      := ((subspace_iff W).mp ‹Subspace W›).1
    We have 0 ∈ U ∩ W
      := ⟨‹0 ∈ U›, this⟩
    Thus U ∩ W = {0}, as desired using equal_singleton
      := (equal_singleton (U ∩ W) 0).mpr ⟨this, ‹∀ v ∈ U ∩ W, v = 0›⟩
  Conversely, suppose U ∩ W = {0}
    It suffices to show ∀ w : Fin 2 → V,
        (∀ k, w k ∈ ![U, W] k) → (∑ k, w k) = 0 → ∀ k, w k = 0 using 1.45
      := (direct_sum_iff (U := ![U, W]) ‹∀ k : Fin 2, Subspace (![U, W] k)›).mpr
    Let w : Fin 2 → V
    Suppose ∀ k, w k ∈ ![U, W] k
    Suppose (∑ k, w k) = 0
    We have w 0 ∈ U ∧ w 1 ∈ W
      := ⟨‹∀ k, w k ∈ ![U, W] k› 0, ‹∀ k, w k ∈ ![U, W] k› 1⟩
    We have 0 = w 0 + w 1, and call this hsum using sum_two
      := by rw [← sum_two]; exact ‹(∑ k, w k) = 0›.symm
    The equation above implies that w 0 = -w 1 using add_eq_neg
      := (add_eq_neg (w 0) (w 1)).mp this.symm
    By subspace_neg, -w 1 ∈ W
      := subspace_neg ‹Subspace W› ‹w 0 ∈ U ∧ w 1 ∈ W›.2
    Hence w 0 ∈ W
      := by rw [‹w 0 = -w 1›]; exact this
    Thus w 0 ∈ U ∩ W
      := ⟨‹w 0 ∈ U ∧ w 1 ∈ W›.1, this⟩
    By equal_singleton, ∀ x ∈ U ∩ W, x = 0
      := ((equal_singleton (U ∩ W) 0).mp ‹U ∩ W = {0}›).2
    Hence w 0 = 0
      := this (w 0) ‹w 0 ∈ U ∩ W›
    By hsum, w 1 = 0
      := by
        rw [‹w 0 = 0›, VectorSpace.commutativity, VectorSpace.additive_identity] at hsum
        exact hsum.symm
    Hence ∀ k : Fin 2, w k = 0, as desired using forall_two
      := (forall_two _).mpr ⟨‹w 0 = 0›, this⟩

end Corpus.Axler
