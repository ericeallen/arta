import Corpus.Axler.Ch7D
import Corpus.Axler.Ch5D

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

Definition 9.1 BilinearForm (bilinear form)
  Let F be ℝ or ℂ.
  Let V be a vector space over F.
  A bilinear form on V is a function β : V → V → F such that
    (additivity in the first slot) for all u, v, w ∈ V, β (u + v) w = β u w + β v w;
    (homogeneity in the first slot) for all a ∈ F and u, v ∈ V, β (a • u) v = a ⋅ β u v;
    (additivity in the second slot) for all u, v, w ∈ V, β u (v + w) = β u v + β u w;
    (homogeneity in the second slot) for all a ∈ F and u, v ∈ V, β u (a • v) = a ⋅ β u v.

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Definition 9.3 bilinear_forms (set of bilinear forms)
  Define bilinear_forms = BilinearForm V.

Theorem bilinear_ext
  Let β and γ be bilinear forms on V.
  Suppose ∀ u v : V, β u v = γ u v.
  Then β = γ.
Proof
  We have β.toFun = γ.toFun
    := Arta.Almanac.Functions.equal_two_variables ‹∀ u v : V, β u v = γ u v›
  Then β = γ, as desired
    := (BilinearForm.mk.injEq β.toFun β.additivity_in_the_first_slot
      β.homogeneity_in_the_first_slot β.additivity_in_the_second_slot
      β.homogeneity_in_the_second_slot γ.toFun γ.additivity_in_the_first_slot
      γ.homogeneity_in_the_first_slot γ.additivity_in_the_second_slot
      γ.homogeneity_in_the_second_slot).mpr this

Definition bilinear_zero (zero bilinear form)
  Define bilinear_zero to be the unique β ∈ BilinearForm V such that
    ∀ u v : V, β u v = 0.
Proof of existence and uniqueness
  We claim that ∀ u v w : V, (0 : F) = 0 + 0
    Let u, v, w ∈ V
    Then (0 : F) = 0 + 0
      := by ring
  We claim that ∀ a : F, ∀ u v : V, 0 = a ⋅ 0
    Let a ∈ F
    Let u, v ∈ V
    Then 0 = a ⋅ 0
      := by ring
  Choose β ∈ BilinearForm V such that ∀ u v : V, β u v = 0
    := ⟨⟨fun _ _ ↦ 0, ‹∀ u v w : V, (0 : F) = 0 + 0›, this,
      ‹∀ u v w : V, (0 : F) = 0 + 0›, this⟩, fun _ _ ↦ rfl⟩
  Take β
  Then ∀ u v : V, β u v = 0, as desired
    := ‹∀ u v : V, β u v = 0›
  Let γ ∈ BilinearForm V
    Suppose ∀ u v : V, γ u v = 0
    We claim that ∀ u v : V, γ u v = β u v
      Let u, v ∈ V
      Then γ u v = β u v
        := by rw [‹∀ u v : V, γ u v = 0›, ‹∀ u v : V, β u v = 0›]
    By bilinear_ext, γ = β, as desired
      := bilinear_ext this

noncomputable instance bilinearZero {F : RealOrComplex} {V : Type*} [VectorSpace V F] :
    Zero (BilinearForm V) :=
  ⟨_root_.Corpus.Axler.bilinear_zero⟩

Definition bilinear_add (addition of bilinear forms)
  Let β and γ be bilinear forms on V.
  Define β + γ to be the unique δ ∈ BilinearForm V such that
    ∀ u v : V, δ u v = β u v + γ u v.
Proof of existence and uniqueness
  We claim that ∀ u v w : V, β (u + v) w + γ (u + v) w =
      (β u w + γ u w) + (β v w + γ v w)
    Let u, v, w ∈ V
    Then β (u + v) w + γ (u + v) w = (β u w + γ u w) + (β v w + γ v w)
      := by rw [BilinearForm.additivity_in_the_first_slot,
        BilinearForm.additivity_in_the_first_slot]; ring
  We claim that ∀ a : F, ∀ u v : V, β (a • u) v + γ (a • u) v = a ⋅ (β u v + γ u v)
    Let a ∈ F
    Let u, v ∈ V
    Then β (a • u) v + γ (a • u) v = a ⋅ (β u v + γ u v)
      := by rw [BilinearForm.homogeneity_in_the_first_slot,
        BilinearForm.homogeneity_in_the_first_slot]; ring
  We claim that ∀ u v w : V, β u (v + w) + γ u (v + w) =
      (β u v + γ u v) + (β u w + γ u w)
    Let u, v, w ∈ V
    Then β u (v + w) + γ u (v + w) = (β u v + γ u v) + (β u w + γ u w)
      := by rw [BilinearForm.additivity_in_the_second_slot,
        BilinearForm.additivity_in_the_second_slot]; ring
  We claim that ∀ a : F, ∀ u v : V, β u (a • v) + γ u (a • v) = a ⋅ (β u v + γ u v)
    Let a ∈ F
    Let u, v ∈ V
    Then β u (a • v) + γ u (a • v) = a ⋅ (β u v + γ u v)
      := by rw [BilinearForm.homogeneity_in_the_second_slot,
        BilinearForm.homogeneity_in_the_second_slot]; ring
  Choose δ ∈ BilinearForm V such that ∀ u v : V, δ u v = β u v + γ u v
    := ⟨⟨fun u v ↦ β u v + γ u v,
      ‹∀ u v w : V, β (u + v) w + γ (u + v) w = (β u w + γ u w) + (β v w + γ v w)›,
      ‹∀ a : F, ∀ u v : V, β (a • u) v + γ (a • u) v = a ⋅ (β u v + γ u v)›,
      ‹∀ u v w : V, β u (v + w) + γ u (v + w) = (β u v + γ u v) + (β u w + γ u w)›,
      this⟩, fun _ _ ↦ rfl⟩
  Take δ
  Then ∀ u v : V, δ u v = β u v + γ u v, as desired
    := ‹∀ u v : V, δ u v = β u v + γ u v›
  Let ε ∈ BilinearForm V
    Suppose ∀ u v : V, ε u v = β u v + γ u v
    We claim that ∀ u v : V, ε u v = δ u v
      Let u, v ∈ V
      Then ε u v = δ u v
        := by rw [‹∀ u v : V, ε u v = β u v + γ u v›, ‹∀ u v : V, δ u v = β u v + γ u v›]
    By bilinear_ext, ε = δ, as desired
      := bilinear_ext this

Definition bilinear_smul (scalar multiplication of bilinear forms)
  Let a ∈ F.
  Let β be a bilinear form on V.
  Define a • β to be the unique γ ∈ BilinearForm V such that
    ∀ u v : V, γ u v = a ⋅ β u v.
Proof of existence and uniqueness
  We claim that ∀ u v w : V, a ⋅ β (u + v) w = a ⋅ β u w + a ⋅ β v w
    Let u, v, w ∈ V
    Then a ⋅ β (u + v) w = a ⋅ β u w + a ⋅ β v w
      := by rw [BilinearForm.additivity_in_the_first_slot]; ring
  We claim that ∀ b : F, ∀ u v : V, a ⋅ β (b • u) v = b ⋅ (a ⋅ β u v)
    Let b ∈ F
    Let u, v ∈ V
    Then a ⋅ β (b • u) v = b ⋅ (a ⋅ β u v)
      := by rw [BilinearForm.homogeneity_in_the_first_slot]; ring
  We claim that ∀ u v w : V, a ⋅ β u (v + w) = a ⋅ β u v + a ⋅ β u w
    Let u, v, w ∈ V
    Then a ⋅ β u (v + w) = a ⋅ β u v + a ⋅ β u w
      := by rw [BilinearForm.additivity_in_the_second_slot]; ring
  We claim that ∀ b : F, ∀ u v : V, a ⋅ β u (b • v) = b ⋅ (a ⋅ β u v)
    Let b ∈ F
    Let u, v ∈ V
    Then a ⋅ β u (b • v) = b ⋅ (a ⋅ β u v)
      := by rw [BilinearForm.homogeneity_in_the_second_slot]; ring
  Choose γ ∈ BilinearForm V such that ∀ u v : V, γ u v = a ⋅ β u v
    := ⟨⟨fun u v ↦ a ⋅ β u v,
      ‹∀ u v w : V, a ⋅ β (u + v) w = a ⋅ β u w + a ⋅ β v w›,
      ‹∀ b : F, ∀ u v : V, a ⋅ β (b • u) v = b ⋅ (a ⋅ β u v)›,
      ‹∀ u v w : V, a ⋅ β u (v + w) = a ⋅ β u v + a ⋅ β u w›, this⟩, fun _ _ ↦ rfl⟩
  Take γ
  Then ∀ u v : V, γ u v = a ⋅ β u v, as desired
    := ‹∀ u v : V, γ u v = a ⋅ β u v›
  Let δ ∈ BilinearForm V
    Suppose ∀ u v : V, δ u v = a ⋅ β u v
    We claim that ∀ u v : V, δ u v = γ u v
      Let u, v ∈ V
      Then δ u v = γ u v
        := by rw [‹∀ u v : V, δ u v = a ⋅ β u v›, ‹∀ u v : V, γ u v = a ⋅ β u v›]
    By bilinear_ext, δ = γ, as desired
      := bilinear_ext this

noncomputable instance bilinearAdd {F : RealOrComplex} {V : Type*} [VectorSpace V F] :
    Add (BilinearForm V) := ⟨bilinear_add⟩

noncomputable instance bilinearSMul {F : RealOrComplex} {V : Type*} [VectorSpace V F] :
    SMul F (BilinearForm V) := ⟨bilinear_smul⟩

Theorem bilinear_zero_apply
  Let u, v ∈ V.
  Then (0 : BilinearForm V) u v = 0.
Proof
  Then (0 : BilinearForm V) u v = 0
    := bilinear_zero_spec u v

Theorem bilinear_add_apply
  Let β and γ be bilinear forms on V.
  Let u, v ∈ V.
  Then (β + γ) u v = β u v + γ u v.
Proof
  Then (β + γ) u v = β u v + γ u v
    := bilinear_add_spec β γ u v

Theorem bilinear_smul_apply
  Let a ∈ F.
  Let β be a bilinear form on V.
  Let u, v ∈ V.
  Then (a • β) u v = a ⋅ β u v.
Proof
  Then (a • β) u v = a ⋅ β u v
    := bilinear_smul_spec a β u v

Theorem bilinear_forms_vector_space (bilinear forms form a vector space)
  (BilinearForm V), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that ∀ β γ : BilinearForm V, β + γ = γ + β
    Let β, γ ∈ BilinearForm V
    We claim that ∀ u v : V, (β + γ) u v = (γ + β) u v
      Let u, v ∈ V
      Then (β + γ) u v = (γ + β) u v
        := by simp only [bilinear_add_apply]; ring
    By bilinear_ext, β + γ = γ + β, as desired
      := bilinear_ext this
  We claim that ∀ α β γ : BilinearForm V, (α + β) + γ = α + (β + γ)
    Let α, β, γ ∈ BilinearForm V
    We claim that ∀ u v : V, ((α + β) + γ) u v = (α + (β + γ)) u v
      Let u, v ∈ V
      Then ((α + β) + γ) u v = (α + (β + γ)) u v
        := by simp only [bilinear_add_apply]; ring
    By bilinear_ext, (α + β) + γ = α + (β + γ), as desired
      := bilinear_ext this
  We claim that ∀ a b : F, ∀ β : BilinearForm V, (a ⋅ b) • β = a • (b • β)
    Let a, b ∈ F
    Let β ∈ BilinearForm V
    We claim that ∀ u v : V, ((a ⋅ b) • β) u v = (a • (b • β)) u v
      Let u, v ∈ V
      Then ((a ⋅ b) • β) u v = (a • (b • β)) u v
        := by simp only [bilinear_smul_apply]; ring
    By bilinear_ext, (a ⋅ b) • β = a • (b • β), as desired
      := bilinear_ext this
  We claim that ∀ β : BilinearForm V, β + 0 = β
    Let β ∈ BilinearForm V
    We claim that ∀ u v : V, (β + 0) u v = β u v
      Let u, v ∈ V
      Then (β + 0) u v = β u v
        := by simp only [bilinear_add_apply, bilinear_zero_apply]; ring
    By bilinear_ext, β + 0 = β, as desired
      := bilinear_ext this
  We claim that ∀ β : BilinearForm V, ∃ γ : BilinearForm V, β + γ = 0
    Let β ∈ BilinearForm V
    Take (-1 : F) • β
    We claim that ∀ u v : V, (β + (-1 : F) • β) u v = (0 : BilinearForm V) u v
      Let u, v ∈ V
      Then (β + (-1 : F) • β) u v = (0 : BilinearForm V) u v
        := by simp only [bilinear_add_apply, bilinear_smul_apply, bilinear_zero_apply]; ring
    By bilinear_ext, β + (-1 : F) • β = 0, as desired
      := bilinear_ext this
  We claim that ∀ β : BilinearForm V, (1 : F) • β = β
    Let β ∈ BilinearForm V
    We claim that ∀ u v : V, ((1 : F) • β) u v = β u v
      Let u, v ∈ V
      Then ((1 : F) • β) u v = β u v
        := by simp only [bilinear_smul_apply]; ring
    By bilinear_ext, (1 : F) • β = β, as desired
      := bilinear_ext this
  We claim that ∀ a : F, ∀ β γ : BilinearForm V, a • (β + γ) = a • β + a • γ
    Let a ∈ F
    Let β, γ ∈ BilinearForm V
    We claim that ∀ u v : V, (a • (β + γ)) u v = (a • β + a • γ) u v
      Let u, v ∈ V
      Then (a • (β + γ)) u v = (a • β + a • γ) u v
        := by simp only [bilinear_add_apply, bilinear_smul_apply]; ring
    By bilinear_ext, a • (β + γ) = a • β + a • γ, as desired
      := bilinear_ext this
  We claim that ∀ a b : F, ∀ β : BilinearForm V, (a + b) • β = a • β + b • β
    Let a, b ∈ F
    Let β ∈ BilinearForm V
    We claim that ∀ u v : V, ((a + b) • β) u v = (a • β + b • β) u v
      Let u, v ∈ V
      Then ((a + b) • β) u v = (a • β + b • β) u v
        := by simp only [bilinear_add_apply, bilinear_smul_apply]; ring
    By bilinear_ext, (a + b) • β = a • β + b • β, as desired
      := bilinear_ext this
  Then (BilinearForm V), with the additive identity, addition and scalar multiplication,
      is a vector space over F, as desired
    := ⟨‹∀ β γ : BilinearForm V, β + γ = γ + β›,
      ‹∀ α β γ : BilinearForm V, (α + β) + γ = α + (β + γ)›,
      ‹∀ a b : F, ∀ β : BilinearForm V, (a ⋅ b) • β = a • (b • β)›,
      ‹∀ β : BilinearForm V, β + 0 = β›,
      ‹∀ β : BilinearForm V, ∃ γ : BilinearForm V, β + γ = 0›,
      ‹∀ β : BilinearForm V, (1 : F) • β = β›,
      ‹∀ a : F, ∀ β γ : BilinearForm V, a • (β + γ) = a • β + a • γ›, this⟩

Definition 9.4 bilinearMatrix (matrix of a bilinear form)
  Let β be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V.
  Define bilinearMatrix β e = fun j k ↦ β (e j) (e k).

Definition bilinear_matrix_map (the map taking a bilinear form to its matrix)
  Let n ∈ ℕ and e : Fin n → V.
  Define bilinear_matrix_map e to be the unique M ∈
    LinearMap (BilinearForm V) (Fin n → Fin n → F) such that
      ∀ β : BilinearForm V, M β = bilinearMatrix β e.
Proof of existence and uniqueness
  We claim that ∀ β γ : BilinearForm V,
      bilinearMatrix (β + γ) e = bilinearMatrix β e + bilinearMatrix γ e
    Let β, γ ∈ BilinearForm V
    We claim that ∀ j k : Fin n, bilinearMatrix (β + γ) e j k =
        (bilinearMatrix β e + bilinearMatrix γ e) j k
      Let j, k ∈ Fin n
      Then bilinearMatrix (β + γ) e j k = (bilinearMatrix β e + bilinearMatrix γ e) j k
        := bilinear_add_apply β γ (e j) (e k)
    Then bilinearMatrix (β + γ) e = bilinearMatrix β e + bilinearMatrix γ e
      := Arta.Almanac.Functions.equal_two_variables this
  We claim that ∀ a : F, ∀ β : BilinearForm V,
      bilinearMatrix (a • β) e = a • bilinearMatrix β e
    Let a ∈ F
    Let β ∈ BilinearForm V
    We claim that ∀ j k : Fin n, bilinearMatrix (a • β) e j k = (a • bilinearMatrix β e) j k
      Let j, k ∈ Fin n
      Then bilinearMatrix (a • β) e j k = (a • bilinearMatrix β e) j k
        := bilinear_smul_apply a β (e j) (e k)
    Then bilinearMatrix (a • β) e = a • bilinearMatrix β e
      := Arta.Almanac.Functions.equal_two_variables this
  Choose M ∈ LinearMap (BilinearForm V) (Fin n → Fin n → F) such that
      ∀ β : BilinearForm V, M β = bilinearMatrix β e
    := ⟨⟨fun β ↦ bilinearMatrix β e,
      ‹∀ β γ : BilinearForm V,
        bilinearMatrix (β + γ) e = bilinearMatrix β e + bilinearMatrix γ e›, this⟩,
      fun _ ↦ rfl⟩
  Take M
  Then ∀ β : BilinearForm V, M β = bilinearMatrix β e, as desired
    := ‹∀ β : BilinearForm V, M β = bilinearMatrix β e›
  Let N ∈ LinearMap (BilinearForm V) (Fin n → Fin n → F)
    Suppose ∀ β : BilinearForm V, N β = bilinearMatrix β e
    We claim that ∀ β : BilinearForm V, N β = M β
      Let β ∈ BilinearForm V
      Then N β = M β
        := by rw [‹∀ β : BilinearForm V, N β = bilinearMatrix β e›,
          ‹∀ β : BilinearForm V, M β = bilinearMatrix β e›]
    By linear_map_ext, N = M, as desired
      := linear_map_ext this

Theorem bilinear_zero_left
  Let β be a bilinear form on V.
  Let v ∈ V.
  Then β 0 v = 0.
Proof
  We have β ((0 : F) • (0 : V)) v = 0 ⋅ β 0 v
    := β.homogeneity_in_the_first_slot 0 0 v
  Hence β 0 v = 0
    := by rw [zero_smul, Arta.Almanac.RealOrComplex.zero_mul] at this; exact this

Theorem bilinear_zero_right
  Let β be a bilinear form on V.
  Let u ∈ V.
  Then β u 0 = 0.
Proof
  We have β u ((0 : F) • (0 : V)) = 0 ⋅ β u 0
    := β.homogeneity_in_the_second_slot 0 u 0
  Hence β u 0 = 0
    := by rw [zero_smul, Arta.Almanac.RealOrComplex.zero_mul] at this; exact this

Theorem bilinear_combination_left
  Let β be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and v ∈ V.
  Then β (∑ j, a j • e j) v = ∑ j, a j ⋅ β (e j) v.
Proof
  By bilinear_zero_left, β 0 v = 0
    := bilinear_zero_left β v
  We have β (∑ j, a j • e j) v = ∑ j, β (a j • e j) v
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := fun u ↦ β u v) (fun j ↦ a j • e j)
      ‹β 0 v = 0› (fun u w ↦ β.additivity_in_the_first_slot u w v)
  We claim that ∀ j : Fin n, β (a j • e j) v = a j ⋅ β (e j) v
    Let j ∈ Fin n
    Then β (a j • e j) v = a j ⋅ β (e j) v
      := β.homogeneity_in_the_first_slot (a j) (e j) v
  Then β (∑ j, a j • e j) v = ∑ j, a j ⋅ β (e j) v
    := by rw [‹β (∑ j, a j • e j) v = ∑ j, β (a j • e j) v›]
          exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)

Theorem bilinear_combination_right
  Let β be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and u ∈ V.
  Then β u (∑ j, a j • e j) = ∑ j, a j ⋅ β u (e j).
Proof
  By bilinear_zero_right, β u 0 = 0
    := bilinear_zero_right β u
  We have β u (∑ j, a j • e j) = ∑ j, β u (a j • e j)
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := β u) (fun j ↦ a j • e j)
      ‹β u 0 = 0› (fun v w ↦ β.additivity_in_the_second_slot u v w)
  We claim that ∀ j : Fin n, β u (a j • e j) = a j ⋅ β u (e j)
    Let j ∈ Fin n
    Then β u (a j • e j) = a j ⋅ β u (e j)
      := β.homogeneity_in_the_second_slot (a j) u (e j)
  Then β u (∑ j, a j • e j) = ∑ j, a j ⋅ β u (e j)
    := by rw [‹β u (∑ j, a j • e j) = ∑ j, β u (a j • e j)›]
          exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)

Theorem bilinear_double_combination
  Let β be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V and x, y : Fin n → F.
  Then β (∑ j, x j • e j) (∑ k, y k • e k) = ∑ k, ∑ j, β (e j) (e k) ⋅ x j ⋅ y k.
Proof
  We have β (∑ j, x j • e j) (∑ k, y k • e k) =
      ∑ k, y k ⋅ β (∑ j, x j • e j) (e k)
    := bilinear_combination_right β e y _
  We claim that ∀ k : Fin n, y k ⋅ β (∑ j, x j • e j) (e k) =
      ∑ j, β (e j) (e k) ⋅ x j ⋅ y k
    Let k ∈ Fin n
    We have y k ⋅ β (∑ j, x j • e j) (e k) = ∑ j, y k ⋅ (x j ⋅ β (e j) (e k))
      := by rw [bilinear_combination_left, mul_sum]
    We claim that ∀ j : Fin n, y k ⋅ (x j ⋅ β (e j) (e k)) = β (e j) (e k) ⋅ x j ⋅ y k
      Let j ∈ Fin n
      Then y k ⋅ (x j ⋅ β (e j) (e k)) = β (e j) (e k) ⋅ x j ⋅ y k
        := by ring
    Then y k ⋅ β (∑ j, x j • e j) (e k) = ∑ j, β (e j) (e k) ⋅ x j ⋅ y k
      := by rw [‹y k ⋅ β (∑ j, x j • e j) (e k) = ∑ j, y k ⋅ (x j ⋅ β (e j) (e k))›]
            exact sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then β (∑ j, x j • e j) (∑ k, y k • e k) = ∑ k, ∑ j, β (e j) (e k) ⋅ x j ⋅ y k
    := by rw [‹β (∑ j, x j • e j) (∑ k, y k • e k) = ∑ k, y k ⋅ β (∑ j, x j • e j) (e k)›]
          exact sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem bilinear_from_matrix
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Let A ∈ Fin n → Fin n → F.
  Then ∃ β : BilinearForm V, ∀ j k, β (e j) (e k) = A j k.
Proof
  We claim that ∀ j : Fin n, ∃ φ : LinearMap V F, ∀ k, φ (e k) = A j k
    Let j ∈ Fin n
    By 3.4, ∃! φ : LinearMap V F, ∀ k, φ (e k) = A j k
      := linear_map_lemma (w := A j) ‹IsBasis e Set.univ›
    Then ∃ φ : LinearMap V F, ∀ k, φ (e k) = A j k
      := Arta.Almanac.Logic.unique_exists this
  Choose φ ∈ Fin n → LinearMap V F such that ∀ j k, φ j (e k) = A j k
    := Classical.axiomOfChoice this
  By 3.4, ∃! T : LinearMap V (LinearMap V F), ∀ j, T (e j) = φ j
    := linear_map_lemma (w := φ) ‹IsBasis e Set.univ›
  Choose T ∈ LinearMap V (LinearMap V F) such that ∀ j, T (e j) = φ j
    := Arta.Almanac.Logic.unique_exists this
  We claim that ∀ u v w : V, T (u + v) w = T u w + T v w
    Let u, v, w ∈ V
    Then T (u + v) w = T u w + T v w
      := by rw [LinearMap.additivity, map_add_apply]
  We claim that ∀ a : F, ∀ u v : V, T (a • u) v = a ⋅ T u v
    Let a ∈ F
    Let u, v ∈ V
    Then T (a • u) v = a ⋅ T u v
      := by rw [LinearMap.homogeneity, map_smul_apply]; exact rfl
  We claim that ∀ u v w : V, T u (v + w) = T u v + T u w
    Let u, v, w ∈ V
    Then T u (v + w) = T u v + T u w
      := (T u).additivity v w
  We claim that ∀ a : F, ∀ u v : V, T u (a • v) = a ⋅ T u v
    Let a ∈ F
    Let u, v ∈ V
    Then T u (a • v) = a ⋅ T u v
      := (T u).homogeneity a v
  Choose β ∈ BilinearForm V such that ∀ u v : V, β u v = T u v
    := ⟨⟨fun u v ↦ T u v, ‹∀ u v w : V, T (u + v) w = T u w + T v w›,
      ‹∀ a : F, ∀ u v : V, T (a • u) v = a ⋅ T u v›,
      ‹∀ u v w : V, T u (v + w) = T u v + T u w›, this⟩, fun _ _ ↦ rfl⟩
  Take β
  Let j, k ∈ Fin n
  Then β (e j) (e k) = A j k, as desired
    := by rw [‹∀ u v : V, β u v = T u v›,
      ‹∀ j, T (e j) = φ j›, ‹∀ j k, φ j (e k) = A j k›]

Theorem bilinear_matrix_determines
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Let β and γ be bilinear forms on V.
  Suppose bilinearMatrix β e = bilinearMatrix γ e.
  Then β = γ.
Proof
  We claim that ∀ u v : V, β u v = γ u v
    Let u, v ∈ V
    By 2.28, ∃! x : Fin n → F, u = ∑ j, x j • e j
      := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› u
    Choose x ∈ Fin n → F such that u = ∑ j, x j • e j
      := Arta.Almanac.Logic.unique_exists this
    By 2.28, ∃! y : Fin n → F, v = ∑ k, y k • e k
      := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› v
    Choose y ∈ Fin n → F such that v = ∑ k, y k • e k
      := Arta.Almanac.Logic.unique_exists this
    Define evaluate = fun A : Fin n → Fin n → F ↦ ∑ k, ∑ j, A j k ⋅ x j ⋅ y k
    We have (∑ k, ∑ j, β (e j) (e k) ⋅ x j ⋅ y k) =
        ∑ k, ∑ j, γ (e j) (e k) ⋅ x j ⋅ y k
      := congrArg evaluate ‹bilinearMatrix β e = bilinearMatrix γ e›
    Then β u v = γ u v
      := by rw [‹u = ∑ j, x j • e j›, ‹v = ∑ k, y k • e k›,
        bilinear_double_combination, bilinear_double_combination, this]
  By bilinear_ext, β = γ, as desired
    := bilinear_ext this

Theorem bilinear_basis_positive
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Suppose V ≠ {0}.
  Then 0 < n.
Proof
  Suppose for a contradiction that ¬ 0 < n
  We have n = 0
    := by omega
  Substituting 0 for n
  We claim that ∀ u : V, u = 0
    Let u ∈ V
    By 2.28, ∃! x : Fin 0 → F, u = ∑ j, x j • e j
      := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› u
    Choose x ∈ Fin 0 → F such that u = ∑ j, x j • e j
      := Arta.Almanac.Logic.unique_exists this
    We have (∑ j, x j • e j) = 0
      := sum_fin_zero (fun j ↦ x j • e j)
    Then u = 0
      := ‹u = ∑ j, x j • e j›.trans this
  We have V = {0}
    := Arta.Almanac.Sets.equal_of_membership (fun u ↦ ⟨fun _ ↦ this u, fun _ ↦ True.intro⟩)
  This is a contradiction

Theorem bilinear_pullback
  Let U be a vector space over F.
  Let β be a bilinear form on V.
  Let S and T be linear maps from U to V.
  Then ∃ γ : BilinearForm U, ∀ u v : U, γ u v = β (S u) (T v).
Proof
  We claim that ∀ u v w : U, β (S (u + v)) (T w) = β (S u) (T w) + β (S v) (T w)
    Let u, v, w ∈ U
    Then β (S (u + v)) (T w) = β (S u) (T w) + β (S v) (T w)
      := by rw [LinearMap.additivity, BilinearForm.additivity_in_the_first_slot]
  We claim that ∀ a : F, ∀ u v : U, β (S (a • u)) (T v) = a ⋅ β (S u) (T v)
    Let a ∈ F
    Let u, v ∈ U
    Then β (S (a • u)) (T v) = a ⋅ β (S u) (T v)
      := by rw [LinearMap.homogeneity, BilinearForm.homogeneity_in_the_first_slot]
  We claim that ∀ u v w : U, β (S u) (T (v + w)) = β (S u) (T v) + β (S u) (T w)
    Let u, v, w ∈ U
    Then β (S u) (T (v + w)) = β (S u) (T v) + β (S u) (T w)
      := by rw [LinearMap.additivity, BilinearForm.additivity_in_the_second_slot]
  We claim that ∀ a : F, ∀ u v : U, β (S u) (T (a • v)) = a ⋅ β (S u) (T v)
    Let a ∈ F
    Let u, v ∈ U
    Then β (S u) (T (a • v)) = a ⋅ β (S u) (T v)
      := by rw [LinearMap.homogeneity, BilinearForm.homogeneity_in_the_second_slot]
  Define form = fun (u : U) (v : U) ↦ β (S u) (T v)
  Then ∃ γ : BilinearForm U, ∀ u v : U, γ u v = β (S u) (T v)
    := ⟨⟨form,
      ‹∀ u v w : U, β (S (u + v)) (T w) = β (S u) (T w) + β (S v) (T w)›,
      ‹∀ a : F, ∀ u v : U, β (S (a • u)) (T v) = a ⋅ β (S u) (T v)›,
      ‹∀ u v w : U, β (S u) (T (v + w)) = β (S u) (T v) + β (S u) (T w)›, this⟩, fun _ _ ↦ rfl⟩

Theorem bilinear_compositions
  Let β be a bilinear form on V.
  Let T be a linear map from V to V.
  Then ∃ α ρ : BilinearForm V, ∀ u v : V, α u v = β u (T v) ∧ ρ u v = β (T u) v.
Proof
  Choose α ∈ BilinearForm V such that ∀ u v : V, α u v = β (I u) (T v)
      using bilinear_pullback
    := bilinear_pullback β I T
  Choose ρ ∈ BilinearForm V such that ∀ u v : V, ρ u v = β (T u) (I v)
      using bilinear_pullback
    := bilinear_pullback β T I
  Take α
  Take ρ
  Let u, v ∈ V
  Then α u v = β u (T v) ∧ ρ u v = β (T u) v
    := ⟨by rw [‹∀ u v : V, α u v = β (I u) (T v)›, map_id_spec],
      by rw [‹∀ u v : V, ρ u v = β (T u) (I v)›, map_id_spec]⟩

Theorem bilinear_null_subspace
  Let ρ be a bilinear form on V.
  Let U ⊆ V and v ∈ V.
  Suppose U is a subspace of V.
  Then {u : V | u ∈ U ∧ ρ u v = 0} is a subspace of V.
Proof
  By 1.34, 0 ∈ U
    := ((subspace_iff U).mp ‹Subspace U›).1
  By bilinear_zero_left, ρ 0 v = 0
    := bilinear_zero_left ρ v
  We have 0 ∈ {u : V | u ∈ U ∧ ρ u v = 0}
    := ⟨‹0 ∈ U›, this⟩
  We claim that ∀ x ∈ {u : V | u ∈ U ∧ ρ u v = 0},
      ∀ y ∈ {u : V | u ∈ U ∧ ρ u v = 0}, x + y ∈ {u : V | u ∈ U ∧ ρ u v = 0}
    Let x, y ∈ {u : V | u ∈ U ∧ ρ u v = 0}
    By 1.34, ∀ s ∈ U, ∀ t ∈ U, s + t ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).2.1
    Hence x + y ∈ U
      := this x ‹x ∈ U ∧ ρ x v = 0›.1 y ‹y ∈ U ∧ ρ y v = 0›.1
    We have ρ (x + y) v = 0
      := by rw [BilinearForm.additivity_in_the_first_slot, ‹x ∈ U ∧ ρ x v = 0›.2,
        ‹y ∈ U ∧ ρ y v = 0›.2]; ring
    Then x + y ∈ {u : V | u ∈ U ∧ ρ u v = 0}
      := ⟨‹x + y ∈ U›, this⟩
  We claim that ∀ a : F, ∀ x ∈ {u : V | u ∈ U ∧ ρ u v = 0},
      a • x ∈ {u : V | u ∈ U ∧ ρ u v = 0}
    Let a ∈ F
    Let x ∈ {u : V | u ∈ U ∧ ρ u v = 0}
    By 1.34, for all c ∈ F and s ∈ U, c • s ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).2.2
    Hence a • x ∈ U
      := this a x ‹x ∈ U ∧ ρ x v = 0›.1
    We have ρ (a • x) v = 0
      := by rw [BilinearForm.homogeneity_in_the_first_slot, ‹x ∈ U ∧ ρ x v = 0›.2]; ring
    Then a • x ∈ {u : V | u ∈ U ∧ ρ u v = 0}
      := ⟨‹a • x ∈ U›, this⟩
  By 1.34, {u : V | u ∈ U ∧ ρ u v = 0} is a subspace of V
    := (subspace_iff _).mpr ⟨‹0 ∈ {u : V | u ∈ U ∧ ρ u v = 0}›,
      ‹∀ x ∈ {u : V | u ∈ U ∧ ρ u v = 0},
        ∀ y ∈ {u : V | u ∈ U ∧ ρ u v = 0}, x + y ∈ {u : V | u ∈ U ∧ ρ u v = 0}›, this⟩

Theorem bilinear_null_snoc_basis
  Let ρ be a bilinear form on V.
  Let U ⊆ V and v ∈ V.
  Suppose U is a subspace of V.
  Suppose v ∈ U and ρ v v ≠ 0.
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is a basis of {u : V | u ∈ U ∧ ρ u v = 0}.
  Then (Fin.snoc e v) is a basis of U.
Proof
  Define H = {u : V | u ∈ U ∧ ρ u v = 0}
  We have v ∉ span e
    := by rw [‹IsBasis e {u : V | u ∈ U ∧ ρ u v = 0}›.2]; exact fun h ↦ ‹ρ v v ≠ 0› h.2
  By independent_snoc, (Fin.snoc e v) is linearly independent
    := independent_snoc ‹IsBasis e {u : V | u ∈ U ∧ ρ u v = 0}›.1 this
  We claim that ∀ j : Fin m, e j ∈ U
    Let j ∈ Fin m
    By basis_vectors_mem, e j ∈ H
      := basis_vectors_mem ‹IsBasis e {u : V | u ∈ U ∧ ρ u v = 0}› j
    Then e j ∈ U
      := this.1
  We have ∀ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ V) e v i ∈ U using Arta.Almanac.FiniteSets.snoc_forall
    := Arta.Almanac.FiniteSets.snoc_forall (P := fun x ↦ x ∈ U) this ‹v ∈ U›
  By 2.6, span (Fin.snoc e v) ⊆ U
    := (span_smallest (Fin.snoc (α := fun _ ↦ V) e v)).2.2 U ‹Subspace U› this
  We claim that ∀ j : Fin m, e j ∈ span (Fin.snoc e v)
    Let j ∈ Fin m
    By 2.6, e j ∈ span (Fin.snoc e v) using Arta.Almanac.FiniteSets.snoc_castSucc
      := by rw [← Arta.Almanac.FiniteSets.snoc_castSucc e v j]
            exact (span_smallest (Fin.snoc (α := fun _ ↦ V) e v)).2.1 j.castSucc
  By 2.6, (span (Fin.snoc e v)) is a subspace of V
    := (span_smallest (Fin.snoc (α := fun _ ↦ V) e v)).1
  By 2.6, span e ⊆ span (Fin.snoc e v)
    := (span_smallest e).2.2 (span (Fin.snoc (α := fun _ ↦ V) e v)) this
      ‹∀ j : Fin m, e j ∈ span (Fin.snoc e v)›
  By 2.6, Fin.snoc (α := fun _ ↦ V) e v (Fin.last m) ∈ span (Fin.snoc e v)
    := (span_smallest (Fin.snoc (α := fun _ ↦ V) e v)).2.1 (Fin.last m)
  We have v ∈ span (Fin.snoc e v) using Arta.Almanac.FiniteSets.snoc_last_value
    := by rw [Arta.Almanac.FiniteSets.snoc_last_value] at this; exact this
  We claim that U ⊆ span (Fin.snoc e v)
    Let u ∈ U
    Define a = ρ u v ⋅ (ρ v v)⁻¹
    We have a ⋅ ρ v v = ρ u v ⋅ (ρ v v ⋅ (ρ v v)⁻¹)
      := by ring
    We have a ⋅ ρ v v = ρ u v
      := by rw [this, ScalarField.multiplicative_inverse _ ‹ρ v v ≠ 0›]; ring
    Define w = u + (-a) • v
    We have w = u + (-a) • v
      := rfl
    By 1.34, for all c ∈ F and s ∈ U, c • s ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).2.2
    Hence (-a) • v ∈ U
      := this (-a) v ‹v ∈ U›
    By 1.34, ∀ s ∈ U, ∀ t ∈ U, s + t ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).2.1
    Hence w ∈ U
      := this u ‹u ∈ U› ((-a) • v) ‹(-a) • v ∈ U›
    We have ρ w v = ρ u v - a ⋅ ρ v v
      := by rw [‹w = u + (-a) • v›, BilinearForm.additivity_in_the_first_slot,
        BilinearForm.homogeneity_in_the_first_slot]; ring
    We have ρ w v = 0
      := by rw [this, ‹a ⋅ ρ v v = ρ u v›]; ring
    We have w ∈ span e
      := by rw [‹IsBasis e {u : V | u ∈ U ∧ ρ u v = 0}›.2]; exact ⟨‹w ∈ U›, this⟩
    We have w ∈ span (Fin.snoc e v)
      := ‹span e ⊆ span (Fin.snoc e v)› this
    By 1.34, for all c ∈ F and s ∈ span (Fin.snoc e v), c • s ∈ span (Fin.snoc e v)
      := ((subspace_iff _).mp ‹Subspace (span (Fin.snoc e v))›).2.2
    Hence a • v ∈ span (Fin.snoc e v)
      := this a v ‹v ∈ span (Fin.snoc e v)›
    By 1.34, ∀ s ∈ span (Fin.snoc e v), ∀ t ∈ span (Fin.snoc e v), s + t ∈ span (Fin.snoc e v)
      := ((subspace_iff _).mp ‹Subspace (span (Fin.snoc e v))›).2.1
    Hence w + a • v ∈ span (Fin.snoc e v)
      := this w ‹w ∈ span (Fin.snoc e v)› (a • v) ‹a • v ∈ span (Fin.snoc e v)›
    We have w + a • v = u
      := by rw [‹w = u + (-a) • v›, VectorSpace.associativity,
        ← VectorSpace.distributivity_over_scalars, show -a + a = 0 from by ring, zero_smul,
        VectorSpace.additive_identity]
    Then u ∈ span (Fin.snoc e v)
      := by rw [← this]; exact ‹w + a • v ∈ span (Fin.snoc e v)›
  We have (Fin.snoc e v) spans U using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm ‹span (Fin.snoc e v) ⊆ U› this
  Then (Fin.snoc e v) is a basis of U, as desired
    := ⟨‹LinIndep (Fin.snoc e v)›, this⟩

Theorem bilinear_transposed_form
  Let β be a bilinear form on V.
  Then ∃ γ : BilinearForm V, ∀ u w : V, γ u w = β w u.
Proof
  Then ∃ γ : BilinearForm V, ∀ u w : V, γ u w = β w u
    := ⟨⟨fun u w ↦ β w u,
      fun u v w ↦ β.additivity_in_the_second_slot w u v,
      fun a u v ↦ β.homogeneity_in_the_second_slot a v u,
      fun u v w ↦ β.additivity_in_the_first_slot v w u,
      fun a u v ↦ β.homogeneity_in_the_first_slot a v u⟩, fun _ _ ↦ rfl⟩

section FiniteDimensional

Throughout, suppose V is finite-dimensional.
Throughout, suppose V ≠ {0}.

section
open Corpus.Axler hiding Injective Surjective
open Arta.Almanac.Functions
Theorem 9.5 dim_bilinear_forms (dimension of the vector space of bilinear forms)
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then (bilinear_matrix_map e) is an isomorphism ∧
    dim (Set.univ : Set (BilinearForm V)) = dim V ^ 2.
Proof
  Define M = bilinear_matrix_map e
  We claim that ∀ A : Fin n → Fin n → F, ∃ β : BilinearForm V,
      (∀ x y : Fin n → F, β (∑ j, x j • e j) (∑ k, y k • e k) =
        ∑ k, ∑ j, A j k ⋅ x j ⋅ y k) ∧ bilinearMatrix β e = A
    Let A ∈ Fin n → Fin n → F
    Choose β ∈ BilinearForm V such that ∀ j k, β (e j) (e k) = A j k
        using bilinear_from_matrix
      := bilinear_from_matrix ‹IsBasis e Set.univ› A
    We have bilinearMatrix β e = A
      := Arta.Almanac.Functions.equal_two_variables ‹∀ j k, β (e j) (e k) = A j k›
    We claim that ∀ x y : Fin n → F, β (∑ j, x j • e j) (∑ k, y k • e k) =
        ∑ k, ∑ j, A j k ⋅ x j ⋅ y k
      Let x, y ∈ Fin n → F
      Define evaluate = fun C : Fin n → Fin n → F ↦ ∑ k, ∑ j, C j k ⋅ x j ⋅ y k
      We have (∑ k, ∑ j, β (e j) (e k) ⋅ x j ⋅ y k) = ∑ k, ∑ j, A j k ⋅ x j ⋅ y k
        := congrArg evaluate ‹bilinearMatrix β e = A›
      Then β (∑ j, x j • e j) (∑ k, y k • e k) = ∑ k, ∑ j, A j k ⋅ x j ⋅ y k
        := by rw [bilinear_double_combination β e x y]; exact this
    Take β
    Then (∀ x y : Fin n → F, β (∑ j, x j • e j) (∑ k, y k • e k) =
        ∑ k, ∑ j, A j k ⋅ x j ⋅ y k) ∧ bilinearMatrix β e = A, as desired
      := ⟨‹∀ x y : Fin n → F, β (∑ j, x j • e j) (∑ k, y k • e k) =
        ∑ k, ∑ j, A j k ⋅ x j ⋅ y k›, ‹bilinearMatrix β e = A›⟩
  Choose B ∈ (Fin n → Fin n → F) → BilinearForm V such that
      ∀ A, (∀ x y : Fin n → F, B A (∑ j, x j • e j) (∑ k, y k • e k) =
        ∑ k, ∑ j, A j k ⋅ x j ⋅ y k) ∧ bilinearMatrix (B A) e = A, and call this hB
    := Classical.axiomOfChoice this
  We claim that ∀ β : BilinearForm V, B (M β) = β
    Let β ∈ BilinearForm V
    We claim that ∀ u v : V, B (M β) u v = β u v
      Let u, v ∈ V
      By 2.28, ∃! x : Fin n → F, u = ∑ j, x j • e j
        := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› u
      Choose x ∈ Fin n → F such that u = ∑ j, x j • e j
        := Arta.Almanac.Logic.unique_exists this
      By 2.28, ∃! y : Fin n → F, v = ∑ k, y k • e k
        := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› v
      Choose y ∈ Fin n → F such that v = ∑ k, y k • e k
        := Arta.Almanac.Logic.unique_exists this
      By hB, B (M β) (∑ j, x j • e j) (∑ k, y k • e k) = ∑ k, ∑ j, M β j k ⋅ x j ⋅ y k
        := (hB (M β)).1 x y
      Then B (M β) u v = β u v
        := by rw [‹u = ∑ j, x j • e j›, ‹v = ∑ k, y k • e k›, this,
          bilinear_double_combination, bilinear_matrix_map_spec]; exact rfl
    By bilinear_ext, B (M β) = β
      := bilinear_ext this
  We have ∀ β : BilinearForm V, B (M β) = β, and call this leftInverse
    := this
  We claim that ∀ A : Fin n → Fin n → F, M (B A) = A
    Let A ∈ Fin n → Fin n → F
    By hB, M (B A) = A
      := by rw [bilinear_matrix_map_spec e (B A)]; exact (hB A).2
  We have ∀ A : Fin n → Fin n → F, M (B A) = A, and call this rightInverse
    := this
  We claim that (fun β ↦ M β) is injective
    Let β, γ ∈ BilinearForm V
    Suppose M β = M γ
    By leftInverse, β = γ
      := by rw [← leftInverse β, this, leftInverse γ]
  We claim that (fun β ↦ M β) is surjective
    Let A ∈ Fin n → Fin n → F
    Take B A
    By rightInverse, M (B A) = A, as desired
      := rightInverse A
  By 3.63, M is an isomorphism
    := (invertible_iff M).mpr ⟨‹Function.Injective (fun β ↦ M β)›, this⟩
  We have M is an isomorphism, and call this isomorphism
    := this
  Choose S ∈ LinearMap (Fin n → Fin n → F) (BilinearForm V) such that
      S ⋅ M = I (V := BilinearForm (F := F) V) ∧
      M ⋅ S = I (V := Fin n → Fin n → F)
    := isomorphism
  We have S is invertible
    := ⟨M, ‹S ⋅ M = I (V := BilinearForm (F := F) V) ∧
      M ⋅ S = I (V := Fin n → Fin n → F)›.2,
      ‹S ⋅ M = I (V := BilinearForm (F := F) V) ∧
      M ⋅ S = I (V := Fin n → Fin n → F)›.1⟩
  By 3.63, ((fun A ↦ S A) is injective) ∧ ((fun A ↦ S A) is surjective)
    := (invertible_iff S).mp this
  We have (fun A ↦ S A) is surjective, and call this onto
    := this.2
  By 3.15, null S = {0}
    := (injective_iff_null S).mp ‹Function.Injective (fun A ↦ S A) ∧ Function.Surjective (fun A ↦ S A)›.1
  We have range S = (Set.univ : Set (BilinearForm V)) using onto
    := Arta.Almanac.Sets.eq_univ_of_forall onto
  By bilinear_basis_positive, 0 < n
    := bilinear_basis_positive ‹IsBasis e Set.univ› ‹V ≠ {0}›
  By 3.40, (Set.univ : Set (Fin n → Fin n → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin n → Fin n → F)) = n ⋅ n
    := (dim_matrix ‹0 < n› ‹0 < n›).2
  We have dim (Set.univ : Set (Fin n → Fin n → F)) = n ⋅ n, and call this matrixDimension
    := this.2
  By 3.21, dim (Set.univ : Set (Fin n → Fin n → F)) = dim (null S) + dim (range S)
    := (fundamental_theorem ‹IsFiniteDimensional (Set.univ : Set (Fin n → Fin n → F)) ∧
      dim (Set.univ : Set (Fin n → Fin n → F)) = n ⋅ n›.1 S).2
  We have dim (Set.univ : Set (BilinearForm V)) = n ⋅ n using matrixDimension
    := by rw [‹null S = {0}›, dimension_zero, Nat.zero_add,
      ‹range S = (Set.univ : Set (BilinearForm V))›] at this; exact this.symm.trans matrixDimension
  By dim_eq_length, dim V = n
    := dim_eq_length ‹IsBasis e Set.univ›
  By isomorphism, (bilinear_matrix_map e) is an isomorphism ∧
      dim (Set.univ : Set (BilinearForm V)) = dim V ^ 2, as desired
    := ⟨isomorphism, by rw [this, ‹dim (Set.univ : Set (BilinearForm V)) = n ⋅ n›]; ring⟩

end

Theorem 9.6 bilinearMatrix_comp (composition of a bilinear form and an operator)
  Let β, α and ρ be bilinear forms on V.
  Let T be a linear map from V to V.
  Suppose ∀ u v : V, α u v = β u (T v) ∧ ρ u v = β (T u) v.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then bilinearMatrix α e = matrix_product (bilinearMatrix β e) (ℳ(T, e)) ∧
    bilinearMatrix ρ e = matrix_product (transpose (ℳ(T, e))) (bilinearMatrix β e).
Proof
  We claim that ∀ j k : Fin n, bilinearMatrix α e j k =
      matrix_product (bilinearMatrix β e) (ℳ(T, e)) j k
    Let j, k ∈ Fin n
    We have T (e k) = ∑ m, ℳ(T, e) m k • e m
      := matrixOf_equation T ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› k
    Then bilinearMatrix α e j k = β (e j) (T (e k))
      := (‹∀ u v : V, α u v = β u (T v) ∧ ρ u v = β (T u) v› (e j) (e k)).1
    We have bilinearMatrix α e j k = ∑ m, ℳ(T, e) m k ⋅ β (e j) (e m)
      := by rw [this, ‹T (e k) = ∑ m, ℳ(T, e) m k • e m›, bilinear_combination_right]
    We claim that ∀ m : Fin n, ℳ(T, e) m k ⋅ β (e j) (e m) =
        bilinearMatrix β e j m ⋅ ℳ(T, e) m k
      Let m ∈ Fin n
      Then ℳ(T, e) m k ⋅ β (e j) (e m) = bilinearMatrix β e j m ⋅ ℳ(T, e) m k
        := ScalarField.multiplicative_commutativity _ _
    Then bilinearMatrix α e j k = matrix_product (bilinearMatrix β e) (ℳ(T, e)) j k
      := by rw [‹bilinearMatrix α e j k = ∑ m, ℳ(T, e) m k ⋅ β (e j) (e m)›]
            exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun m _ ↦ this m)
  We have bilinearMatrix α e = matrix_product (bilinearMatrix β e) (ℳ(T, e))
    := Arta.Almanac.Functions.equal_two_variables this
  We claim that ∀ j k : Fin n, bilinearMatrix ρ e j k =
      matrix_product (transpose (ℳ(T, e))) (bilinearMatrix β e) j k
    Let j, k ∈ Fin n
    We have T (e j) = ∑ m, ℳ(T, e) m j • e m
      := matrixOf_equation T ‹IsBasis e Set.univ› ‹IsBasis e Set.univ› j
    We have bilinearMatrix ρ e j k = β (T (e j)) (e k)
      := (‹∀ u v : V, α u v = β u (T v) ∧ ρ u v = β (T u) v› (e j) (e k)).2
    Then bilinearMatrix ρ e j k = matrix_product (transpose (ℳ(T, e))) (bilinearMatrix β e) j k
      := by rw [this, ‹T (e j) = ∑ m, ℳ(T, e) m j • e m›, bilinear_combination_left]; exact rfl
  We have bilinearMatrix ρ e = matrix_product (transpose (ℳ(T, e))) (bilinearMatrix β e)
    := Arta.Almanac.Functions.equal_two_variables this
  Then bilinearMatrix α e = matrix_product (bilinearMatrix β e) (ℳ(T, e)) ∧
      bilinearMatrix ρ e = matrix_product (transpose (ℳ(T, e))) (bilinearMatrix β e), as desired
    := ⟨‹bilinearMatrix α e = matrix_product (bilinearMatrix β e) (ℳ(T, e))›, this⟩

Theorem 9.7 bilinearMatrix_change_basis (change-of-basis formula)
  Let β be a bilinear form on V.
  Let n ∈ ℕ and e, f : Fin n → V.
  Suppose e is a basis of V and f is a basis of V.
  Then bilinearMatrix β e = matrix_product
    (matrix_product (transpose (matrixOf I e f)) (bilinearMatrix β f))
    (matrixOf I e f).
Proof
  By 3.4, ∃! T : LinearMap V V, ∀ k, T (f k) = e k
    := linear_map_lemma (w := e) ‹IsBasis f Set.univ›
  Choose T ∈ LinearMap V V such that ∀ k, T (f k) = e k
    := Arta.Almanac.Logic.unique_exists this
  Define C = matrixOf I e f
  We claim that ∀ k, T (f k) = ∑ j, C j k • f j
    Let k ∈ Fin n
    We have I (e k) = ∑ j, C j k • f j using matrixOf_equation
      := matrixOf_equation I ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› k
    Then T (f k) = ∑ j, C j k • f j
      := by rw [map_id_spec] at this; rw [‹∀ k, T (f k) = e k›]; exact this
  We have ℳ(T, f) = C using matrixOf_characterization
    := (matrixOf_characterization ‹IsBasis f Set.univ› ‹IsBasis f Set.univ› this).symm
  Choose α ∈ BilinearForm V such that ∃ δ : BilinearForm V,
      ∀ u v : V, α u v = β u (T v) ∧ δ u v = β (T u) v using bilinear_compositions
    := bilinear_compositions β T
  Choose δ ∈ BilinearForm V such that
      ∀ u v : V, α u v = β u (T v) ∧ δ u v = β (T u) v
    := ‹∃ δ : BilinearForm V, ∀ u v : V, α u v = β u (T v) ∧ δ u v = β (T u) v›
  By 9.6, bilinearMatrix α f = matrix_product (bilinearMatrix β f) (ℳ(T, f))
    := (bilinearMatrix_comp ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹∀ u v : V, α u v = β u (T v) ∧ δ u v = β (T u) v› ‹IsBasis f Set.univ›).1
  Choose σ ∈ BilinearForm V such that ∃ ρ : BilinearForm V,
      ∀ u v : V, σ u v = α u (T v) ∧ ρ u v = α (T u) v using bilinear_compositions
    := bilinear_compositions α T
  Choose ρ ∈ BilinearForm V such that
      ∀ u v : V, σ u v = α u (T v) ∧ ρ u v = α (T u) v
    := ‹∃ ρ : BilinearForm V, ∀ u v : V, σ u v = α u (T v) ∧ ρ u v = α (T u) v›
  By 9.6, bilinearMatrix ρ f = matrix_product (transpose (ℳ(T, f))) (bilinearMatrix α f)
    := (bilinearMatrix_comp ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹∀ u v : V, σ u v = α u (T v) ∧ ρ u v = α (T u) v› ‹IsBasis f Set.univ›).2
  We claim that ∀ j k : Fin n, bilinearMatrix β e j k = bilinearMatrix ρ f j k
    Let j, k ∈ Fin n
    Then bilinearMatrix β e j k = bilinearMatrix ρ f j k
      := by rw [bilinearMatrix, bilinearMatrix,
        (‹∀ u v : V, σ u v = α u (T v) ∧ ρ u v = α (T u) v› (f j) (f k)).2,
        (‹∀ u v : V, α u v = β u (T v) ∧ δ u v = β (T u) v› (T (f j)) (f k)).1,
        ‹∀ k, T (f k) = e k›, ‹∀ k, T (f k) = e k›]
  We have bilinearMatrix β e = bilinearMatrix ρ f
    := Arta.Almanac.Functions.equal_two_variables this
  Then bilinearMatrix β e = matrix_product
      (matrix_product (transpose (matrixOf I e f)) (bilinearMatrix β f))
      (matrixOf I e f), as desired using matrix_product_associativity
    := by rw [this, ‹bilinearMatrix ρ f = matrix_product (transpose (ℳ(T, f))) (bilinearMatrix α f)›,
      ‹bilinearMatrix α f = matrix_product (bilinearMatrix β f) (ℳ(T, f))›,
      ‹ℳ(T, f) = C›, ← matrix_product_associativity]


Definition 9.9 IsSymmetricBilinear (symmetric bilinear form)
  Let ρ be a bilinear form on V.
  ρ is a symmetric bilinear form iff ∀ u w : V, ρ u w = ρ w u.

Definition symmetric_bilinear_forms (9.9 set of symmetric bilinear forms)
  Define symmetric_bilinear_forms = {ρ : BilinearForm V | ρ is a symmetric bilinear form}.

Definition 9.11 IsSymmetricMatrix (symmetric matrix)
  Let n ∈ ℕ and A : Fin n → Fin n → F.
  A is a symmetric matrix iff A = transpose A.

Theorem bilinear_nonzero_diagonal
  Let ρ be a bilinear form on V.
  Suppose ρ is a symmetric bilinear form.
  Let U ⊆ V.
  Suppose U is a subspace of V.
  Suppose ¬ (∀ u ∈ U, ∀ w ∈ U, ρ u w = 0).
  Then ∃ v ∈ U, ρ v v ≠ 0.
Proof
  Suppose for a contradiction that ¬ (∃ v ∈ U, ρ v v ≠ 0)
  We claim that ∀ v ∈ U, ρ v v = 0
    Let v ∈ U
    Suppose for a contradiction that ρ v v ≠ 0
    Then ∃ v ∈ U, ρ v v ≠ 0, a contradiction
      := ⟨v, ‹v ∈ U›, this⟩
  We claim that ∀ u ∈ U, ∀ w ∈ U, ρ u w = 0
    Let u, w ∈ U
    By 1.34, ∀ s ∈ U, ∀ t ∈ U, s + t ∈ U
      := ((subspace_iff U).mp ‹Subspace U›).2.1
    Hence u + w ∈ U
      := this u ‹u ∈ U› w ‹w ∈ U›
    We have ρ (u + w) (u + w) = 0
      := ‹∀ v ∈ U, ρ v v = 0› (u + w) this
    We have ρ (u + w) (u + w) = ρ u w + ρ u w
      := by rw [BilinearForm.additivity_in_the_first_slot, BilinearForm.additivity_in_the_second_slot,
        BilinearForm.additivity_in_the_second_slot, ‹∀ v ∈ U, ρ v v = 0› u ‹u ∈ U›,
        ‹∀ v ∈ U, ρ v v = 0› w ‹w ∈ U›, ‹IsSymmetricBilinear ρ› w u]; ring
    We have ρ u w + ρ u w = 0
      := this.symm.trans ‹ρ (u + w) (u + w) = 0›
    We have ρ u w = -ρ u w using add_eq_neg
      := (add_eq_neg _ _).mp this
    Then ρ u w = 0 using equal_negative_iff_zero
      := (equal_negative_iff_zero _).mp this
  This is a contradiction

Theorem bilinear_snoc_diagonal
  Let ρ be a bilinear form on V.
  Suppose ρ is a symmetric bilinear form.
  Let m ∈ ℕ and e : Fin m → V and v ∈ V.
  Suppose (bilinearMatrix ρ e) is diagonal.
  Suppose ∀ j, ρ (e j) v = 0.
  Then (bilinearMatrix ρ (Fin.snoc e v)) is diagonal.
Proof
  Let i, k ∈ Fin (m + 1)
  Suppose i ≠ k
  We consider the cases i.val = m and i.val < m
    := by omega
  Case i.val = m
    We have i = Fin.last m
      := Fin.ext ‹i.val = m›
    We have k.val < m
      := by omega
    Choose j ∈ Fin m such that j.val = k.val
      := ⟨⟨k.val, this⟩, rfl⟩
    We have k = j.castSucc
      := Fin.ext ‹j.val = k.val›.symm
    Then bilinearMatrix ρ (Fin.snoc e v) i k = 0 using Arta.Almanac.FiniteSets.snoc_castSucc and
        Arta.Almanac.FiniteSets.snoc_last_value
      := by rw [bilinearMatrix, ‹i = Fin.last m›, ‹k = j.castSucc›,
        Arta.Almanac.FiniteSets.snoc_last_value, Arta.Almanac.FiniteSets.snoc_castSucc,
        ‹IsSymmetricBilinear ρ› v (e j)]; exact ‹∀ j, ρ (e j) v = 0› j
  Case i.val < m
    Choose j ∈ Fin m such that j.val = i.val
      := ⟨⟨i.val, ‹i.val < m›⟩, rfl⟩
    We have i = j.castSucc
      := Fin.ext ‹j.val = i.val›.symm
    We consider the cases k.val = m and k.val < m
      := by omega
    Case k.val = m
      We have k = Fin.last m
        := Fin.ext ‹k.val = m›
      Then bilinearMatrix ρ (Fin.snoc e v) i k = 0 using Arta.Almanac.FiniteSets.snoc_castSucc and
          Arta.Almanac.FiniteSets.snoc_last_value
        := by rw [bilinearMatrix, ‹i = j.castSucc›, ‹k = Fin.last m›,
          Arta.Almanac.FiniteSets.snoc_last_value, Arta.Almanac.FiniteSets.snoc_castSucc]
              exact ‹∀ j, ρ (e j) v = 0› j
    Case k.val < m
      Choose l ∈ Fin m such that l.val = k.val
        := ⟨⟨k.val, ‹k.val < m›⟩, rfl⟩
      We have k = l.castSucc
        := Fin.ext ‹l.val = k.val›.symm
      We have j ≠ l
        := by omega
      Then bilinearMatrix ρ (Fin.snoc e v) i k = 0 using Arta.Almanac.FiniteSets.snoc_castSucc
        := by rw [bilinearMatrix, ‹i = j.castSucc›, ‹k = l.castSucc›,
          Arta.Almanac.FiniteSets.snoc_castSucc, Arta.Almanac.FiniteSets.snoc_castSucc]
              exact ‹diagonal_matrix (bilinearMatrix ρ e)› j l ‹j ≠ l›

Theorem bilinear_symmetric_diagonal_basis
  Let ρ be a bilinear form on V.
  Suppose ρ is a symmetric bilinear form.
  Let n ∈ ℕ.
  Then ∀ U : Set V, U is a subspace of V → dim U = n →
    ∃ m : ℕ, ∃ e : Fin m → V, (e is a basis of U) ∧ (bilinearMatrix ρ e) is diagonal.
Proof
  We use strong induction on n
  Let U ∈ Set V
  Suppose U is a subspace of V
  Suppose dim U = n
  By 2.25, U is finite-dimensional
    := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace U›
  We consider the cases of ∀ u ∈ U, ∀ w ∈ U, ρ u w = 0
  Case ∀ u ∈ U, ∀ w ∈ U, ρ u w = 0
    Choose e ∈ Fin n → V such that e is a basis of U using basis_at_dimension
      := by rw [← ‹dim U = n›]; exact basis_at_dimension ‹IsFiniteDimensional U›
    We claim that (bilinearMatrix ρ e) is diagonal
      Let j, k ∈ Fin n
      Suppose j ≠ k
      By basis_vectors_mem, e j ∈ U
        := basis_vectors_mem ‹IsBasis e U› j
      By basis_vectors_mem, e k ∈ U
        := basis_vectors_mem ‹IsBasis e U› k
      Then bilinearMatrix ρ e j k = 0
        := ‹∀ u ∈ U, ∀ w ∈ U, ρ u w = 0› (e j) ‹e j ∈ U› (e k) this
    Then ∃ m : ℕ, ∃ e : Fin m → V, (e is a basis of U) ∧ (bilinearMatrix ρ e) is diagonal, as desired
      := ⟨n, e, ‹IsBasis e U›, this⟩
  Case ¬ (∀ u ∈ U, ∀ w ∈ U, ρ u w = 0)
    Choose v ∈ U such that ρ v v ≠ 0 using bilinear_nonzero_diagonal
      := bilinear_nonzero_diagonal ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsSymmetricBilinear ρ› ‹Subspace U› ‹¬ (∀ u ∈ U, ∀ w ∈ U, ρ u w = 0)›
    Define H = {u : V | u ∈ U ∧ ρ u v = 0}
    By bilinear_null_subspace, H is a subspace of V
      := bilinear_null_subspace ρ v ‹Subspace U›
    By 2.25, H is finite-dimensional
      := subspace_finite_dimensional ‹IsFiniteDimensional V› ‹Subspace H›
    Choose h ∈ Fin (dim H) → V such that h is a basis of H using basis_at_dimension
      := basis_at_dimension ‹IsFiniteDimensional H›
    By bilinear_null_snoc_basis, (Fin.snoc h v) is a basis of U
      := bilinear_null_snoc_basis ‹Subspace U› ‹v ∈ U ∧ ρ v v ≠ 0›.1 ‹v ∈ U ∧ ρ v v ≠ 0›.2 ‹IsBasis h H›
    By dim_eq_length, dim U = dim H + 1
      := dim_eq_length this
    We have dim H = n - 1 ∧ dim H < n
      := by omega
    By the induction hypothesis, ∃ m : ℕ, ∃ e : Fin m → V,
        (e is a basis of H) ∧ (bilinearMatrix ρ e) is diagonal
      := ih (dim H) this.2 H ‹Subspace H› rfl
    Choose m ∈ ℕ such that ∃ e : Fin m → V, (e is a basis of H) ∧ (bilinearMatrix ρ e) is diagonal
      := this
    Choose e ∈ Fin m → V such that (e is a basis of H) ∧ (bilinearMatrix ρ e) is diagonal
      := ‹∃ e : Fin m → V, IsBasis e H ∧ diagonal_matrix (bilinearMatrix ρ e)›
    By bilinear_null_snoc_basis, (Fin.snoc e v) is a basis of U
      := bilinear_null_snoc_basis ‹Subspace U› ‹v ∈ U ∧ ρ v v ≠ 0›.1 ‹v ∈ U ∧ ρ v v ≠ 0›.2
        ‹IsBasis e H ∧ diagonal_matrix (bilinearMatrix ρ e)›.1
    We claim that ∀ j : Fin m, ρ (e j) v = 0
      Let j ∈ Fin m
      By basis_vectors_mem, e j ∈ H
        := basis_vectors_mem ‹IsBasis e H ∧ diagonal_matrix (bilinearMatrix ρ e)›.1 j
      Then ρ (e j) v = 0
        := this.2
    By bilinear_snoc_diagonal, (bilinearMatrix ρ (Fin.snoc e v)) is diagonal
      := bilinear_snoc_diagonal ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹IsSymmetricBilinear ρ› ‹IsBasis e H ∧ diagonal_matrix (bilinearMatrix ρ e)›.2 this
    Then ∃ m : ℕ, ∃ e : Fin m → V, (e is a basis of U) ∧ (bilinearMatrix ρ e) is diagonal, as desired
      := ⟨m + 1, Fin.snoc e v, ‹IsBasis (Fin.snoc e v) U›, this⟩

Theorem bilinear_symmetric_of_matrix
  Let ρ be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Suppose (bilinearMatrix ρ e) is a symmetric matrix.
  Then ρ is a symmetric bilinear form.
Proof
  Choose γ ∈ BilinearForm V such that ∀ u w : V, γ u w = ρ w u using bilinear_transposed_form
    := bilinear_transposed_form ρ
  We claim that ∀ j k : Fin n, bilinearMatrix γ e j k = transpose (bilinearMatrix ρ e) j k
    Let j, k ∈ Fin n
    Then bilinearMatrix γ e j k = transpose (bilinearMatrix ρ e) j k
      := ‹∀ u w : V, γ u w = ρ w u› (e j) (e k)
  We have bilinearMatrix γ e = transpose (bilinearMatrix ρ e)
    := Arta.Almanac.Functions.equal_two_variables this
  We have bilinearMatrix ρ e = bilinearMatrix γ e
    := ‹IsSymmetricMatrix (bilinearMatrix ρ e)›.trans this.symm
  By bilinear_matrix_determines, ρ = γ
    := bilinear_matrix_determines ‹IsBasis e Set.univ› this
  Let u, w ∈ V
  Then ρ u w = ρ w u, as desired
    := by rw [← ‹∀ u w : V, γ u w = ρ w u› u w, ‹ρ = γ›]

Theorem 9.12 symmetric_bilinear_diagonalizable (symmetric bilinear forms are diagonalizable)
  Let ρ be a bilinear form on V.
  Then the following are equivalent:
    (a) ρ is a symmetric bilinear form;
    (b) ∀ n : ℕ, ∀ e : Fin n → V, (e is a basis of V) →
      (bilinearMatrix ρ e) is a symmetric matrix;
    (c) ∃ n : ℕ, ∃ e : Fin n → V, e is a basis of V ∧
      (bilinearMatrix ρ e) is a symmetric matrix;
    (d) ∃ n : ℕ, ∃ e : Fin n → V, e is a basis of V ∧
      (bilinearMatrix ρ e) is diagonal.
Proof that (a) implies (b)
  Suppose ρ is a symmetric bilinear form
  Let n ∈ ℕ
  Let e ∈ Fin n → V
  Suppose e is a basis of V
  We claim that ∀ j k : Fin n, bilinearMatrix ρ e j k = transpose (bilinearMatrix ρ e) j k
    Let j, k ∈ Fin n
    Then bilinearMatrix ρ e j k = transpose (bilinearMatrix ρ e) j k
      := ‹IsSymmetricBilinear ρ› (e j) (e k)
  Then (bilinearMatrix ρ e) is a symmetric matrix, as desired
    := Arta.Almanac.Functions.equal_two_variables this
Proof that (b) implies (c)
  Suppose ∀ n : ℕ, ∀ e : Fin n → V, e is a basis of V → (bilinearMatrix ρ e) is a symmetric matrix
  Choose e ∈ Fin (dim V) → V such that e is a basis of V
      using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional V›
  We have (bilinearMatrix ρ e) is a symmetric matrix
    := ‹∀ n : ℕ, ∀ e : Fin n → V, IsBasis e Set.univ → IsSymmetricMatrix (bilinearMatrix ρ e)›
      _ e ‹IsBasis e Set.univ›
  Then ∃ n : ℕ, ∃ e : Fin n → V, e is a basis of V ∧ (bilinearMatrix ρ e) is a symmetric matrix, as desired
    := ⟨dim V, e, ‹IsBasis e Set.univ›, this⟩
Proof that (c) implies (d)
  Suppose ∃ n : ℕ, ∃ e : Fin n → V, e is a basis of V ∧ (bilinearMatrix ρ e) is a symmetric matrix
  Choose n ∈ ℕ such that ∃ e : Fin n → V, e is a basis of V ∧ (bilinearMatrix ρ e) is a symmetric matrix
    := this
  Choose e ∈ Fin n → V such that e is a basis of V ∧ (bilinearMatrix ρ e) is a symmetric matrix
    := ‹∃ e : Fin n → V, IsBasis e Set.univ ∧ IsSymmetricMatrix (bilinearMatrix ρ e)›
  By bilinear_symmetric_of_matrix, ρ is a symmetric bilinear form
    := bilinear_symmetric_of_matrix ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsBasis e Set.univ ∧ IsSymmetricMatrix (bilinearMatrix ρ e)›.1
      ‹IsBasis e Set.univ ∧ IsSymmetricMatrix (bilinearMatrix ρ e)›.2
  By 1.34, V is a subspace of V
    := (subspace_iff _).mpr ⟨True.intro, fun _ _ _ _ ↦ True.intro, fun _ _ _ ↦ True.intro⟩
  By bilinear_symmetric_diagonal_basis, ∃ n : ℕ, ∃ e : Fin n → V,
      e is a basis of V ∧ (bilinearMatrix ρ e) is diagonal, as desired
    := bilinear_symmetric_diagonal_basis ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsSymmetricBilinear ρ› (dim V) Set.univ this rfl
Proof that (d) implies (a)
  Suppose ∃ n : ℕ, ∃ e : Fin n → V, e is a basis of V ∧ (bilinearMatrix ρ e) is diagonal
  Choose n ∈ ℕ such that ∃ e : Fin n → V, e is a basis of V ∧ (bilinearMatrix ρ e) is diagonal
    := this
  Choose e ∈ Fin n → V such that e is a basis of V ∧ (bilinearMatrix ρ e) is diagonal
    := ‹∃ e : Fin n → V, IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›
  We claim that ∀ j k : Fin n, bilinearMatrix ρ e j k = transpose (bilinearMatrix ρ e) j k
    Let j, k ∈ Fin n
    We consider the cases j = k and j ≠ k
      := Classical.em (j = k)
    Case j = k
      Then bilinearMatrix ρ e j k = transpose (bilinearMatrix ρ e) j k
        := by rw [‹j = k›]; exact rfl
    Case j ≠ k
      We have bilinearMatrix ρ e j k = 0
        := ‹IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›.2 j k ‹j ≠ k›
      We have bilinearMatrix ρ e k j = 0
        := ‹IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›.2 k j ‹j ≠ k›.symm
      Then bilinearMatrix ρ e j k = transpose (bilinearMatrix ρ e) j k
        := ‹bilinearMatrix ρ e j k = 0›.trans this.symm
  We have (bilinearMatrix ρ e) is a symmetric matrix
    := Arta.Almanac.Functions.equal_two_variables this
  By bilinear_symmetric_of_matrix, ρ is a symmetric bilinear form, as desired
    := bilinear_symmetric_of_matrix ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›.1 this


end FiniteDimensional

section
open Corpus.Axler hiding Injective Surjective
open Arta.Almanac.Functions
Theorem 9.13 symmetric_bilinear_orthonormal_diagonal (diagonalization by an orthonormal basis)
  Let W be an inner product space over ℝ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let ρ be a bilinear form on W.
  Suppose ρ is a symmetric bilinear form.
  Then ∃ n : ℕ, ∃ e : Fin n → W, IsOrthonormalBasis (F := ℝ) W e ∧
    (bilinearMatrix ρ e) is diagonal.
Proof
  Choose n ∈ ℕ such that ∃ f : Fin n → W, IsOrthonormalBasis (F := ℝ) W f using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional W›
  Choose f ∈ Fin n → W such that IsOrthonormalBasis (F := ℝ) W f
    := ‹∃ f : Fin n → W, IsOrthonormalBasis (F := ℝ) Set.univ f›
  Define B = bilinearMatrix ρ f
  By 9.12, B is a symmetric matrix
    := (symmetric_bilinear_diagonalizable ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ρ).1.mp ‹IsSymmetricBilinear ρ› n f ‹IsOrthonormalBasis Set.univ f›.2
  Define columns = fun k : Fin n ↦ ∑ j, B j k • f j
  By 3.4, ∃! T : LinearMap (F := ℝ) W W, ∀ k, T (f k) = columns k
    := linear_map_lemma (w := columns) ‹IsOrthonormalBasis Set.univ f›.2
  Choose T ∈ LinearMap (F := ℝ) W W such that ∀ k, T (f k) = columns k
    := Arta.Almanac.Logic.unique_exists this
  We have ℳ(T, f) = B using matrixOf_characterization
    := (matrixOf_characterization ‹IsOrthonormalBasis Set.univ f›.2 ‹IsOrthonormalBasis Set.univ f›.2
      ‹∀ k, T (f k) = columns k›).symm
  By 7.9, ℳ(adjoint T, f) = conjTranspose (ℳ(T, f))
    := matrix_adjoint ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› T
      ‹IsOrthonormalBasis Set.univ f› ‹IsOrthonormalBasis Set.univ f›
  We have conjTranspose B = transpose B
    := rfl
  We have ℳ(T, f) = ℳ(adjoint T, f)
    := by rw [‹ℳ(adjoint T, f) = conjTranspose (ℳ(T, f))›, ‹ℳ(T, f) = B›,
      ‹conjTranspose B = transpose B›]; exact ‹IsSymmetricMatrix B›
  By 3.71, (matrix_map (F := ℝ) f f) is an isomorphism
    := matrix_isomorphism ‹IsOrthonormalBasis Set.univ f›.2 ‹IsOrthonormalBasis Set.univ f›.2
  By 3.63, (fun S : LinearMap (F := ℝ) W W ↦ matrix_map f f S) is injective
    := ((invertible_iff (matrix_map f f)).mp this).1
  We have matrix_map f f T = matrix_map f f (adjoint T)
    := by rw [matrix_map_spec f f T, matrix_map_spec f f (adjoint T)]; exact ‹ℳ(T, f) = ℳ(adjoint T, f)›
  We have T is self-adjoint
    := ‹Function.Injective (fun S : LinearMap (F := ℝ) W W ↦ matrix_map f f S)› this
  Choose m ∈ ℕ such that ∃ e : Fin m → W,
      IsOrthonormalBasis (F := ℝ) W e ∧ (ℳ(T, e)) is diagonal using 7.29
    := (real_spectral ‹IsFiniteDimensional W› ‹W ≠ {0}› T).1.mp
      ‹IsSelfAdjoint T›
  Choose e ∈ Fin m → W such that IsOrthonormalBasis (F := ℝ) W e ∧ (ℳ(T, e)) is diagonal
    := ‹∃ e : Fin m → W, IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (ℳ(T, e))›
  By 2.34, m = n
    := basis_length_eq ‹IsFiniteDimensional W›
      ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2 ‹IsOrthonormalBasis Set.univ f›.2
  Substituting n for m
  Define C = matrixOf (I (V := W)) e f
  By 3.84, ℳ(T, e) = matrix_product (matrix_product (matrixInverse C) B) C
    := by rw [← ‹ℳ(T, f) = B›]
          exact change_of_basis T ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2
            ‹IsOrthonormalBasis Set.univ f›.2
  We have (matrix_product (matrix_product (matrixInverse C) B) C) is diagonal
    := by rw [← ‹ℳ(T, e) = matrix_product (matrix_product (matrixInverse C) B) C›]
          exact ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.2
  We claim that (I (F := ℝ) (V := W)) is an isometry
    Let v ∈ W
    Then ‖I v‖ = ‖v‖
      := by rw [map_id_spec]
  By 7.49, (I (F := ℝ) (V := W)) is an isometry ↔ C is a unitary matrix
    := (isometry_characterizations
      ‹IsFiniteDimensional W› ‹W ≠ {0}›
      ‹IsFiniteDimensional W› ‹W ≠ {0}› I
      ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1 ‹IsOrthonormalBasis Set.univ f›).iff
      (i := 0) (j := 4) (show 0 < 5 from by omega) (show 4 < 5 from by omega)
  Hence C is a unitary matrix
    := this.mp ‹IsIsometry (I (F := ℝ) (V := W))›
  By 7.57, C is a unitary matrix ↔ (matrix_product (conjTranspose C) C = identity_matrix (F := ℝ) n ∧
      matrix_product C (conjTranspose C) = identity_matrix (F := ℝ) n)
    := (unitaryMatrix_characterizations C).iff
      (i := 0) (j := 3) (show 0 < 4 from by omega) (show 3 < 4 from by omega)
  Hence matrix_product (conjTranspose C) C = identity_matrix (F := ℝ) n ∧
      matrix_product C (conjTranspose C) = identity_matrix (F := ℝ) n
    := this.mp ‹IsUnitaryMatrix C›
  We have conjTranspose C = transpose C
    := rfl
  We have matrix_product C (transpose C) = identity_matrix (F := ℝ) n ∧
      matrix_product (transpose C) C = identity_matrix (F := ℝ) n
    := by rw [← ‹conjTranspose C = transpose C›]; exact
          ⟨‹matrix_product (conjTranspose C) C = identity_matrix (F := ℝ) n ∧
            matrix_product C (conjTranspose C) = identity_matrix (F := ℝ) n›.2,
           ‹matrix_product (conjTranspose C) C = identity_matrix (F := ℝ) n ∧
            matrix_product C (conjTranspose C) = identity_matrix (F := ℝ) n›.1⟩
  By 3.82, C is an invertible matrix
    := (matrixOf_id_inverse ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2
      ‹IsOrthonormalBasis Set.univ f›.2).1
  We claim that ¬ (C is an invertible matrix) → transpose C = 0
    Suppose ¬ (C is an invertible matrix)
    Then transpose C = 0
      := (‹¬ IsInvertibleMatrix C› ‹IsInvertibleMatrix C›).elim
  We have transpose C = matrixInverse C
    := matrixInverse_unique (F := ℝ) C (transpose C) ⟨fun _ ↦
      ‹matrix_product C (transpose C) = identity_matrix (F := ℝ) n ∧ matrix_product (transpose C) C = identity_matrix (F := ℝ) n›, this⟩
  By 9.7, bilinearMatrix ρ e = matrix_product (matrix_product (transpose C) B) C
    := bilinearMatrix_change_basis ‹IsFiniteDimensional W› ‹W ≠ {0}› ρ
      ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1.2 ‹IsOrthonormalBasis Set.univ f›.2
  We have (bilinearMatrix ρ e) is diagonal
    := by rw [this, ‹transpose C = matrixInverse C›]
          exact ‹diagonal_matrix (matrix_product (matrix_product (matrixInverse C) B) C)›
  Then ∃ n : ℕ, ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℝ) W e ∧ (bilinearMatrix ρ e) is diagonal, as desired
    := ⟨n, e, ‹IsOrthonormalBasis Set.univ e ∧ diagonal_matrix (ℳ(T, e))›.1, this⟩

end


Definition 9.14 IsAlternatingBilinear (alternating bilinear form)
  Let α be a bilinear form on V.
  α is an alternating bilinear form iff ∀ v : V, α v v = 0.

Definition alternating_bilinear_forms (9.14 set of alternating bilinear forms)
  Define alternating_bilinear_forms = {α : BilinearForm V | α is an alternating bilinear form}.

Theorem 9.16 alternating_bilinear_iff (characterization of alternating bilinear forms)
  Let α be a bilinear form on V.
  Then (α is an alternating bilinear form) ↔ ∀ u w : V, α u w = -α w u.
Proof
  First suppose α is an alternating bilinear form
    Let u, w ∈ V
    We have 0 = α (u + w) (u + w)
      := (‹IsAlternatingBilinear α› (u + w)).symm
    We have α (u + w) (u + w) = α u u + α u w + α w u + α w w
      := by rw [BilinearForm.additivity_in_the_first_slot,
        BilinearForm.additivity_in_the_second_slot, BilinearForm.additivity_in_the_second_slot]; ring
    We have α u u + α u w + α w u + α w w = α u w + α w u
      := by rw [‹IsAlternatingBilinear α› u, ‹IsAlternatingBilinear α› w]; ring
    Hence α u w + α w u = 0
      := by rw [‹0 = α (u + w) (u + w)›,
        ‹α (u + w) (u + w) = α u u + α u w + α w u + α w w›, this]
    Then α u w = -α w u, as desired
      := (Arta.Almanac.FiniteSums.add_eq_neg (α u w) (α w u)).mp this
  Conversely, suppose ∀ u w : V, α u w = -α w u
    Let v ∈ V
    We have α v v = -α v v
      := ‹∀ u w : V, α u w = -α w u› v v
    Hence α v v = 0, as desired using equal_negative_iff_zero
      := (equal_negative_iff_zero (α v v)).mp this

Theorem symmetric_bilinear_subspace
  (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V).
Proof
  We claim that (0 : BilinearForm V) ∈ symmetric_bilinear_forms
    Let u, w ∈ V
    Then (0 : BilinearForm V) u w = (0 : BilinearForm V) w u
      := by rw [bilinear_zero_apply, bilinear_zero_apply]
  We claim that (∀ β ∈ symmetric_bilinear_forms (V := V),
      ∀ γ ∈ symmetric_bilinear_forms, β + γ ∈ symmetric_bilinear_forms)
    Let β, γ ∈ symmetric_bilinear_forms (V := V)
    Let u, w ∈ V
    Then (β + γ) u w = (β + γ) w u
      := by rw [bilinear_add_apply, bilinear_add_apply,
        ‹β ∈ symmetric_bilinear_forms› u w, ‹γ ∈ symmetric_bilinear_forms› u w]
  We claim that (∀ a : F, ∀ β ∈ symmetric_bilinear_forms (V := V),
      a • β ∈ symmetric_bilinear_forms)
    Let a ∈ F
    Let β ∈ symmetric_bilinear_forms (V := V)
    Let u, w ∈ V
    Then (a • β) u w = (a • β) w u
      := by rw [bilinear_smul_apply, bilinear_smul_apply, ‹β ∈ symmetric_bilinear_forms› u w]
  By 1.34, (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V)
    := (subspace_iff _).mpr ⟨‹0 ∈ symmetric_bilinear_forms›,
      ‹∀ β ∈ symmetric_bilinear_forms,
        ∀ γ ∈ symmetric_bilinear_forms, β + γ ∈ symmetric_bilinear_forms›, this⟩

Theorem alternating_bilinear_subspace
  (alternating_bilinear_forms (V := V)) is a subspace of (BilinearForm V).
Proof
  We claim that (0 : BilinearForm V) ∈ alternating_bilinear_forms
    Let v ∈ V
    Then (0 : BilinearForm V) v v = 0
      := bilinear_zero_apply v v
  We claim that (∀ β ∈ alternating_bilinear_forms (V := V),
      ∀ γ ∈ alternating_bilinear_forms, β + γ ∈ alternating_bilinear_forms)
    Let β, γ ∈ alternating_bilinear_forms (V := V)
    Let v ∈ V
    Then (β + γ) v v = 0
      := by rw [bilinear_add_apply, ‹β ∈ alternating_bilinear_forms› v,
        ‹γ ∈ alternating_bilinear_forms› v]; ring
  We claim that (∀ a : F, ∀ β ∈ alternating_bilinear_forms (V := V),
      a • β ∈ alternating_bilinear_forms)
    Let a ∈ F
    Let β ∈ alternating_bilinear_forms (V := V)
    Let v ∈ V
    Then (a • β) v v = 0
      := by rw [bilinear_smul_apply, ‹β ∈ alternating_bilinear_forms› v]; ring
  By 1.34, (alternating_bilinear_forms (V := V)) is a subspace of (BilinearForm V)
    := (subspace_iff _).mpr ⟨‹0 ∈ alternating_bilinear_forms›,
      ‹∀ β ∈ alternating_bilinear_forms,
        ∀ γ ∈ alternating_bilinear_forms, β + γ ∈ alternating_bilinear_forms›, this⟩

Theorem bilinear_sym_alt_decomposition
  Let β be a bilinear form on V.
  Then ∃ ρ α : BilinearForm V,
    (ρ is a symmetric bilinear form) ∧ (α is an alternating bilinear form) ∧ β = ρ + α.
Proof
  Choose γ ∈ BilinearForm V such that ∀ u w : V, γ u w = β w u using bilinear_transposed_form
    := bilinear_transposed_form β
  Define ρ = (1 / 2 : F) • (β + γ)
  Define α = (1 / 2 : F) • (β + (-1 : F) • γ)
  We claim that ρ is a symmetric bilinear form
    Let u, w ∈ V
    Then ρ u w = ρ w u
      := by simp only [ρ, bilinear_smul_apply, bilinear_add_apply, ‹∀ u w : V, γ u w = β w u›]; ring
  We claim that α is an alternating bilinear form
    Let v ∈ V
    Then α v v = 0
      := by simp only [α, bilinear_smul_apply, bilinear_add_apply, ‹∀ u w : V, γ u w = β w u›]; ring
  We claim that ∀ u w : V, β u w = (ρ + α) u w
    Let u, w ∈ V
    Then β u w = (ρ + α) u w
      := by simp only [ρ, α, bilinear_add_apply, bilinear_smul_apply]; ring
  By bilinear_ext, β = ρ + α
    := bilinear_ext this
  Then ∃ ρ α : BilinearForm V,
      (ρ is a symmetric bilinear form) ∧ (α is an alternating bilinear form) ∧ β = ρ + α
    := ⟨ρ, α, ‹IsSymmetricBilinear ρ›, ‹IsAlternatingBilinear α›, this⟩

Theorem bilinear_sym_alt_zero
  Let β be a bilinear form on V.
  Suppose β is a symmetric bilinear form and β is an alternating bilinear form.
  Then β = 0.
Proof
  We claim that ∀ u w : V, β u w = (0 : BilinearForm V) u w
    Let u, w ∈ V
    By 9.16, β u w = -β w u
      := (alternating_bilinear_iff β).mp ‹IsAlternatingBilinear β› u w
    We have β u w = -β u w
      := by rw [‹IsSymmetricBilinear β› w u] at this; exact this
    We have β u w = 0 using equal_negative_iff_zero
      := (equal_negative_iff_zero _).mp this
    Then β u w = (0 : BilinearForm V) u w
      := by rw [bilinear_zero_apply u w]; exact this
  By bilinear_ext, β = 0, as desired
    := bilinear_ext this

Theorem 9.17 bilinear_sym_alt (bilinear forms are the direct sum of symmetric and alternating forms)
  (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V) ∧
    (alternating_bilinear_forms (V := V)) is a subspace of (BilinearForm V) ∧
    sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms] =
      (Set.univ : Set (BilinearForm V)) ∧
    (![symmetric_bilinear_forms, alternating_bilinear_forms (V := V)] is a direct sum).
Proof
  By symmetric_bilinear_subspace, (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V)
    := symmetric_bilinear_subspace
  By alternating_bilinear_subspace, (alternating_bilinear_forms (V := V)) is a subspace of (BilinearForm V)
    := alternating_bilinear_subspace
  We claim that ∀ β : BilinearForm V, β ∈
      sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms]
    Let β ∈ BilinearForm V
    Choose ρ ∈ BilinearForm V such that ∃ α : BilinearForm V,
        (ρ is a symmetric bilinear form) ∧ (α is an alternating bilinear form) ∧ β = ρ + α
        using bilinear_sym_alt_decomposition
      := bilinear_sym_alt_decomposition β
    Choose α ∈ BilinearForm V such that
        (ρ is a symmetric bilinear form) ∧ (α is an alternating bilinear form) ∧ β = ρ + α
      := ‹∃ α : BilinearForm V,
        IsSymmetricBilinear ρ ∧ IsAlternatingBilinear α ∧ β = ρ + α›
    We have ∀ k : Fin 2, ![ρ, α] k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k
        using Arta.Almanac.FiniteSets.forall_two
      := (Arta.Almanac.FiniteSets.forall_two _).mpr
        ⟨‹IsSymmetricBilinear ρ ∧ IsAlternatingBilinear α ∧ β = ρ + α›.1,
          ‹IsSymmetricBilinear ρ ∧ IsAlternatingBilinear α ∧ β = ρ + α›.2.1⟩
    We have β = ∑ k : Fin 2, ![ρ, α] k using sum_two
      := by rw [sum_two]; exact ‹IsSymmetricBilinear ρ ∧ IsAlternatingBilinear α ∧ β = ρ + α›.2.2
    Then β ∈ sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms]
      := ⟨![ρ, α], ‹∀ k : Fin 2, ![ρ, α] k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k›, this⟩
  We have sum_space ![symmetric_bilinear_forms (V := V), alternating_bilinear_forms] = Set.univ
    := Arta.Almanac.Sets.eq_univ_of_forall this
  We claim that (∀ β ∈ symmetric_bilinear_forms (V := V) ∩ alternating_bilinear_forms, β = 0)
    Let β ∈ symmetric_bilinear_forms (V := V) ∩ alternating_bilinear_forms
    By bilinear_sym_alt_zero, β = 0
      := bilinear_sym_alt_zero ‹β ∈ symmetric_bilinear_forms ∩ alternating_bilinear_forms›.1
        ‹β ∈ symmetric_bilinear_forms ∩ alternating_bilinear_forms›.2
  By 1.34, (0 : BilinearForm V) ∈ symmetric_bilinear_forms
    := ((subspace_iff _).mp ‹Subspace symmetric_bilinear_forms›).1
  By 1.34, (0 : BilinearForm V) ∈ alternating_bilinear_forms
    := ((subspace_iff _).mp ‹Subspace alternating_bilinear_forms›).1
  We have (0 : BilinearForm V) ∈ symmetric_bilinear_forms ∩ alternating_bilinear_forms
    := ⟨‹0 ∈ symmetric_bilinear_forms›, this⟩
  We have symmetric_bilinear_forms (V := V) ∩ alternating_bilinear_forms = {0}
      using Arta.Almanac.Sets.equal_singleton
    := (Arta.Almanac.Sets.equal_singleton _ _).mpr ⟨this,
      ‹∀ β ∈ symmetric_bilinear_forms ∩ alternating_bilinear_forms, β = 0›⟩
  By 1.46, ![symmetric_bilinear_forms (V := V), alternating_bilinear_forms] is a direct sum
    := (direct_sum_two_iff ‹Subspace symmetric_bilinear_forms›
      ‹Subspace alternating_bilinear_forms›).mpr this
  Then (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V) ∧
      (alternating_bilinear_forms (V := V)) is a subspace of (BilinearForm V) ∧
      sum_space ![symmetric_bilinear_forms (V := V), alternating_bilinear_forms] = Set.univ ∧
      (![symmetric_bilinear_forms (V := V), alternating_bilinear_forms] is a direct sum), as desired
    := ⟨‹Subspace symmetric_bilinear_forms›,
      ‹Subspace alternating_bilinear_forms›,
      ‹sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms] = Set.univ›, this⟩


Definition 9.18 quadForm (quadratic form associated with a bilinear form)
  Let β be a bilinear form on V.
  Define quadForm β = fun v ↦ β v v.

Definition IsQuadraticForm (9.18 quadratic form)
  Let q : V → F.
  q is a quadratic form iff ∃ β : BilinearForm V, q = quadForm β.

Theorem 9.20 quadratic_form_coordinates (quadratic forms on scalar lists)
  Let n ∈ ℕ.
  Suppose 0 < n.
  Let q : (Fin n → F) → F.
  Then (q is a quadratic form) ↔ ∃ A : Fin n → Fin n → F,
    ∀ x : Fin n → F, q x = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k.
Proof
  Define e = fun (k : Fin n) (j : Fin n) ↦ if j = k then (1 : F) else 0
  By coordinate_basis, e is a basis of (Set.univ : Set (Fin n → F))
    := coordinate_basis n
  First suppose q is a quadratic form
    Choose β ∈ BilinearForm (Fin n → F) such that q = quadForm β
      := ‹IsQuadraticForm q›
    Take bilinearMatrix β e
    Let x ∈ Fin n → F
    We have x = ∑ j, x j • e j using coordinate_sum
      := (coordinate_sum x).symm
    We have q x = β (∑ j, x j • e j) (∑ k, x k • e k)
      := by rw [‹q = quadForm β›, quadForm]; exact congrArg (quadForm β) this
    By bilinear_double_combination, q x = ∑ k, ∑ j, bilinearMatrix β e j k ⋅ x j ⋅ x k, as desired
      := by rw [this]; exact bilinear_double_combination β e x x
  Conversely, suppose ∃ A : Fin n → Fin n → F, ∀ x : Fin n → F, q x = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k
    Choose A ∈ Fin n → Fin n → F such that ∀ x : Fin n → F, q x = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k
      := ‹∃ A : Fin n → Fin n → F, ∀ x : Fin n → F, q x = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k›
    Choose β ∈ BilinearForm (Fin n → F) such that ∀ j k, β (e j) (e k) = A j k
        using bilinear_from_matrix
      := bilinear_from_matrix ‹IsBasis e Set.univ› A
    We have bilinearMatrix β e = A
      := Arta.Almanac.Functions.equal_two_variables ‹∀ j k, β (e j) (e k) = A j k›
    We claim that ∀ x : Fin n → F, q x = quadForm β x
      Let x ∈ Fin n → F
      Define evaluate = fun B : Fin n → Fin n → F ↦ ∑ k, ∑ j, B j k ⋅ x j ⋅ x k
      We have (∑ k, ∑ j, β (e j) (e k) ⋅ x j ⋅ x k) = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k
        := congrArg evaluate ‹bilinearMatrix β e = A›
      We have β (∑ j, x j • e j) (∑ k, x k • e k) = q x using bilinear_double_combination
        := by rw [‹∀ x : Fin n → F, q x = ∑ k, ∑ j, A j k ⋅ x j ⋅ x k› x, ← this]
              exact bilinear_double_combination β e x x
      Then q x = quadForm β x, as desired using coordinate_sum
        := by rw [coordinate_sum] at this; exact this.symm
    Then q is a quadratic form, as desired
      := ⟨β, funext this⟩


Definition symmetric_polarization (symmetric bilinear polarization)
  Let q : V → F.
  Define symmetric_polarization q = ∃ ρ : BilinearForm V,
    (ρ is a symmetric bilinear form) ∧ ∀ u w : V, ρ u w = q (u + w) - q u - q w.

Theorem 9.21 quadratic_form_conditions (characterizations of quadratic forms)
  Let q : V → F.
  Then the following are equivalent:
    (a) q is a quadratic form;
    (b) ∃! ρ : BilinearForm V, (ρ is a symmetric bilinear form) ∧ q = quadForm ρ;
    (c) (∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v) ∧ symmetric_polarization q;
    (d) (∀ v : V, q (2 • v) = 4 ⋅ q v) ∧ symmetric_polarization q.
Proof that (a) implies (b)
  Suppose q is a quadratic form
  Choose β ∈ BilinearForm V such that q = quadForm β
    := ‹IsQuadraticForm q›
  By 9.17, β ∈ sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms]
    := by rw [bilinear_sym_alt.2.2.1]; exact True.intro
  Choose w ∈ Fin 2 → BilinearForm V such that
      (∀ k, w k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k) ∧ β = ∑ k, w k
    := ‹β ∈ sum_space ![symmetric_bilinear_forms, alternating_bilinear_forms]›
  Define ρ = w 0
  Define α = w 1
  We have ρ is a symmetric bilinear form
    := ‹(∀ k, w k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k) ∧ β = ∑ k, w k›.1 0
  We have α is an alternating bilinear form
    := ‹(∀ k, w k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k) ∧ β = ∑ k, w k›.1 1
  We have β = ρ + α using sum_two
    := by rw [← sum_two]; exact ‹(∀ k, w k ∈ ![symmetric_bilinear_forms, alternating_bilinear_forms] k) ∧ β = ∑ k, w k›.2
  We claim that ∀ v : V, q v = quadForm ρ v
    Let v ∈ V
    Then q v = quadForm ρ v
      := by rw [‹q = quadForm β›, quadForm, ‹β = ρ + α›, bilinear_add_apply,
        ‹IsAlternatingBilinear α› v]; exact VectorSpace.additive_identity _
  We have q = quadForm ρ
    := funext this
  Take ρ
  Then (ρ is a symmetric bilinear form) ∧ q = quadForm ρ, as desired
    := ⟨‹IsSymmetricBilinear ρ›, this⟩
  Let τ ∈ BilinearForm V
    Suppose (τ is a symmetric bilinear form) ∧ q = quadForm τ
    Define δ = τ + (-1 : F) • ρ
    We have δ = τ + (-1 : F) • ρ
      := rfl
    By 9.17, (symmetric_bilinear_forms (V := V)) is a subspace of (BilinearForm V)
      := bilinear_sym_alt.1
    By 1.34, ∀ ε ∈ symmetric_bilinear_forms (V := V),
        ∀ ζ ∈ symmetric_bilinear_forms (V := V), ε + ζ ∈ symmetric_bilinear_forms
      := ((subspace_iff _).mp this).2.1
    By 1.34, for all c ∈ F and ε ∈ symmetric_bilinear_forms,
        c • ε ∈ symmetric_bilinear_forms (V := V)
      := ((subspace_iff _).mp ‹Subspace symmetric_bilinear_forms›).2.2
    Hence ((-1 : F) • ρ) is a symmetric bilinear form
      := this (-1) ρ ‹IsSymmetricBilinear ρ›
    Hence δ is a symmetric bilinear form
      := ‹∀ ε ∈ symmetric_bilinear_forms,
        ∀ ζ ∈ symmetric_bilinear_forms, ε + ζ ∈ symmetric_bilinear_forms› τ
        ‹IsSymmetricBilinear τ ∧ q = quadForm τ›.1 ((-1) • ρ) this
    We claim that δ is an alternating bilinear form
      Let v ∈ V
      We have quadForm τ = quadForm ρ
        := ‹IsSymmetricBilinear τ ∧ q = quadForm τ›.2.symm.trans ‹q = quadForm ρ›
      Then τ v v = ρ v v
        := congrFun this v
      Then δ v v = 0
        := by rw [‹δ = τ + (-1) • ρ›, bilinear_add_apply, bilinear_smul_apply, this]; ring
    By bilinear_sym_alt_zero, δ = 0
      := bilinear_sym_alt_zero ‹IsSymmetricBilinear δ› this
    We claim that ∀ u v : V, τ u v = ρ u v
      Let u, v ∈ V
      We have δ u v = 0
        := by rw [‹δ = 0›, bilinear_zero_apply]
      We have τ u v + (-1) ⋅ ρ u v = 0
        := by rw [‹δ = τ + (-1) • ρ›, bilinear_add_apply, bilinear_smul_apply] at this; exact this
      We have τ u v = -((-1) ⋅ ρ u v) using add_eq_neg
        := (add_eq_neg _ _).mp this
      Then τ u v = ρ u v
        := by rw [this]; ring
    By bilinear_ext, τ = ρ, as desired
      := bilinear_ext this
Proof that (b) implies (c)
  Suppose ∃! ρ : BilinearForm V, (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
  Choose ρ ∈ BilinearForm V such that (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
    := Arta.Almanac.Logic.unique_exists ‹∃! ρ : BilinearForm V, IsSymmetricBilinear ρ ∧ q = quadForm ρ›
  We claim that ∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v
    Let a ∈ F
    Let v ∈ V
    Then q (a • v) = a ^ 2 ⋅ q v
      := by simp only [‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.2, quadForm,
        BilinearForm.homogeneity_in_the_first_slot, BilinearForm.homogeneity_in_the_second_slot]; ring
  Define σ = (2 : F) • ρ
  We have σ = (2 : F) • ρ
    := rfl
  We claim that σ is a symmetric bilinear form
    Let u, v ∈ V
    Then σ u v = σ v u
      := by rw [‹σ = 2 • ρ›, bilinear_smul_apply, bilinear_smul_apply, ‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.1 u v]
  We claim that ∀ u v : V, σ u v = q (u + v) - q u - q v
    Let u, v ∈ V
    Then σ u v = q (u + v) - q u - q v
      := by simp only [‹σ = 2 • ρ›, bilinear_smul_apply, ‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.2, quadForm,
        BilinearForm.additivity_in_the_first_slot, BilinearForm.additivity_in_the_second_slot,
        ‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.1 v u]; ring
  Then (∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v) ∧ symmetric_polarization q, as desired
    := ⟨‹∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v›, σ, ‹IsSymmetricBilinear σ›, this⟩
Proof that (c) implies (d)
  Suppose (∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v) ∧ symmetric_polarization q
  We claim that ∀ v : V, q (2 • v) = 4 ⋅ q v
    Let v ∈ V
    We have q (2 • v) = 2 ^ 2 ⋅ q v
      := ‹(∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v) ∧ symmetric_polarization q›.1 2 v
    Then q (2 • v) = 4 ⋅ q v
      := by rw [this]; ring
  Then (∀ v : V, q (2 • v) = 4 ⋅ q v) ∧ symmetric_polarization q, as desired
    := ⟨this, ‹(∀ a : F, ∀ v : V, q (a • v) = a ^ 2 ⋅ q v) ∧ symmetric_polarization q›.2⟩
Proof that (d) implies (a)
  Suppose (∀ v : V, q (2 • v) = 4 ⋅ q v) ∧ symmetric_polarization q
  Choose σ ∈ BilinearForm V such that
      (σ is a symmetric bilinear form) ∧ ∀ u w : V, σ u w = q (u + w) - q u - q w
    := ‹(∀ v : V, q (2 • v) = 4 ⋅ q v) ∧ symmetric_polarization q›.2
  Define ρ = (1 / 2 : F) • σ
  We have ρ = (1 / 2 : F) • σ
    := rfl
  We claim that ∀ v : V, q v = quadForm ρ v
    Let v ∈ V
    We have v + v = 2 • v
      := by rw [show (2 : F) = 1 + 1 from by ring, VectorSpace.distributivity_over_scalars,
        VectorSpace.multiplicative_identity]
    Then q v = quadForm ρ v
      := by rw [quadForm, ‹ρ = (1 / 2) • σ›, bilinear_smul_apply,
        ‹IsSymmetricBilinear σ ∧ ∀ u w : V, σ u w = q (u + w) - q u - q w›.2,
        this, ‹(∀ v : V, q (2 • v) = 4 ⋅ q v) ∧ symmetric_polarization q›.1]; ring
  Then q is a quadratic form, as desired
    := ⟨ρ, funext this⟩


Theorem quadratic_diagonal_coordinates
  Let ρ be a bilinear form on V.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose (bilinearMatrix ρ e) is diagonal.
  Let x : Fin n → F.
  Then quadForm ρ (∑ k, x k • e k) = ∑ k, ρ (e k) (e k) ⋅ (x k) ^ 2.
Proof
  We claim that ∀ k j : Fin n, ρ (e j) (e k) ⋅ x j ⋅ x k =
      if j = k then ρ (e k) (e k) ⋅ (x k) ^ 2 else 0
    Let k, j ∈ Fin n
    We consider the cases j = k and j ≠ k
      := Classical.em (j = k)
    Case j = k
      Then ρ (e j) (e k) ⋅ x j ⋅ x k = if j = k then ρ (e k) (e k) ⋅ (x k) ^ 2 else 0
        := by rw [ite_eq_left ‹j = k›, ‹j = k›]; ring
    Case j ≠ k
      We have ρ (e j) (e k) = 0
        := ‹diagonal_matrix (bilinearMatrix ρ e)› j k ‹j ≠ k›
      Then ρ (e j) (e k) ⋅ x j ⋅ x k = if j = k then ρ (e k) (e k) ⋅ (x k) ^ 2 else 0
        := by rw [ite_eq_right ‹j ≠ k›, this]; ring
  We have ∀ k j : Fin n, ρ (e j) (e k) ⋅ x j ⋅ x k =
      if j = k then ρ (e k) (e k) ⋅ (x k) ^ 2 else 0, and call this entries
    := this
  We claim that ∀ k : Fin n, (∑ j, ρ (e j) (e k) ⋅ x j ⋅ x k) = ρ (e k) (e k) ⋅ (x k) ^ 2
    Let k ∈ Fin n
    By entries, (∑ j, ρ (e j) (e k) ⋅ x j ⋅ x k) = ρ (e k) (e k) ⋅ (x k) ^ 2 using sum_equal and sum_single
      := by rw [sum_equal (S := Finset.univ) (fun j _ ↦ entries k j)]; exact sum_single k _
  By bilinear_double_combination, quadForm ρ (∑ k, x k • e k) = ∑ k, ∑ j, ρ (e j) (e k) ⋅ x j ⋅ x k
    := bilinear_double_combination ρ e x x
  Then quadForm ρ (∑ k, x k • e k) = ∑ k, ρ (e k) (e k) ⋅ (x k) ^ 2
    := by rw [this]
          exact sum_equal (S := Finset.univ) (fun k _ ↦
            ‹∀ k : Fin n, (∑ j, ρ (e j) (e k) ⋅ x j ⋅ x k) = ρ (e k) (e k) ⋅ (x k) ^ 2› k)

Theorem 9.23 quadratic_form_diagonal (diagonalization of quadratic form)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let q : V → F.
  Suppose q is a quadratic form.
  Then ∃ n : ℕ, ∃ e : Fin n → V, ∃ μ : Fin n → F,
    (e is a basis of V) ∧
      ∀ x : Fin n → F, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2.
Proof
  By 9.21, ∃! ρ : BilinearForm V, (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
    := (quadratic_form_conditions q).1.mp ‹IsQuadraticForm q›
  Choose ρ ∈ BilinearForm V such that (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
    := Arta.Almanac.Logic.unique_exists this
  By 9.12, (ρ is a symmetric bilinear form) ↔ ∃ n : ℕ, ∃ e : Fin n → V,
      (e is a basis of V) ∧ (bilinearMatrix ρ e) is diagonal
    := (symmetric_bilinear_diagonalizable
      ‹IsFiniteDimensional V› ‹V ≠ {0}› ρ).iff
      (i := 0) (j := 3) (show 0 < 4 from by omega) (show 3 < 4 from by omega)
  Hence ∃ n : ℕ, ∃ e : Fin n → V,
      (e is a basis of V) ∧ (bilinearMatrix ρ e) is diagonal
    := this.mp ‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.1
  Choose n ∈ ℕ such that ∃ e : Fin n → V,
      (e is a basis of V) ∧ (bilinearMatrix ρ e) is diagonal
    := this
  Choose e ∈ Fin n → V such that (e is a basis of V) ∧ (bilinearMatrix ρ e) is diagonal
    := ‹∃ e : Fin n → V, IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›
  Define μ = fun k : Fin n ↦ ρ (e k) (e k)
  We claim that ∀ x : Fin n → F, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2
    Let x ∈ Fin n → F
    Then q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2 using quadratic_diagonal_coordinates
      := by rw [‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.2]
            exact quadratic_diagonal_coordinates ‹IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›.2 x
  Then ∃ n : ℕ, ∃ e : Fin n → V, ∃ μ : Fin n → F,
      e is a basis of V ∧ ∀ x : Fin n → F, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2, as desired
    := ⟨n, e, μ, ‹IsBasis e Set.univ ∧ diagonal_matrix (bilinearMatrix ρ e)›.1, this⟩



Theorem 9.23(b) quadratic_form_orthonormal_diagonal (orthonormal diagonalization of quadratic form)
  Let W be an inner product space over ℝ.
  Suppose W is finite-dimensional.
  Suppose W ≠ {0}.
  Let q : W → ℝ.
  Suppose q is a quadratic form.
  Then ∃ n : ℕ, ∃ e : Fin n → W, ∃ μ : Fin n → ℝ,
    IsOrthonormalBasis (F := ℝ) W e ∧
      ∀ x : Fin n → ℝ, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2.
Proof
  By 9.21, ∃! ρ : BilinearForm (F := ℝ) W, (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
    := (quadratic_form_conditions q).1.mp ‹IsQuadraticForm q›
  Choose ρ ∈ BilinearForm (F := ℝ) W such that (ρ is a symmetric bilinear form) ∧ q = quadForm ρ
    := Arta.Almanac.Logic.unique_exists this
  Choose n ∈ ℕ such that ∃ e : Fin n → W,
      IsOrthonormalBasis (F := ℝ) W e ∧ (bilinearMatrix ρ e) is diagonal using 9.13
    := symmetric_bilinear_orthonormal_diagonal ‹IsFiniteDimensional W›
      ‹W ≠ {0}› ‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.1
  Choose e ∈ Fin n → W such that
      IsOrthonormalBasis (F := ℝ) W e ∧ (bilinearMatrix ρ e) is diagonal
    := ‹∃ e : Fin n → W, IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (bilinearMatrix ρ e)›
  Define μ : Fin n → ℝ = fun k : Fin n ↦ ρ (e k) (e k)
  We claim that ∀ x : Fin n → ℝ, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2
    Let x ∈ Fin n → ℝ
    Then q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2 using quadratic_diagonal_coordinates
      := by rw [‹IsSymmetricBilinear ρ ∧ q = quadForm ρ›.2]
            exact quadratic_diagonal_coordinates ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (bilinearMatrix ρ e)›.2 x
  Then ∃ n : ℕ, ∃ e : Fin n → W, ∃ μ : Fin n → ℝ,
      IsOrthonormalBasis (F := ℝ) Set.univ e ∧ ∀ x : Fin n → ℝ, q (∑ k, x k • e k) = ∑ k, μ k ⋅ (x k) ^ 2, as desired
    := ⟨n, e, μ, ‹IsOrthonormalBasis (F := ℝ) Set.univ e ∧ diagonal_matrix (bilinearMatrix ρ e)›.1, this⟩



end Corpus.Axler
