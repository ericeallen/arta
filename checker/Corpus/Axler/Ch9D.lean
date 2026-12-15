import Corpus.Axler.Ch9C

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.Sets
open scoped BigOperators Classical

open RCLike (re im)

namespace Corpus.Axler

arta_book source Axler2024

Definition 9.68 BilinearFunctional (bilinear functional)
  Let F be ℝ or ℂ.
  Let V and W be vector spaces over F.
  A bilinear functional on V and W is a function β : V → W → F such that
    (additivity in the first slot) for all u, v ∈ V and w ∈ W, β (u + v) w = β u w + β v w;
    (homogeneity in the first slot) for all a ∈ F and v ∈ V and w ∈ W, β (a • v) w = a ⋅ β v w;
    (additivity in the second slot) for all v ∈ V and u, w ∈ W, β v (u + w) = β v u + β v w;
    (homogeneity in the second slot) for all a ∈ F and v ∈ V and w ∈ W, β v (a • w) = a ⋅ β v w.

Definition IsLinearInFirstSlot (linearity in the first slot)
  Let F be ℝ or ℂ.
  Let X and U be vector spaces over F.
  Let Z be a set.
  Let g : X → Z → U.
  g is linear in the first slot iff
    (∀ u v : X, ∀ w : Z, g (u + v) w = g u w + g v w) ∧
    ∀ a : F, ∀ v : X, ∀ w : Z, g (a • v) w = a • g v w.

Definition IsLinearInSecondSlot (linearity in the second slot)
  Let F be ℝ or ℂ.
  Let Y and U be vector spaces over F.
  Let Z be a set.
  Let g : Z → Y → U.
  g is linear in the second slot iff
    (∀ v : Z, ∀ u w : Y, g v (u + w) = g v u + g v w) ∧
    ∀ a : F, ∀ v : Z, ∀ w : Y, g v (a • w) = a • g v w.

section BinaryTensors

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.
Throughout, let W be a vector space over F.

Definition bilinear_functionals (9.68 vector space of bilinear functionals)
  Define bilinear_functionals = BilinearFunctional V W.

Theorem bilinear_functional_ext
  Let α, β ∈ BilinearFunctional V W.
  Suppose ∀ v : V, ∀ w : W, α v w = β v w.
  Then α = β.
Proof
  We have α.toFun = β.toFun using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables ‹∀ v : V, ∀ w : W, α v w = β v w›
  Then α = β, as desired
    := (BilinearFunctional.mk.injEq α.toFun α.additivity_in_the_first_slot
      α.homogeneity_in_the_first_slot α.additivity_in_the_second_slot α.homogeneity_in_the_second_slot
      β.toFun β.additivity_in_the_first_slot β.homogeneity_in_the_first_slot
      β.additivity_in_the_second_slot β.homogeneity_in_the_second_slot).mpr this

Definition functional_zero (zero bilinear functional)
  Define functional_zero to be the unique β ∈ BilinearFunctional V W such that
    ∀ v : V, ∀ w : W, β v w = 0.
Proof of existence and uniqueness
  We claim that (∀ u v : V, ∀ w : W, (0 : F) = (0 : F) + (0 : F))
    Let u, v ∈ V
    Let w ∈ W
    By addition_zero, (0 : F) = 0 + 0
      := (addition_zero (0 : F)).symm
  We claim that (∀ b : F, ∀ v : V, ∀ w : W, (0 : F) = b ⋅ (0 : F))
    Let b ∈ F
    Let v ∈ V
    Let w ∈ W
    By 1.31, 0 = b ⋅ 0
      := (smul_zero (V := F) b).symm
  We claim that (∀ v : V, ∀ u w : W, (0 : F) = (0 : F) + (0 : F))
    Let v ∈ V
    Let u, w ∈ W
    By addition_zero, (0 : F) = 0 + 0
      := (addition_zero (0 : F)).symm
  Choose γ ∈ BilinearFunctional V W such that ∀ v : V, ∀ w : W, γ v w = 0
    := ⟨⟨fun v w ↦ 0,
      ‹∀ u v : V, ∀ w : W, (0 : F) = (0 : F) + (0 : F)›,
      ‹∀ b : F, ∀ v : V, ∀ w : W, (0 : F) = b ⋅ (0 : F)›,
      ‹∀ v : V, ∀ u w : W, (0 : F) = (0 : F) + (0 : F)›,
      ‹∀ b : F, ∀ v : V, ∀ w : W, (0 : F) = b ⋅ (0 : F)›⟩, fun _ _ ↦ rfl⟩
  Take γ
  Then ∀ v : V, ∀ w : W, γ v w = 0, as desired
    := ‹∀ v : V, ∀ w : W, γ v w = 0›
  Let δ ∈ BilinearFunctional V W
    Suppose ∀ v : V, ∀ w : W, δ v w = 0
    We claim that (∀ v : V, ∀ w : W, δ v w = γ v w)
      Let v ∈ V
      Let w ∈ W
      Then δ v w = γ v w
        := by rw [‹∀ v : V, ∀ w : W, δ v w = 0›, ‹∀ v : V, ∀ w : W, γ v w = 0›]
    By bilinear_functional_ext, δ = γ, as desired
      := bilinear_functional_ext this

noncomputable instance functionalZero {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : Zero (BilinearFunctional V W) :=
  ⟨_root_.Corpus.Axler.functional_zero⟩

Definition functional_add (addition of bilinear functionals)
  Let α, β ∈ BilinearFunctional V W.
  Define α + β to be the unique γ ∈ BilinearFunctional V W such that
    ∀ v : V, ∀ w : W, γ v w = α v w + β v w.
Proof of existence and uniqueness
  Define f = fun (v : V) (w : W) ↦ α v w + β v w
  We claim that (∀ u v : V, ∀ w : W, α (u + v) w + β (u + v) w = (α u w + β u w) + (α v w + β v w))
    Let u, v ∈ V
    Let w ∈ W
    By BilinearFunctional.additivity_in_the_first_slot,
      α (u + v) w + β (u + v) w = (α u w + β u w) + (α v w + β v w)
      := by rw [α.additivity_in_the_first_slot, β.additivity_in_the_first_slot]; ring
  We claim that (∀ b : F, ∀ v : V, ∀ w : W, α (b • v) w + β (b • v) w = b ⋅ (α v w + β v w))
    Let b ∈ F
    Let v ∈ V
    Let w ∈ W
    By BilinearFunctional.homogeneity_in_the_first_slot,
      α (b • v) w + β (b • v) w = b ⋅ (α v w + β v w)
      := by rw [α.homogeneity_in_the_first_slot, β.homogeneity_in_the_first_slot]; ring
  We claim that (∀ v : V, ∀ u w : W, α v (u + w) + β v (u + w) = (α v u + β v u) + (α v w + β v w))
    Let v ∈ V
    Let u, w ∈ W
    By BilinearFunctional.additivity_in_the_second_slot,
      α v (u + w) + β v (u + w) = (α v u + β v u) + (α v w + β v w)
      := by rw [α.additivity_in_the_second_slot, β.additivity_in_the_second_slot]; ring
  We claim that (∀ b : F, ∀ v : V, ∀ w : W, α v (b • w) + β v (b • w) = b ⋅ (α v w + β v w))
    Let b ∈ F
    Let v ∈ V
    Let w ∈ W
    By BilinearFunctional.homogeneity_in_the_second_slot,
      α v (b • w) + β v (b • w) = b ⋅ (α v w + β v w)
      := by rw [α.homogeneity_in_the_second_slot, β.homogeneity_in_the_second_slot]; ring
  Choose γ ∈ BilinearFunctional V W such that ∀ v : V, ∀ w : W, γ v w = α v w + β v w
    := ⟨⟨f,
      ‹∀ u v : V, ∀ w : W, α (u + v) w + β (u + v) w = (α u w + β u w) + (α v w + β v w)›,
      ‹∀ b : F, ∀ v : V, ∀ w : W, α (b • v) w + β (b • v) w = b ⋅ (α v w + β v w)›,
      ‹∀ v : V, ∀ u w : W, α v (u + w) + β v (u + w) = (α v u + β v u) + (α v w + β v w)›, this⟩, fun _ _ ↦ rfl⟩
  Take γ
  Then ∀ v : V, ∀ w : W, γ v w = α v w + β v w, as desired
    := ‹∀ v : V, ∀ w : W, γ v w = α v w + β v w›
  Let δ ∈ BilinearFunctional V W
    Suppose ∀ v : V, ∀ w : W, δ v w = α v w + β v w
    We claim that (∀ v : V, ∀ w : W, δ v w = γ v w)
      Let v ∈ V
      Let w ∈ W
      Then δ v w = γ v w
        := by rw [‹∀ v : V, ∀ w : W, δ v w = α v w + β v w›, ‹∀ v : V, ∀ w : W, γ v w = α v w + β v w›]
    By bilinear_functional_ext, δ = γ, as desired
      := bilinear_functional_ext this

Definition functional_smul (scalar multiplication of bilinear functionals)
  Let a ∈ F and α ∈ BilinearFunctional V W.
  Define a • α to be the unique β ∈ BilinearFunctional V W such that
    ∀ v : V, ∀ w : W, β v w = a ⋅ α v w.
Proof of existence and uniqueness
  Define f = fun (v : V) (w : W) ↦ a ⋅ α v w
  We claim that (∀ u v : V, ∀ w : W, a ⋅ α (u + v) w = (a ⋅ α u w) + (a ⋅ α v w))
    Let u, v ∈ V
    Let w ∈ W
    By BilinearFunctional.additivity_in_the_first_slot,
      a ⋅ α (u + v) w = (a ⋅ α u w) + (a ⋅ α v w)
      := by rw [α.additivity_in_the_first_slot]; ring
  We claim that (∀ b : F, ∀ v : V, ∀ w : W, a ⋅ α (b • v) w = b ⋅ (a ⋅ α v w))
    Let b ∈ F
    Let v ∈ V
    Let w ∈ W
    By BilinearFunctional.homogeneity_in_the_first_slot,
      a ⋅ α (b • v) w = b ⋅ (a ⋅ α v w)
      := by rw [α.homogeneity_in_the_first_slot]; ring
  We claim that (∀ v : V, ∀ u w : W, a ⋅ α v (u + w) = (a ⋅ α v u) + (a ⋅ α v w))
    Let v ∈ V
    Let u, w ∈ W
    By BilinearFunctional.additivity_in_the_second_slot,
      a ⋅ α v (u + w) = (a ⋅ α v u) + (a ⋅ α v w)
      := by rw [α.additivity_in_the_second_slot]; ring
  We claim that (∀ b : F, ∀ v : V, ∀ w : W, a ⋅ α v (b • w) = b ⋅ (a ⋅ α v w))
    Let b ∈ F
    Let v ∈ V
    Let w ∈ W
    By BilinearFunctional.homogeneity_in_the_second_slot,
      a ⋅ α v (b • w) = b ⋅ (a ⋅ α v w)
      := by rw [α.homogeneity_in_the_second_slot]; ring
  Choose γ ∈ BilinearFunctional V W such that ∀ v : V, ∀ w : W, γ v w = a ⋅ α v w
    := ⟨⟨f,
      ‹∀ u v : V, ∀ w : W, a ⋅ α (u + v) w = (a ⋅ α u w) + (a ⋅ α v w)›,
      ‹∀ b : F, ∀ v : V, ∀ w : W, a ⋅ α (b • v) w = b ⋅ (a ⋅ α v w)›,
      ‹∀ v : V, ∀ u w : W, a ⋅ α v (u + w) = (a ⋅ α v u) + (a ⋅ α v w)›, this⟩, fun _ _ ↦ rfl⟩
  Take γ
  Then ∀ v : V, ∀ w : W, γ v w = a ⋅ α v w, as desired
    := ‹∀ v : V, ∀ w : W, γ v w = a ⋅ α v w›
  Let δ ∈ BilinearFunctional V W
    Suppose ∀ v : V, ∀ w : W, δ v w = a ⋅ α v w
    We claim that (∀ v : V, ∀ w : W, δ v w = γ v w)
      Let v ∈ V
      Let w ∈ W
      Then δ v w = γ v w
        := by rw [‹∀ v : V, ∀ w : W, δ v w = a ⋅ α v w›, ‹∀ v : V, ∀ w : W, γ v w = a ⋅ α v w›]
    By bilinear_functional_ext, δ = γ, as desired
      := bilinear_functional_ext this

noncomputable instance functionalAdd {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : Add (BilinearFunctional V W) := ⟨functional_add⟩

noncomputable instance functionalSMul {F : RealOrComplex} {V W : Type*}
    [VectorSpace V F] [VectorSpace W F] : SMul F (BilinearFunctional V W) := ⟨functional_smul⟩

Theorem functional_zero_apply
  Let v ∈ V and w ∈ W.
  Then (0 : BilinearFunctional V W) v w = 0.
Proof
  The desired result follows from the definition of functional_zero
    := functional_zero_spec v w

Theorem functional_add_apply
  Let α, β ∈ BilinearFunctional V W and v ∈ V and w ∈ W.
  Then (α + β) v w = α v w + β v w.
Proof
  The desired result follows from the definition of functional_add
    := functional_add_spec α β v w

Theorem functional_smul_apply
  Let a ∈ F and α ∈ BilinearFunctional V W and v ∈ V and w ∈ W.
  Then (a • α) v w = a ⋅ α v w.
Proof
  The desired result follows from the definition of functional_smul
    := functional_smul_spec a α v w

Theorem bilinear_functionals_vector_space (bilinear functionals form a vector space)
  (BilinearFunctional V W), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ α β : BilinearFunctional V W, α + β = β + α)
    Let α, β ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, (α + β) v w = (β + α) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_add_apply, (α + β) v w
        = α v w + β v w
          := functional_add_apply α β v w
        = β v w + α v w
          := addition_commutative _ _
        = (β + α) v w
          := (functional_add_apply β α v w).symm
    By bilinear_functional_ext, α + β = β + α, as desired
      := bilinear_functional_ext this
  We claim that (∀ α β γ : BilinearFunctional V W, (α + β) + γ = α + (β + γ))
    Let α, β, γ ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, ((α + β) + γ) v w = (α + (β + γ)) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_add_apply, ((α + β) + γ) v w
        = (α v w + β v w) + γ v w
          := by simp only [functional_add_apply]
        = α v w + (β v w + γ v w)
          := addition_associative _ _ _
        = (α + (β + γ)) v w
          := by simp only [functional_add_apply]
    By bilinear_functional_ext, (α + β) + γ = α + (β + γ), as desired
      := bilinear_functional_ext this
  We claim that (∀ a b : F, ∀ α : BilinearFunctional V W, (a ⋅ b) • α = a • (b • α))
    Let a, b ∈ F
    Let α ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, ((a ⋅ b) • α) v w = (a • (b • α)) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_smul_apply, ((a ⋅ b) • α) v w
        = (a ⋅ b) ⋅ α v w
          := functional_smul_apply (a ⋅ b) α v w
        = a ⋅ (b ⋅ α v w)
          := multiplication_associative _ _ _
        = (a • (b • α)) v w
          := by simp only [functional_smul_apply]
    By bilinear_functional_ext, (a ⋅ b) • α = a • (b • α), as desired
      := bilinear_functional_ext this
  We claim that (∀ α : BilinearFunctional V W, α + 0 = α)
    Let α ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, (α + 0) v w = α v w)
      Let v ∈ V
      Let w ∈ W
      By functional_add_apply and functional_zero_apply, (α + 0) v w
        = α v w + 0
          := by rw [functional_add_apply, functional_zero_apply]
        = α v w
          := addition_zero _
    By bilinear_functional_ext, α + 0 = α, as desired
      := bilinear_functional_ext this
  We claim that (∀ α : BilinearFunctional V W, ∃ β : BilinearFunctional V W, α + β = 0)
    Let α ∈ BilinearFunctional V W
    Take (-1 : F) • α
    We claim that (∀ v : V, ∀ w : W, (α + (-1 : F) • α) v w = (0 : BilinearFunctional V W) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_add_apply and functional_smul_apply, (α + (-1 : F) • α) v w
        = α v w + (-1) ⋅ α v w
          := by rw [functional_add_apply, functional_smul_apply]
        = 0
          := by ring
        = (0 : BilinearFunctional V W) v w
          := (functional_zero_apply v w).symm
    By bilinear_functional_ext, α + (-1 : F) • α = 0, as desired
      := bilinear_functional_ext this
  We claim that (∀ α : BilinearFunctional V W, (1 : F) • α = α)
    Let α ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, ((1 : F) • α) v w = α v w)
      Let v ∈ V
      Let w ∈ W
      By functional_smul_apply, ((1 : F) • α) v w
        = 1 ⋅ α v w
          := functional_smul_apply 1 α v w
        = α v w
          := one_multiplication _
    By bilinear_functional_ext, (1 : F) • α = α, as desired
      := bilinear_functional_ext this
  We claim that (∀ a : F, ∀ α β : BilinearFunctional V W, a • (α + β) = a • α + a • β)
    Let a ∈ F
    Let α, β ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, (a • (α + β)) v w = (a • α + a • β) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_smul_apply and functional_add_apply, (a • (α + β)) v w
        = a ⋅ (α v w + β v w)
          := by rw [functional_smul_apply, functional_add_apply]
        = a ⋅ α v w + a ⋅ β v w
          := multiplication_distributes _ _ _
        = (a • α + a • β) v w
          := by rw [functional_add_apply, functional_smul_apply, functional_smul_apply]
    By bilinear_functional_ext, a • (α + β) = a • α + a • β, as desired
      := bilinear_functional_ext this
  We claim that (∀ a b : F, ∀ α : BilinearFunctional V W, (a + b) • α = a • α + b • α)
    Let a, b ∈ F
    Let α ∈ BilinearFunctional V W
    We claim that (∀ v : V, ∀ w : W, ((a + b) • α) v w = (a • α + b • α) v w)
      Let v ∈ V
      Let w ∈ W
      By functional_smul_apply, ((a + b) • α) v w
        = (a + b) ⋅ α v w
          := functional_smul_apply (a + b) α v w
        = a ⋅ α v w + b ⋅ α v w
          := multiplication_distributes_right _ _ _
        = (a • α + b • α) v w
          := by rw [functional_add_apply, functional_smul_apply, functional_smul_apply]
    By bilinear_functional_ext, (a + b) • α = a • α + b • α, as desired
      := bilinear_functional_ext this
  Then (BilinearFunctional V W), with the additive identity, addition and scalar multiplication,
    is a vector space over F
    := ⟨‹∀ α β : BilinearFunctional V W, α + β = β + α›,
      ‹∀ α β γ : BilinearFunctional V W, (α + β) + γ = α + (β + γ)›,
      ‹∀ a b : F, ∀ α : BilinearFunctional V W, (a ⋅ b) • α = a • (b • α)›,
      ‹∀ α : BilinearFunctional V W, α + 0 = α›,
      ‹∀ α : BilinearFunctional V W, ∃ β : BilinearFunctional V W, α + β = 0›,
      ‹∀ α : BilinearFunctional V W, (1 : F) • α = α›,
      ‹∀ a : F, ∀ α β : BilinearFunctional V W, a • (α + β) = a • α + a • β›, this⟩

Theorem bilinear_function_left_combination
  Let U be a vector space over F.
  Let Z be a set.
  Let g : V → Z → U.
  Suppose ∀ u v : V, ∀ w : Z, g (u + v) w = g u w + g v w.
  Suppose ∀ a : F, ∀ v : V, ∀ w : Z, g (a • v) w = a • g v w.
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and w ∈ Z.
  Then g (∑ k, a k • e k) w = ∑ k, a k • g (e k) w.
Proof
  Note that g is linear in the first slot
    := ⟨‹∀ u v : V, ∀ w : Z, g (u + v) w = g u w + g v w›,
      ‹∀ a : F, ∀ v : V, ∀ w : Z, g (a • v) w = a • g v w›⟩
  Define evaluate = fun v : V ↦ g v w
  Because g is linear in the first slot, evaluate (0 : V) = (0 : U)
    := by
      simp only [evaluate_def]
      rw [← zero_smul (F := F) (0 : V), ‹IsLinearInFirstSlot g›.2 0 0 w, zero_smul]
  Because g is linear in the first slot, ∀ u v : V, evaluate (u + v) = evaluate u + evaluate v
    := fun u v ↦ ‹IsLinearInFirstSlot g›.1 u v w
  We have g (∑ k, a k • e k) w = ∑ k, g (a k • e k) w using Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := evaluate) (fun k ↦ a k • e k) ‹evaluate 0 = 0› this
  We claim that (∀ k, g (a k • e k) w = a k • g (e k) w)
    Let k ∈ Fin n
    Because g is linear in the first slot, g (a k • e k) w = a k • g (e k) w
      := ‹IsLinearInFirstSlot g›.2 (a k) (e k) w
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹g (∑ k, a k • e k) w = ∑ k, g (a k • e k) w›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem bilinear_function_right_combination
  Let U be a vector space over F.
  Let Z be a set.
  Let g : Z → W → U.
  Suppose ∀ v : Z, ∀ u w : W, g v (u + w) = g v u + g v w.
  Suppose ∀ a : F, ∀ v : Z, ∀ w : W, g v (a • w) = a • g v w.
  Let n ∈ ℕ and e : Fin n → W and a : Fin n → F and w ∈ Z.
  Then g w (∑ k, a k • e k) = ∑ k, a k • g w (e k).
Proof
  Note that g is linear in the second slot
    := ⟨‹∀ v : Z, ∀ u w : W, g v (u + w) = g v u + g v w›,
      ‹∀ a : F, ∀ v : Z, ∀ w : W, g v (a • w) = a • g v w›⟩
  Define evaluate = fun v : W ↦ g w v
  Because g is linear in the second slot, evaluate (0 : W) = (0 : U)
    := by
      simp only [evaluate_def]
      rw [← zero_smul (F := F) (0 : W), ‹IsLinearInSecondSlot g›.2 0 w 0, zero_smul]
  Because g is linear in the second slot, ∀ u v : W, evaluate (u + v) = evaluate u + evaluate v
    := fun u v ↦ ‹IsLinearInSecondSlot g›.1 w u v
  We have g w (∑ k, a k • e k) = ∑ k, g w (a k • e k) using Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map Finset.univ (f := evaluate) (fun k ↦ a k • e k) ‹evaluate 0 = 0› this
  We claim that (∀ k, g w (a k • e k) = a k • g w (e k))
    Let k ∈ Fin n
    Because g is linear in the second slot, g w (a k • e k) = a k • g w (e k)
      := ‹IsLinearInSecondSlot g›.2 (a k) w (e k)
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹g w (∑ k, a k • e k) = ∑ k, g w (a k • e k)›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)

Theorem bilinear_left_combination
  Let β ∈ BilinearFunctional V W.
  Let n ∈ ℕ and e : Fin n → V and a : Fin n → F and w ∈ W.
  Then β (∑ k, a k • e k) w = ∑ k, a k ⋅ β (e k) w.
Proof
  By bilinear_function_left_combination, the desired result holds
    := bilinear_function_left_combination β.additivity_in_the_first_slot β.homogeneity_in_the_first_slot e a w

Theorem bilinear_right_combination
  Let β ∈ BilinearFunctional V W.
  Let n ∈ ℕ and e : Fin n → W and a : Fin n → F and w ∈ V.
  Then β w (∑ k, a k • e k) = ∑ k, a k ⋅ β w (e k).
Proof
  By bilinear_function_right_combination, the desired result holds
    := bilinear_function_right_combination β.additivity_in_the_second_slot β.homogeneity_in_the_second_slot e a w

Theorem bilinear_basis_expansion
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V.
  Suppose f is a basis of W.
  Let β ∈ BilinearFunctional V W and v ∈ V and w ∈ W.
  Then β v w = ∑ i, dualBasis e i v ⋅ ∑ j, dualBasis f j w ⋅ β (e i) (f j).
Proof
  Define a = fun i ↦ dualBasis e i v
  Define b = fun j ↦ dualBasis f j w
  By 3.114, v = ∑ i, a i • e i
    := dualBasis_coefficients ‹IsBasis e Set.univ› v
  By bilinear_left_combination, β v w = ∑ i, a i ⋅ β (e i) w
    := by rw [this]; exact bilinear_left_combination β e a w
  By 3.114, w = ∑ j, b j • f j
    := dualBasis_coefficients ‹IsBasis f Set.univ› w
  We claim that (∀ i, a i ⋅ β (e i) w = a i ⋅ ∑ j, b j ⋅ β (e i) (f j))
    Let i ∈ Fin m
    By bilinear_right_combination, β (e i) w = ∑ j, b j ⋅ β (e i) (f j)
      := by rw [‹w = ∑ j, b j • f j›]; exact bilinear_right_combination β f b (e i)
    Then a i ⋅ β (e i) w = a i ⋅ ∑ j, b j ⋅ β (e i) (f j)
      := congrArg (fun c : F ↦ a i ⋅ c) this
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹β v w = ∑ i, a i ⋅ β (e i) w›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)

Theorem bilinear_ext_on_bases
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V.
  Suppose f is a basis of W.
  Let α, β ∈ BilinearFunctional V W.
  Suppose ∀ i j, α (e i) (f j) = β (e i) (f j).
  Then α = β.
Proof
  We claim that (∀ v : V, ∀ w : W, α v w = β v w)
    Let v ∈ V
    Let w ∈ W
    Define a = fun i ↦ dualBasis e i v
    Define b = fun j ↦ dualBasis f j w
    We claim that (∀ i, ∑ j, b j ⋅ α (e i) (f j) = ∑ j, b j ⋅ β (e i) (f j))
      Let i ∈ Fin m
      We claim that (∀ j, b j ⋅ α (e i) (f j) = b j ⋅ β (e i) (f j))
        Let j ∈ Fin n
        Because ∀ r s, α (e r) (f s) = β (e r) (f s), b j ⋅ α (e i) (f j) = b j ⋅ β (e i) (f j)
          := by rw [‹∀ r s, α (e r) (f s) = β (e r) (f s)› i j]
      Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We claim that (∀ i, a i ⋅ (∑ j, b j ⋅ α (e i) (f j)) = a i ⋅ (∑ j, b j ⋅ β (e i) (f j)))
      Let i ∈ Fin m
      Because for every l, ∑ j, b j ⋅ α (e l) (f j) = ∑ j, b j ⋅ β (e l) (f j),
        a i ⋅ (∑ j, b j ⋅ α (e i) (f j)) = a i ⋅ (∑ j, b j ⋅ β (e i) (f j))
        := by rw [‹∀ i, ∑ j, b j ⋅ α (e i) (f j) = ∑ j, b j ⋅ β (e i) (f j)› i]
    We have (∑ i, a i ⋅ ∑ j, b j ⋅ α (e i) (f j)) = ∑ i, a i ⋅ ∑ j, b j ⋅ β (e i) (f j)
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By bilinear_basis_expansion, α v w = β v w
      := by
        rw [bilinear_basis_expansion ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› α v w,
          bilinear_basis_expansion ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› β v w]
        exact this
  By bilinear_functional_ext, the desired result holds
    := bilinear_functional_ext this

Theorem bilinear_prescribed_basis
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V.
  Suppose f is a basis of W.
  Let A : Fin m → Fin n → F.
  Then ∃ β : BilinearFunctional V W, ∀ i j, β (e i) (f j) = A i j.
Proof
  We claim that (∀ i : Fin m, ∃ τ : Dual (V := W), ∀ j, τ (f j) = A i j)
    Let i ∈ Fin m
    By 3.4, ∃! τ : LinearMap W F, ∀ j, τ (f j) = A i j
      := linear_map_lemma (A i) ‹IsBasis f Set.univ›
    By Arta.Almanac.Logic.unique_exists, the desired result holds
      := Arta.Almanac.Logic.unique_exists this
  Choose τ ∈ Fin m → Dual (V := W) such that ∀ i j, τ i (f j) = A i j
    := Classical.axiomOfChoice this
  By 3.4, ∃! S : LinearMap V (Dual (V := W)), ∀ i, S (e i) = τ i
    := linear_map_lemma τ ‹IsBasis e Set.univ›
  Choose S ∈ LinearMap V (Dual (V := W)) such that ∀ i, S (e i) = τ i
      using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  Define evaluate = fun (v : V) (w : W) ↦ S v w
  We claim that (∀ u v : V, ∀ w : W, evaluate (u + v) w = evaluate u w + evaluate v w)
    Let u, v ∈ V
    Let w ∈ W
    Then S (u + v) w = S u w + S v w, as desired
      := by rw [S.additivity, map_add_apply]
  We claim that (∀ a : F, ∀ v : V, ∀ w : W, evaluate (a • v) w = a ⋅ evaluate v w)
    Let a ∈ F
    Let v ∈ V
    Let w ∈ W
    Then S (a • v) w = a ⋅ S v w, as desired
      := by rw [S.homogeneity, map_smul_apply]; exact rfl
  We claim that (∀ v : V, ∀ u w : W, evaluate v (u + w) = evaluate v u + evaluate v w)
    Let v ∈ V
    Let u, w ∈ W
    By LinearMap.additivity, evaluate v (u + w) = evaluate v u + evaluate v w
      := (S v).additivity u w
  We claim that (∀ a : F, ∀ v : V, ∀ w : W, evaluate v (a • w) = a ⋅ evaluate v w)
    Let a ∈ F
    Let v ∈ V
    Let w ∈ W
    By LinearMap.homogeneity, evaluate v (a • w) = a ⋅ evaluate v w
      := (S v).homogeneity a w
  Choose β ∈ BilinearFunctional V W such that ∀ v : V, ∀ w : W, β v w = evaluate v w
    := ⟨⟨evaluate,
      ‹∀ u v : V, ∀ w : W, evaluate (u + v) w = evaluate u w + evaluate v w›,
      ‹∀ a : F, ∀ v : V, ∀ w : W, evaluate (a • v) w = a ⋅ evaluate v w›,
      ‹∀ v : V, ∀ u w : W, evaluate v (u + w) = evaluate v u + evaluate v w›, this⟩, fun _ _ ↦ rfl⟩
  Take β
  Let i ∈ Fin m
  Let j ∈ Fin n
  We have β (e i) (f j) = S (e i) (f j)
    := ‹∀ v : V, ∀ w : W, β v w = evaluate v w› (e i) (f j)
  Then β (e i) (f j) = A i j
    := by rw [this, ‹∀ i, S (e i) = τ i› i]; exact ‹∀ i j, τ i (f j) = A i j› i j

Theorem finite_dimension_of_invertible
  Let U be a vector space over F.
  Let S be a linear map from U to V.
  Suppose S is invertible.
  Suppose V is finite-dimensional.
  Then U is finite-dimensional ∧ dim U = dim V.
Proof
  We claim that (∀ u : U, u ∈ range (inverse S))
    Let u ∈ U
    Take S u
    By inverse_map_apply, the desired result holds
      := inverse_map_apply ‹IsInvertible S› u
  We have range (inverse S) = Set.univ using Arta.Almanac.Sets.eq_univ_of_forall
    := Arta.Almanac.Sets.eq_univ_of_forall this
  By 3.21, (range (inverse S)) is finite-dimensional
    := (fundamental_theorem ‹IsFiniteDimensional V› (inverse S)).1
  We have U is finite-dimensional
    := by rw [← ‹range (inverse S) = Set.univ›]; exact this
  By 3.70, dim U = dim V
    := (isomorphic_iff this ‹IsFiniteDimensional V›).mp ⟨S, ‹IsInvertible S›⟩
  Then U is finite-dimensional ∧ dim U = dim V
    := ⟨‹IsFiniteDimensional U›, this⟩

Theorem functional_evaluation_linear
  Let v ∈ V and w ∈ W.
  Then ∃ R : LinearMap (BilinearFunctional V W) F,
    ∀ β : BilinearFunctional V W, R β = β v w.
Proof
  Define evaluate = fun β : BilinearFunctional V W ↦ β v w
  We have ∀ α β : BilinearFunctional V W, evaluate (α + β) = evaluate α + evaluate β
    := fun α β ↦ functional_add_apply α β v w
  We have ∀ a : F, ∀ β : BilinearFunctional V W, evaluate (a • β) = a • evaluate β
    := fun a β ↦ functional_smul_apply a β v w
  Then ∃ R : LinearMap (BilinearFunctional V W) F, ∀ β : BilinearFunctional V W, R β = β v w
    := ⟨⟨evaluate,
      ‹∀ α β : BilinearFunctional V W, evaluate (α + β) = evaluate α + evaluate β›,
      this⟩, fun _ ↦ rfl⟩

Theorem independent_dual_coordinates
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and e : Fin m → V.
  Suppose e is linearly independent.
  Then ∃ φ : Fin m → Dual, ∀ i j, φ i (e j) = if j = i then 1 else 0.
Proof
  Choose n ∈ ℕ such that ∃ w : Fin n → V,
      (Fin.append e w) is a basis of V using 2.32
    := extend_to_basis ‹IsFiniteDimensional V› ‹LinIndep e›
  Choose w ∈ Fin n → V such that (Fin.append e w) is a basis of V
    := ‹∃ w : Fin n → V, IsBasis (Fin.append e w) Set.univ›
  We claim that (∀ i : Fin m, ∃ φ : Dual, ∀ j, φ (e j) = if j = i then 1 else 0)
    Let i ∈ Fin m
    Define values = Fin.append (fun j : Fin m ↦ if j = i then (1 : F) else 0) (fun _ : Fin n ↦ 0)
    By 3.4, ∃! φ : LinearMap V F, ∀ k, φ (Fin.append e w k) = values k
      := linear_map_lemma values ‹IsBasis (Fin.append e w) Set.univ›
    Choose φ ∈ Dual (V := V) such that ∀ k, φ (Fin.append e w k) = values k
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    Take φ
    Let j ∈ Fin m
    We have φ (Fin.append e w (Fin.castAdd n j)) = values (Fin.castAdd n j)
      := ‹∀ k, φ (Fin.append e w k) = values k› (Fin.castAdd n j)
    We have Fin.append e w (Fin.castAdd n j) = e j using Arta.Almanac.FiniteSets.append_left
      := Arta.Almanac.FiniteSets.append_left e w j
    We have φ (e j) = values (Fin.castAdd n j)
      := by rw [← this]; exact ‹φ (Fin.append e w (Fin.castAdd n j)) = values (Fin.castAdd n j)›
    We have values (Fin.castAdd n j) = if j = i then 1 else 0 using Arta.Almanac.FiniteSets.append_left
      := Arta.Almanac.FiniteSets.append_left _ _ j
    Then φ (e j) = if j = i then 1 else 0
      := ‹φ (e j) = values (Fin.castAdd n j)›.trans this
  Then ∃ φ : Fin m → Dual, ∀ i j, φ i (e j) = if j = i then 1 else 0
    := Classical.axiomOfChoice this

Theorem separating_functionals_independent
  Let n ∈ ℕ and e : Fin n → V.
  Suppose ∀ i : Fin n, ∃ φ : Dual, ∀ j, φ (e j) = if j = i then 1 else 0.
  Then e is linearly independent.
Proof
  By definition, it suffices to show that ∀ a : Fin n → F, (∑ j, a j • e j) = 0 → ∀ i, a i = 0
  Let a ∈ Fin n → F
  Suppose (∑ j, a j • e j) = 0
  Let i ∈ Fin n
  Because ∀ l : Fin n, ∃ φ : Dual, ∀ j, φ (e j) = if j = l then 1 else 0,
      choose φ ∈ Dual (V := V) such that ∀ j, φ (e j) = if j = i then 1 else 0
    := ‹∀ l : Fin n, ∃ φ : Dual, ∀ j, φ (e j) = if j = l then 1 else 0› i
  We have φ (∑ j, a j • e j) = φ 0
    := congrArg φ ‹(∑ j, a j • e j) = 0›
  By linear_map_combination, φ (∑ j, a j • e j) = ∑ j, a j ⋅ φ (e j)
    := linear_map_combination φ e a
  By 3.10, (∑ j, a j ⋅ φ (e j)) = 0
    := by rw [← this, ‹φ (∑ j, a j • e j) = φ 0›]; exact linear_map_zero φ
  We claim that (∀ j, a j ⋅ φ (e j) = a j ⋅ (if j = i then 1 else 0))
    Let j ∈ Fin n
    Because ∀ l, φ (e l) = if l = i then 1 else 0,
        a j ⋅ φ (e j) = a j ⋅ (if j = i then 1 else 0)
      := by rw [‹∀ l, φ (e l) = if l = i then 1 else 0› j]
  We have (∑ j, a j ⋅ φ (e j)) = ∑ j, a j ⋅ (if j = i then 1 else 0) using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  We have (∑ j, a j ⋅ φ (e j)) = a i using Arta.Almanac.FiniteSums.sum_coordinate_product
    := by rw [this, Arta.Almanac.FiniteSums.sum_coordinate_product a 1 i]; ring
  Then a i = 0, as desired
    := this.symm.trans ‹(∑ j, a j ⋅ φ (e j)) = 0›

section FiniteDimensional

Throughout, suppose V is finite-dimensional.
Throughout, suppose W is finite-dimensional.
Throughout, suppose V ≠ {0}.
Throughout, suppose W ≠ {0}.

Theorem bilinear_functionals_finite_dimension
  (Set.univ : Set (BilinearFunctional V W)) is finite-dimensional ∧
    dim (Set.univ : Set (BilinearFunctional V W)) =
      dim V ⋅ dim W.
Proof
  Choose e ∈ Fin (dim V) → V such that e is a basis of V
      using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional V›
  Choose f ∈ Fin (dim W) → W such that f is a basis of W
      using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional W›
  Define evaluate = fun β : BilinearFunctional V W ↦ fun i j ↦ β (e i) (f j)
  We claim that (∀ α β : BilinearFunctional V W, evaluate (α + β) = evaluate α + evaluate β)
    Let α, β ∈ BilinearFunctional V W
    We claim that (∀ i j, evaluate (α + β) i j = (evaluate α + evaluate β) i j)
      Let i ∈ Fin (dim V)
      Let j ∈ Fin (dim W)
      By functional_add_apply, evaluate (α + β) i j = (evaluate α + evaluate β) i j
        := functional_add_apply α β (e i) (f j)
    Then the desired result holds using Arta.Almanac.Functions.equal_two_variables
      := Arta.Almanac.Functions.equal_two_variables this
  We claim that (∀ a : F, ∀ β : BilinearFunctional V W, evaluate (a • β) = a • evaluate β)
    Let a ∈ F
    Let β ∈ BilinearFunctional V W
    We claim that (∀ i j, evaluate (a • β) i j = (a • evaluate β) i j)
      Let i ∈ Fin (dim V)
      Let j ∈ Fin (dim W)
      By functional_smul_apply, evaluate (a • β) i j = (a • evaluate β) i j
        := functional_smul_apply a β (e i) (f j)
    Then the desired result holds using Arta.Almanac.Functions.equal_two_variables
      := Arta.Almanac.Functions.equal_two_variables this
  Choose R ∈ (LinearMap (BilinearFunctional V W)
      (Fin (dim V) → Fin (dim W) → F)) such that
        ∀ β : BilinearFunctional V W, R β = evaluate β
    := ⟨⟨evaluate,
      ‹∀ α β : BilinearFunctional V W, evaluate (α + β) = evaluate α + evaluate β›,
      this⟩, fun _ ↦ rfl⟩
  We claim that (R is injective)
    Let α, β ∈ BilinearFunctional V W
    Suppose R α = R β
    We have evaluate α = evaluate β
      := by
        rw [← ‹∀ β : BilinearFunctional V W, R β = evaluate β› α,
          ← ‹∀ β : BilinearFunctional V W, R β = evaluate β› β]
        exact this
    We claim that (∀ i j, α (e i) (f j) = β (e i) (f j))
      Let i ∈ Fin (dim V)
      Let j ∈ Fin (dim W)
      We have evaluate α i = evaluate β i
        := congrFun ‹evaluate α = evaluate β› i
      Then α (e i) (f j) = β (e i) (f j)
        := congrFun this j
    By bilinear_ext_on_bases, α = β, as desired
      := bilinear_ext_on_bases ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› this
  We claim that (R is surjective)
    Let A ∈ Fin (dim V) → Fin (dim W) → F
    Choose β ∈ BilinearFunctional V W such that ∀ i j, β (e i) (f j) = A i j
        using bilinear_prescribed_basis
      := bilinear_prescribed_basis ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› A
    Take β
    We have evaluate β = A using Arta.Almanac.Functions.equal_two_variables
      := Arta.Almanac.Functions.equal_two_variables ‹∀ i j, β (e i) (f j) = A i j›
    Then R β = A, as desired
      := by rw [‹∀ β : BilinearFunctional V W, R β = evaluate β› β]; exact this
  By 3.63, R is invertible
    := (invertible_iff R).mpr
      ⟨‹Injective R›, this⟩
  By finite_dimension_positive, 0 < dim V
    := finite_dimension_positive ‹IsFiniteDimensional V› ‹V ≠ {0}›
  By finite_dimension_positive, 0 < dim W
    := finite_dimension_positive ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 3.40, (Set.univ : Set (Fin (dim V) → Fin (dim W) → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin (dim V) → Fin (dim W) → F)) =
        dim V ⋅ dim W, and call this matrixDimension
    := (dim_matrix ‹0 < dim V› ‹0 < dim W›).2
  By finite_dimension_of_invertible and matrixDimension,
      (Set.univ : Set (BilinearFunctional V W)) is finite-dimensional ∧
        dim (Set.univ : Set (BilinearFunctional V W)) =
          dim (Set.univ : Set (Fin (dim V) → Fin (dim W) → F))
    := finite_dimension_of_invertible ‹IsInvertible R› matrixDimension.1
  Then the desired result holds using matrixDimension
    := ⟨this.1, this.2.trans matrixDimension.2⟩

Theorem 9.70 dim_bilinear_functionals (dimension of the vector space of bilinear functionals)
  dim (Set.univ : Set (BilinearFunctional V W)) =
    dim V ⋅ dim W.
Proof
  By bilinear_functionals_finite_dimension, the desired result holds
    := (bilinear_functionals_finite_dimension ‹IsFiniteDimensional V›
      ‹IsFiniteDimensional W› ‹V ≠ {0}› ‹W ≠ {0}›).2

end FiniteDimensional

@[reducible]
Definition 9.71 TensorSpace (tensor product of two vector spaces)
  Define TensorSpace = BilinearFunctional (Dual (V := V)) (Dual (V := W)).

Definition tensor (9.71 tensor product of two vectors)
  Let v ∈ V and w ∈ W.
  Define v ⊗ w, grouping as ⋅ does, to be the unique t ∈ TensorSpace (V := V) (W := W) such that
    ∀ φ : Dual, ∀ τ : Dual (V := W), t φ τ = φ v ⋅ τ w.
Proof of existence and uniqueness
  Define f = fun (φ : Dual) (τ : Dual (V := W)) ↦ φ v ⋅ τ w
  We claim that (∀ φ ψ : Dual, ∀ τ : Dual (V := W),
      (φ + ψ) v ⋅ τ w = φ v ⋅ τ w + ψ v ⋅ τ w)
    Let φ, ψ ∈ Dual (V := V)
    Let τ ∈ Dual (V := W)
    By map_add_apply, (φ + ψ) v ⋅ τ w = φ v ⋅ τ w + ψ v ⋅ τ w
      := by rw [map_add_apply]; ring
  We claim that (∀ a : F, ∀ φ : Dual (V := V), ∀ τ : Dual (V := W),
      (a • φ) v ⋅ τ w = a ⋅ (φ v ⋅ τ w))
    Let a ∈ F
    Let φ ∈ Dual (V := V)
    Let τ ∈ Dual (V := W)
    By map_smul_apply, (a • φ) v ⋅ τ w = a ⋅ (φ v ⋅ τ w)
      := by rw [map_smul_apply]; ring
  We claim that (∀ φ : Dual, ∀ τ σ : Dual (V := W),
      φ v ⋅ (τ + σ) w = φ v ⋅ τ w + φ v ⋅ σ w)
    Let φ ∈ Dual (V := V)
    Let τ, σ ∈ Dual (V := W)
    By map_add_apply, φ v ⋅ (τ + σ) w = φ v ⋅ τ w + φ v ⋅ σ w
      := by rw [map_add_apply]; ring
  We claim that (∀ a : F, ∀ φ : Dual, ∀ τ : Dual (F := F) (V := W),
      φ v ⋅ (a • τ) w = a ⋅ (φ v ⋅ τ w))
    Let a ∈ F
    Let φ ∈ Dual (V := V)
    Let τ ∈ Dual (V := W)
    By map_smul_apply, φ v ⋅ (a • τ) w = a ⋅ (φ v ⋅ τ w)
      := by rw [map_smul_apply]; ring
  Choose t ∈ TensorSpace (V := V) (W := W) such that
      ∀ φ : Dual, ∀ τ : Dual (V := W), t φ τ = φ v ⋅ τ w
    := ⟨⟨f,
      ‹∀ φ ψ : Dual, ∀ τ : Dual (V := W),
        (φ + ψ) v ⋅ τ w = φ v ⋅ τ w + ψ v ⋅ τ w›,
      ‹∀ a : F, ∀ φ : Dual, ∀ τ : Dual (V := W),
        (a • φ) v ⋅ τ w = a ⋅ (φ v ⋅ τ w)›,
      ‹∀ φ : Dual, ∀ τ σ : Dual (V := W),
        φ v ⋅ (τ + σ) w = φ v ⋅ τ w + φ v ⋅ σ w›, this⟩, fun _ _ ↦ rfl⟩
  Take t
  Then ∀ φ : Dual, ∀ τ : Dual (V := W), t φ τ = φ v ⋅ τ w, as desired
    := ‹∀ φ : Dual, ∀ τ : Dual (V := W), t φ τ = φ v ⋅ τ w›
  Let s ∈ TensorSpace (V := V) (W := W)
    Suppose ∀ φ : Dual, ∀ τ : Dual (V := W), s φ τ = φ v ⋅ τ w
    We claim that (∀ φ : Dual, ∀ τ : Dual (V := W), s φ τ = t φ τ)
      Let φ ∈ Dual (V := V)
      Let τ ∈ Dual (V := W)
      Then s φ τ = t φ τ
        := by
          rw [‹∀ φ : Dual, ∀ τ : Dual (V := W), s φ τ = φ v ⋅ τ w›,
            ‹∀ φ : Dual, ∀ τ : Dual (V := W), t φ τ = φ v ⋅ τ w›]
    By bilinear_functional_ext, s = t, as desired
      := bilinear_functional_ext this

Theorem 9.72 dim_tensor (dimension of the tensor product of two vector spaces)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose V ≠ {0} and W ≠ {0}.
  Then dim (Set.univ : Set (TensorSpace (V := V) (W := W))) =
    dim V ⋅ dim W.
Proof
  By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional
    := (dim_dual ‹IsFiniteDimensional V›).1
  By 3.111, (Set.univ : Set (Dual (V := W))) is finite-dimensional
    := (dim_dual ‹IsFiniteDimensional W›).1
  By dual_nonzero, (Set.univ : Set (Dual (V := V))) ≠ {0}
    := dual_nonzero ‹IsFiniteDimensional V› ‹V ≠ {0}›
  By dual_nonzero, (Set.univ : Set (Dual (V := W))) ≠ {0}
    := dual_nonzero ‹IsFiniteDimensional W› ‹W ≠ {0}›
  By 9.70,
      dim (Set.univ : Set (TensorSpace (V := V) (W := W))) =
        dim (Set.univ : Set (Dual (V := V))) ⋅
          dim (Set.univ : Set (Dual (V := W)))
    := dim_bilinear_functionals ‹IsFiniteDimensional (Set.univ : Set Dual)›
      ‹IsFiniteDimensional (Set.univ : Set (Dual (V := W)))›
      ‹(Set.univ : Set Dual) ≠ {0}› this
  By 3.111, the desired result holds
    := by rw [(dim_dual ‹IsFiniteDimensional V›).2,
      (dim_dual ‹IsFiniteDimensional W›).2] at this; exact this

Theorem 9.73 tensor_bilinear (bilinearity of tensor product)
  Let v, v₁, v₂ ∈ V and w, w₁, w₂ ∈ W and a ∈ F.
  Then the following hold:
    (additivity in the first slot) (v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w;
    (additivity in the second slot) v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂;
    (homogeneity) a • (v ⊗ w) = (a • v) ⊗ w ∧ (a • v) ⊗ w = v ⊗ (a • w).
Proof
  We claim that ((v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w)
    We claim that (∀ φ : Dual, ∀ τ : Dual (V := W),
        ((v₁ + v₂) ⊗ w) φ τ = (v₁ ⊗ w + v₂ ⊗ w) φ τ)
      Let φ ∈ Dual (V := V)
      Let τ ∈ Dual (V := W)
      By 9.71, ((v₁ + v₂) ⊗ w) φ τ
        = φ (v₁ + v₂) ⋅ τ w
          := tensor_spec (v₁ + v₂) w φ τ
        = φ v₁ ⋅ τ w + φ v₂ ⋅ τ w
          := by rw [φ.additivity]; ring
        = (v₁ ⊗ w + v₂ ⊗ w) φ τ
          := by rw [functional_add_apply, tensor_spec, tensor_spec]
    By bilinear_functional_ext, (v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w
      := bilinear_functional_ext this
  We claim that (v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂)
    We claim that (∀ φ : Dual, ∀ τ : Dual (V := W),
        (v ⊗ (w₁ + w₂)) φ τ = (v ⊗ w₁ + v ⊗ w₂) φ τ)
      Let φ ∈ Dual (V := V)
      Let τ ∈ Dual (V := W)
      By 9.71, (v ⊗ (w₁ + w₂)) φ τ
        = φ v ⋅ τ (w₁ + w₂)
          := tensor_spec v (w₁ + w₂) φ τ
        = φ v ⋅ τ w₁ + φ v ⋅ τ w₂
          := by rw [τ.additivity]; ring
        = (v ⊗ w₁ + v ⊗ w₂) φ τ
          := by rw [functional_add_apply, tensor_spec, tensor_spec]
    By bilinear_functional_ext, v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂
      := bilinear_functional_ext this
  We claim that (a • (v ⊗ w) = (a • v) ⊗ w)
    We claim that (∀ φ : Dual, ∀ τ : Dual (V := W),
        (a • (v ⊗ w)) φ τ = ((a • v) ⊗ w) φ τ)
      Let φ ∈ Dual (V := V)
      Let τ ∈ Dual (V := W)
      By 9.71, (a • (v ⊗ w)) φ τ
        = a ⋅ (φ v ⋅ τ w)
          := by rw [functional_smul_apply, tensor_spec]
        = φ (a • v) ⋅ τ w
          := by rw [φ.homogeneity]; ring
        = ((a • v) ⊗ w) φ τ
          := (tensor_spec (a • v) w φ τ).symm
    By bilinear_functional_ext, a • (v ⊗ w) = (a • v) ⊗ w
      := bilinear_functional_ext this
  We claim that ((a • v) ⊗ w = v ⊗ (a • w))
    We claim that (∀ φ : Dual, ∀ τ : Dual (V := W),
        ((a • v) ⊗ w) φ τ = (v ⊗ (a • w)) φ τ)
      Let φ ∈ Dual (V := V)
      Let τ ∈ Dual (V := W)
      By the definition of tensor, ((a • v) ⊗ w) φ τ
        = φ (a • v) ⋅ τ w
          := tensor_spec (a • v) w φ τ
        = φ v ⋅ τ (a • w)
          := by rw [φ.homogeneity, τ.homogeneity]; ring
        = (v ⊗ (a • w)) φ τ
          := (tensor_spec v (a • w) φ τ).symm
    By bilinear_functional_ext, (a • v) ⊗ w = v ⊗ (a • w)
      := bilinear_functional_ext this
  Then (v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w ∧
    v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂ ∧
    a • (v ⊗ w) = (a • v) ⊗ w ∧ (a • v) ⊗ w = v ⊗ (a • w)
    := ⟨‹(v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w›,
      ‹v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂›,
      ‹a • (v ⊗ w) = (a • v) ⊗ w›, this⟩

Definition tensorList (list of pairwise tensor products)
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Define tensorList e f = fun k : Fin (m ⋅ n) ↦
    e ((finProdFinEquiv.symm k).1) ⊗ f ((finProdFinEquiv.symm k).2).

Theorem 9.74 tensor_basis (basis of a tensor product)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose V ≠ {0} and W ≠ {0}.
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Then the following hold:
    (a) (e is linearly independent) → (f is linearly independent) → (tensorList e f) is linearly independent;
    (b) (e is a basis of V) → (f is a basis of W) →
      (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V))).
Proof
  We claim that ((e is linearly independent) → (f is linearly independent) → (tensorList e f) is linearly independent),
      and call this independence
    Suppose e is linearly independent
    Suppose f is linearly independent
    Choose φ ∈ Fin m → Dual (V := V) such that ∀ i j, φ i (e j) = if j = i then 1 else 0,
        and call this firstCoordinates using independent_dual_coordinates
      := independent_dual_coordinates ‹IsFiniteDimensional V› ‹LinIndep e›
    Choose τ ∈ Fin n → Dual (V := W) such that ∀ i j, τ i (f j) = if j = i then 1 else 0,
        and call this secondCoordinates using independent_dual_coordinates
      := independent_dual_coordinates ‹IsFiniteDimensional W› ‹LinIndep f›
    We claim that (∀ i : Fin (m ⋅ n), ∃ R : Dual (V := TensorSpace (V := V)),
        ∀ j, R (tensorList e f j) = if j = i then 1 else 0)
      Let i ∈ Fin (m ⋅ n)
      Define p = finProdFinEquiv.symm i
      Choose R ∈ Dual (V := TensorSpace (V := V) (W := W)) such that
          ∀ t : TensorSpace, R t = t (φ p.1) (τ p.2) using functional_evaluation_linear
        := functional_evaluation_linear (φ p.1) (τ p.2)
      Take R
      Let j ∈ Fin (m ⋅ n)
      Define q = finProdFinEquiv.symm j
      By tensor, R (tensorList e f j) = φ p.1 (e q.1) ⋅ τ p.2 (f q.2)
        := by
          rw [‹∀ t : TensorSpace, R t = t (φ p.1) (τ p.2)› (tensorList e f j)]
          exact tensor_spec (e q.1) (f q.2) (φ p.1) (τ p.2)
      We have R (tensorList e f j) = (if q.1 = p.1 then 1 else 0) ⋅ (if q.2 = p.2 then 1 else 0)
          using firstCoordinates and secondCoordinates
        := by rw [this, firstCoordinates p.1 q.1, secondCoordinates p.2 q.2]
      Then the desired result holds using Arta.Almanac.FiniteSums.paired_indicator
        := by rw [this]; exact Arta.Almanac.FiniteSums.paired_indicator finProdFinEquiv.symm j i
    By separating_functionals_independent, the desired result holds
      := separating_functionals_independent this
  We claim that ((e is a basis of V) → (f is a basis of W) →
      (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V))))
    Suppose e is a basis of V
    Suppose f is a basis of W
    We have (tensorList e f) is linearly independent using independence
      := independence ‹IsBasis e Set.univ›.1 ‹IsBasis f Set.univ›.1
    By 3.111, (Set.univ : Set (Dual (V := V))) is finite-dimensional
      := (dim_dual ‹IsFiniteDimensional V›).1
    By 3.111, (Set.univ : Set (Dual (V := W))) is finite-dimensional
      := (dim_dual ‹IsFiniteDimensional W›).1
    By dual_nonzero, (Set.univ : Set (Dual (V := V))) ≠ {0}
      := dual_nonzero ‹IsFiniteDimensional V› ‹V ≠ {0}›
    By dual_nonzero, (Set.univ : Set (Dual (V := W))) ≠ {0}
      := dual_nonzero ‹IsFiniteDimensional W› ‹W ≠ {0}›
    By bilinear_functionals_finite_dimension,
        (Set.univ : Set (TensorSpace (V := V) (W := W))) is finite-dimensional
      := (bilinear_functionals_finite_dimension ‹IsFiniteDimensional (Set.univ : Set Dual)›
        ‹IsFiniteDimensional (Set.univ : Set (Dual (V := W)))›
        ‹(Set.univ : Set Dual) ≠ {0}› this).1
    By 9.72 and dim_eq_length, m ⋅ n = dim (Set.univ : Set (TensorSpace (V := V) (W := W)))
      := by rw [dim_tensor ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
        ‹V ≠ {0}› ‹W ≠ {0}›,
        dim_eq_length ‹IsBasis e Set.univ›, dim_eq_length ‹IsBasis f Set.univ›]
    By 2.38, the desired result holds
      := isBasis_of_linIndep ‹IsFiniteDimensional (Set.univ : Set (TensorSpace (V := V)))›
        this ‹LinIndep (tensorList e f)›
  Then the desired result holds using independence
    := ⟨independence, this⟩

Definition 9.77 BilinearMap (bilinear map)
  Let U be a vector space over F.
  A bilinear map from V and W to U is a function Γ : V → W → U such that
    (additivity in the first slot) for all u, v ∈ V and w ∈ W, Γ (u + v) w = Γ u w + Γ v w;
    (homogeneity in the first slot) for all a ∈ F and v ∈ V and w ∈ W, Γ (a • v) w = a • Γ v w;
    (additivity in the second slot) for all v ∈ V and u, w ∈ W, Γ v (u + w) = Γ v u + Γ v w;
    (homogeneity in the second slot) for all a ∈ F and v ∈ V and w ∈ W, Γ v (a • w) = a • Γ v w.

Theorem bilinear_map_ext
  Let U be a vector space over F.
  Let Γ, Δ ∈ BilinearMap (V := V) (W := W) U.
  Suppose ∀ v : V, ∀ w : W, Γ v w = Δ v w.
  Then Γ = Δ.
Proof
  We have Γ.toFun = Δ.toFun using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables ‹∀ v : V, ∀ w : W, Γ v w = Δ v w›
  Then Γ = Δ
    := (BilinearMap.mk.injEq Γ.toFun Γ.additivity_in_the_first_slot Γ.homogeneity_in_the_first_slot
      Γ.additivity_in_the_second_slot Γ.homogeneity_in_the_second_slot
      Δ.toFun Δ.additivity_in_the_first_slot Δ.homogeneity_in_the_first_slot
      Δ.additivity_in_the_second_slot Δ.homogeneity_in_the_second_slot).mpr this

Theorem bilinear_map_basis_expansion
  Let U be a vector space over F.
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V.
  Suppose f is a basis of W.
  Let β ∈ BilinearMap (V := V) (W := W) U and v ∈ V and w ∈ W.
  Then β v w = ∑ i, dualBasis e i v • ∑ j, dualBasis f j w • β (e i) (f j).
Proof
  Define a = fun i ↦ dualBasis e i v
  Define b = fun j ↦ dualBasis f j w
  By 3.114, v = ∑ i, a i • e i
    := dualBasis_coefficients ‹IsBasis e Set.univ› v
  By bilinear_function_left_combination, β v w = ∑ i, a i • β (e i) w
    := by
      rw [this]
      exact bilinear_function_left_combination β.additivity_in_the_first_slot β.homogeneity_in_the_first_slot e a w
  By 3.114, w = ∑ j, b j • f j
    := dualBasis_coefficients ‹IsBasis f Set.univ› w
  We claim that (∀ i, a i • β (e i) w = a i • ∑ j, b j • β (e i) (f j))
    Let i ∈ Fin m
    By bilinear_function_right_combination, β (e i) w = ∑ j, b j • β (e i) (f j)
      := by
        rw [‹w = ∑ j, b j • f j›]
        exact bilinear_function_right_combination β.additivity_in_the_second_slot
          β.homogeneity_in_the_second_slot f b (e i)
    Then a i • β (e i) w = a i • ∑ j, b j • β (e i) (f j)
      := congrArg (fun c : U ↦ a i • c) this
  Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
    := by
      rw [‹β v w = ∑ i, a i • β (e i) w›]
      exact Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)

Theorem bilinear_map_ext_on_bases
  Let U be a vector space over F.
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V.
  Suppose f is a basis of W.
  Let α, β ∈ BilinearMap (V := V) (W := W) U.
  Suppose ∀ i j, α (e i) (f j) = β (e i) (f j).
  Then α = β.
Proof
  We claim that (∀ v : V, ∀ w : W, α v w = β v w)
    Let v ∈ V
    Let w ∈ W
    Define a = fun i ↦ dualBasis e i v
    Define b = fun j ↦ dualBasis f j w
    We claim that (∀ i, ∑ j, b j • α (e i) (f j) = ∑ j, b j • β (e i) (f j))
      Let i ∈ Fin m
      We claim that (∀ j, b j • α (e i) (f j) = b j • β (e i) (f j))
        Let j ∈ Fin n
        Because ∀ r s, α (e r) (f s) = β (e r) (f s), b j • α (e i) (f j) = b j • β (e i) (f j)
          := by rw [‹∀ r s, α (e r) (f s) = β (e r) (f s)› i j]
      Then the desired result holds using Arta.Almanac.FiniteSums.sum_equal
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    We claim that (∀ i, a i • (∑ j, b j • α (e i) (f j)) = a i • (∑ j, b j • β (e i) (f j)))
      Let i ∈ Fin m
      Because for every l, ∑ j, b j • α (e l) (f j) = ∑ j, b j • β (e l) (f j),
        a i • (∑ j, b j • α (e i) (f j)) = a i • (∑ j, b j • β (e i) (f j))
        := by rw [‹∀ i, ∑ j, b j • α (e i) (f j) = ∑ j, b j • β (e i) (f j)› i]
    We have (∑ i, a i • ∑ j, b j • α (e i) (f j)) = ∑ i, a i • ∑ j, b j • β (e i) (f j)
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By bilinear_map_basis_expansion, α v w = β v w
      := by
        rw [bilinear_map_basis_expansion ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› α v w,
          bilinear_map_basis_expansion ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› β v w]
        exact this
  By bilinear_map_ext, the desired result holds
    := bilinear_map_ext this

Theorem tensor_composition
  Let U be a vector space over F.
  Let T be a linear map from (TensorSpace (V := V) (W := W)) to U.
  Then ∃! Γ : BilinearMap (V := V) (W := W) U, ∀ v : V, ∀ w : W, Γ v w = T (v ⊗ w).
Proof
  Define evaluate = fun (v : V) (w : W) ↦ T (v ⊗ w)
  We claim that (∀ u v : V, ∀ w : W, evaluate (u + v) w = evaluate u w + evaluate v w)
    Let u, v ∈ V
    Let w ∈ W
    By 9.73, (u + v) ⊗ w = u ⊗ w + v ⊗ w
      := (tensor_bilinear u u v w w w 1).1
    Then T ((u + v) ⊗ w) = T (u ⊗ w) + T (v ⊗ w), as desired
      := by rw [this, T.additivity]
  We claim that (∀ a : F, ∀ v : V, ∀ w : W, evaluate (a • v) w = a • evaluate v w)
    Let a ∈ F
    Let v ∈ V
    Let w ∈ W
    By 9.73, (a • v) ⊗ w = a • (v ⊗ w)
      := (tensor_bilinear v v v w w w a).2.2.1.symm
    Then T ((a • v) ⊗ w) = a • T (v ⊗ w), as desired
      := by rw [this, T.homogeneity]
  We claim that (∀ v : V, ∀ u w : W, evaluate v (u + w) = evaluate v u + evaluate v w)
    Let v ∈ V
    Let u, w ∈ W
    By 9.73, v ⊗ (u + w) = v ⊗ u + v ⊗ w
      := (tensor_bilinear v v v u u w 1).2.1
    Then T (v ⊗ (u + w)) = T (v ⊗ u) + T (v ⊗ w), as desired
      := by rw [this, T.additivity]
  We claim that (∀ a : F, ∀ v : V, ∀ w : W, evaluate v (a • w) = a • evaluate v w)
    Let a ∈ F
    Let v ∈ V
    Let w ∈ W
    By 9.73, a • (v ⊗ w) = (a • v) ⊗ w ∧ (a • v) ⊗ w = v ⊗ (a • w)
      := (tensor_bilinear v v v w w w a).2.2
    Hence v ⊗ (a • w) = a • (v ⊗ w)
      := by rw [this.1]; exact this.2.symm
    Then T (v ⊗ (a • w)) = a • T (v ⊗ w), as desired
      := by rw [this, T.homogeneity]
  Choose Γ ∈ BilinearMap (V := V) (W := W) U such that ∀ v : V, ∀ w : W, Γ v w = evaluate v w
    := ⟨⟨evaluate,
      ‹∀ u v : V, ∀ w : W, evaluate (u + v) w = evaluate u w + evaluate v w›,
      ‹∀ a : F, ∀ v : V, ∀ w : W, evaluate (a • v) w = a • evaluate v w›,
      ‹∀ v : V, ∀ u w : W, evaluate v (u + w) = evaluate v u + evaluate v w›, this⟩, fun _ _ ↦ rfl⟩
  Take Γ
  Then ∀ v : V, ∀ w : W, Γ v w = evaluate v w, as desired
    := ‹∀ v : V, ∀ w : W, Γ v w = evaluate v w›
  Let Δ ∈ BilinearMap (V := V) (W := W) U
    Suppose ∀ v : V, ∀ w : W, Δ v w = evaluate v w
    We claim that (∀ v : V, ∀ w : W, Δ v w = Γ v w)
      Let v ∈ V
      Let w ∈ W
      We have Δ v w
        = evaluate v w
          := ‹∀ v : V, ∀ w : W, Δ v w = evaluate v w› v w
        = Γ v w
          := (‹∀ v : V, ∀ w : W, Γ v w = evaluate v w› v w).symm
    By bilinear_map_ext, the desired result holds
      := bilinear_map_ext this

Theorem tensorList_pair
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W and i ∈ Fin m and j ∈ Fin n.
  Then tensorList e f (finProdFinEquiv (i, j)) = e i ⊗ f j.
Proof
  We have finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) using Arta.Almanac.FiniteSets.inverse_apply
    := Arta.Almanac.FiniteSets.inverse_apply finProdFinEquiv (i, j)
  Then tensorList e f (finProdFinEquiv (i, j)) = e i ⊗ f j
    := by simp only [tensorList, this]

Theorem 9.79 tensor_universal_property (converting bilinear maps to linear maps)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose V ≠ {0} and W ≠ {0}.
  Let U be a vector space over F.
  Then the following hold:
    (a) ∀ Γ : BilinearMap U,
      ∃! R : LinearMap (TensorSpace (V := V) (W := W)) U,
        ∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w;
    (b) ∀ T : LinearMap (TensorSpace (V := V)) U,
      ∃! Γ : BilinearMap (V := V) (W := W) U,
        ∀ v : V, ∀ w : W, Γ v w = T (v ⊗ w).
Proof
  We claim that (∀ Γ : BilinearMap U,
      ∃! R : LinearMap (TensorSpace (V := V) (W := W)) U,
        ∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w)
    Let Γ ∈ BilinearMap (V := V) (W := W) U
    Choose e ∈ Fin (dim V) → V such that e is a basis of V
        using basis_at_dimension
      := basis_at_dimension ‹IsFiniteDimensional V›
    Choose f ∈ Fin (dim W) → W such that f is a basis of W
        using basis_at_dimension
      := basis_at_dimension ‹IsFiniteDimensional W›
    By 9.74, (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V)))
      := (tensor_basis ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
        ‹V ≠ {0}› ‹W ≠ {0}› e f).2 ‹IsBasis e Set.univ› ‹IsBasis f Set.univ›
    Define images = fun k ↦ Γ (e (finProdFinEquiv.symm k).1) (f (finProdFinEquiv.symm k).2)
    By 3.4, ∃! R : LinearMap (TensorSpace (V := V) (W := W)) U,
        ∀ k, R (tensorList e f k) = images k
      := linear_map_lemma images this
    Choose R ∈ LinearMap (TensorSpace (V := V) (W := W)) U such that
        ∀ k, R (tensorList e f k) = images k using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (∀ i j, R (e i ⊗ f j) = Γ (e i) (f j))
      Let i ∈ Fin (dim V)
      Let j ∈ Fin (dim W)
      We have R (tensorList e f (finProdFinEquiv (i, j))) = images (finProdFinEquiv (i, j))
        := ‹∀ k, R (tensorList e f k) = images k› (finProdFinEquiv (i, j))
      By tensorList_pair, R (e i ⊗ f j) = images (finProdFinEquiv (i, j))
        := by rw [tensorList_pair] at this; exact this
      We have images (finProdFinEquiv (i, j)) = Γ (e i) (f j) using Arta.Almanac.FiniteSets.inverse_apply
        := by simp only [images, Arta.Almanac.FiniteSets.inverse_apply]
      Then R (e i ⊗ f j) = Γ (e i) (f j)
        := ‹R (e i ⊗ f j) = images (finProdFinEquiv (i, j))›.trans this
    By tensor_composition, ∃! Δ : BilinearMap (V := V) (W := W) U,
        ∀ v : V, ∀ w : W, Δ v w = R (v ⊗ w)
      := tensor_composition R
    Choose Δ ∈ BilinearMap (V := V) (W := W) U such that
        ∀ v : V, ∀ w : W, Δ v w = R (v ⊗ w) using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (∀ i j, Δ (e i) (f j) = Γ (e i) (f j))
      Let i ∈ Fin (dim V)
      Let j ∈ Fin (dim W)
      We have Δ (e i) (f j)
        = R (e i ⊗ f j)
          := ‹∀ v : V, ∀ w : W, Δ v w = R (v ⊗ w)› (e i) (f j)
        = Γ (e i) (f j)
          := ‹∀ i j, R (e i ⊗ f j) = Γ (e i) (f j)› i j
    By bilinear_map_ext_on_bases, Δ = Γ
      := bilinear_map_ext_on_bases ‹IsBasis e Set.univ› ‹IsBasis f Set.univ› this
    We claim that (∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w)
      Let v ∈ V
      Let w ∈ W
      We have R (v ⊗ w)
        = Δ v w
          := (‹∀ v : V, ∀ w : W, Δ v w = R (v ⊗ w)› v w).symm
        = Γ v w
          := by rw [‹Δ = Γ›]
    Take R
    Then ∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w, as desired
      := ‹∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w›
    Let S ∈ LinearMap (TensorSpace (V := V) (W := W)) U
      Suppose ∀ v : V, ∀ w : W, S (v ⊗ w) = Γ v w
      We claim that (∀ k, S (tensorList e f k) = R (tensorList e f k))
        Let k ∈ Fin (dim V ⋅ dim W)
        Define p = finProdFinEquiv.symm k
        We have tensorList e f k = e p.1 ⊗ f p.2
          := rfl
        Then S (tensorList e f k) = R (tensorList e f k)
          := by
            rw [this, ‹∀ v : V, ∀ w : W, S (v ⊗ w) = Γ v w›, ‹∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w›]
      By maps_agree_on_basis, S = R, as desired
        := maps_agree_on_basis ‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)› this
  We claim that (∀ T : LinearMap (TensorSpace (V := V)) U,
      ∃! Γ : BilinearMap (V := V) (W := W) U,
        ∀ v : V, ∀ w : W, Γ v w = T (v ⊗ w))
    Let T ∈ LinearMap (TensorSpace (V := V) (W := W)) U
    By tensor_composition, the desired result holds
      := tensor_composition T
  Then (∀ Γ : BilinearMap U, ∃! R : LinearMap TensorSpace U,
      ∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w) ∧
    (∀ T : LinearMap TensorSpace U, ∃! Γ : BilinearMap U,
      ∀ v : V, ∀ w : W, Γ v w = T (v ⊗ w))
    := ⟨‹∀ Γ : BilinearMap U,
      ∃! R : LinearMap TensorSpace U,
        ∀ v : V, ∀ w : W, R (v ⊗ w) = Γ v w›, this⟩

open Corpus.Axler hiding Injective Surjective
open Arta.Almanac.Functions

Theorem basis_coordinate_map
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then ∃ T : LinearMap V (Fin n → F),
    (∀ v : V, ∀ k, T v k = dualBasis e k v) ∧ (T is injective).
Proof
  Define coordinates = fun (v : V) (k : Fin n) ↦ dualBasis e k v
  We claim that (∀ u v : V, coordinates (u + v) = coordinates u + coordinates v)
    Let u, v ∈ V
    We have ∀ k, coordinates (u + v) k = (coordinates u + coordinates v) k
      := fun k ↦ (dualBasis e k).additivity u v
    Then coordinates (u + v) = coordinates u + coordinates v
      := funext this
  We claim that (∀ a : F, ∀ v : V, coordinates (a • v) = a • coordinates v)
    Let a ∈ F
    Let v ∈ V
    We have ∀ k, coordinates (a • v) k = (a • coordinates v) k
      := fun k ↦ (dualBasis e k).homogeneity a v
    Then coordinates (a • v) = a • coordinates v
      := funext this
  Choose T ∈ LinearMap V (Fin n → F) such that ∀ v : V, ∀ k, T v k = dualBasis e k v
    := ⟨⟨coordinates, ‹∀ u v : V, coordinates (u + v) = coordinates u + coordinates v›, this⟩, fun _ _ ↦ rfl⟩
  We claim that (T is injective)
    Let u, v ∈ V
    Suppose T u = T v
    We claim that (∀ k, dualBasis e k u = dualBasis e k v)
      Let k ∈ Fin n
      We have dualBasis e k u
        = T u k
          := (‹∀ v : V, ∀ k, T v k = dualBasis e k v› u k).symm
        = T v k
          := congrFun ‹T u = T v› k
        = dualBasis e k v
          := ‹∀ v : V, ∀ k, T v k = dualBasis e k v› v k
    Define reconstruct = fun a : Fin n → F ↦ ∑ k, a k • e k
    We have (fun k ↦ dualBasis e k u) = (fun k ↦ dualBasis e k v)
      := funext this
    Hence reconstruct (fun k ↦ dualBasis e k u) = reconstruct (fun k ↦ dualBasis e k v)
      := congrArg reconstruct this
    By 3.114, u = v, as desired
      := by
        rw [dualBasis_coefficients ‹IsBasis e Set.univ› u, dualBasis_coefficients ‹IsBasis e Set.univ› v]
        exact this
  Take T
  Then (for every v ∈ V and every k ∈ Fin n, T v k = dualBasis e k v) ∧ T is injective, as desired
    := ⟨‹∀ v : V, ∀ k, T v k = dualBasis e k v›, this⟩

Theorem inner_product_pullback
  Let T be a linear map from V to W.
  Suppose T is injective.
  Let p : W → W → F.
  Suppose p is an inner product on W.
  Then (fun u v : V ↦ p (T u) (T v)) is an inner product on V.
Proof
  We claim that (∀ v : V, p (T v) (T v) = 0 ↔ v = 0)
    Let v ∈ V
    First suppose p (T v) (T v) = 0
      We have T v = 0
        := (‹IsInnerProduct p›.2.1 (T v)).mp ‹p (T v) (T v) = 0›
      By 3.10, T v = T 0
        := by rw [this, linear_map_zero T]
      Then v = 0, as desired
        := ‹Function.Injective T› this
    Conversely, suppose v = 0
      By 3.10, T v = 0
        := by rw [‹v = 0›]; exact linear_map_zero T
      Then p (T v) (T v) = 0, as desired
        := (‹IsInnerProduct p›.2.1 (T v)).mpr this
  We claim that (∀ u v w : V, p (T (u + v)) (T w) = p (T u) (T w) + p (T v) (T w))
    Let u, v, w ∈ V
    We have T (u + v) = T u + T v
      := T.additivity u v
    Hence p (T (u + v)) (T w)
      = p (T u + T v) (T w)
        := by rw [this]
      = p (T u) (T w) + p (T v) (T w)
        := ‹IsInnerProduct p›.2.2.1 (T u) (T v) (T w)
  We claim that (∀ a : F, ∀ u v : V, p (T (a • u)) (T v) = a ⋅ p (T u) (T v))
    Let a ∈ F
    Let u, v ∈ V
    We have T (a • u) = a • T u
      := T.homogeneity a u
    Hence p (T (a • u)) (T v)
      = p (a • T u) (T v)
        := by rw [this]
      = a ⋅ p (T u) (T v)
        := ‹IsInnerProduct p›.2.2.2.1 a (T u) (T v)
  We claim that (∀ v : V, im (p (T v) (T v)) = 0 ∧ 0 ≤ re (p (T v) (T v)))
    Let v ∈ V
    Because p is an inner product on W, im (p (T v) (T v)) = 0 ∧ 0 ≤ re (p (T v) (T v))
      := ‹IsInnerProduct p›.1 (T v)
  We claim that (∀ u v : V, p (T u) (T v) = star (p (T v) (T u)))
    Let u, v ∈ V
    Because p is an inner product on W, p (T u) (T v) = star (p (T v) (T u))
      := ‹IsInnerProduct p›.2.2.2.2 (T u) (T v)
  Hence (fun u v : V ↦ p (T u) (T v)) is an inner product on V
    := ⟨‹∀ v : V, im (p (T v) (T v)) = 0 ∧ 0 ≤ re (p (T v) (T v))›,
      ‹∀ v : V, p (T v) (T v) = 0 ↔ v = 0›,
      ‹∀ u v w : V, p (T (u + v)) (T w) = p (T u) (T w) + p (T v) (T w)›,
      ‹∀ a : F, ∀ u v : V, p (T (a • u)) (T v) = a ⋅ p (T u) (T v)›, this⟩

Theorem basis_coordinate_inner_product
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Then (fun u v : V ↦ ∑ k, dualBasis e k u ⋅ star (dualBasis e k v)) is an inner product on V.
Proof
  Choose T ∈ LinearMap V (Fin n → F) such that
      (∀ v : V, ∀ k, T v k = dualBasis e k v) ∧ (T is injective) using basis_coordinate_map
    := basis_coordinate_map ‹IsBasis e Set.univ›
  By 6.3, (fun x y : Fin n → F ↦ ∑ k, x k ⋅ star (y k)) is an inner product on (Fin n → F)
    := euclidean_isInnerProduct n
  By inner_product_pullback, (fun u v : V ↦ ∑ k, T u k ⋅ star (T v k)) is an inner product on V, and call this pulledInner
    := inner_product_pullback ‹(∀ v : V, ∀ k, T v k = dualBasis e k v) ∧ Function.Injective T›.2 this
  Define coordinates = fun (v : V) (k : Fin n) ↦ dualBasis e k v
  We have T.toFun = coordinates using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables ‹(∀ v : V, ∀ k, T v k = dualBasis e k v) ∧ Function.Injective T›.1
  Then the desired result holds using pulledInner
    := by rw [this] at pulledInner; exact pulledInner

Theorem inner_product_first_expansion
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Let p : V → V → F.
  Suppose (p) is an inner product on V.
  Let u, v ∈ V.
  Then p u v = ∑ k, dualBasis e k u ⋅ p (e k) v.
Proof
  By bilinear_function_left_combination, p (∑ k, dualBasis e k u • e k) v =
      ∑ k, dualBasis e k u ⋅ p (e k) v
    := bilinear_function_left_combination ‹IsInnerProduct p›.2.2.1 ‹IsInnerProduct p›.2.2.2.1
      e (fun k ↦ dualBasis e k u) v
  By 3.114, the desired result holds
    := by rw [← dualBasis_coefficients ‹IsBasis e Set.univ› u] at this; exact this

Theorem inner_product_ext_on_basis
  Let n ∈ ℕ and e : Fin n → V.
  Suppose e is a basis of V.
  Let p, q : V → V → F.
  Suppose (p) is an inner product on V and (q) is an inner product on V.
  Suppose ∀ i j, p (e i) (e j) = q (e i) (e j).
  Then p = q.
Proof
  We claim that (∀ u : V, ∀ j, p u (e j) = q u (e j))
    Let u ∈ V
    Let j ∈ Fin n
    We claim that (∀ i, dualBasis e i u ⋅ p (e i) (e j) = dualBasis e i u ⋅ q (e i) (e j))
      Let i ∈ Fin n
      Because ∀ r s, p (e r) (e s) = q (e r) (e s), dualBasis e i u ⋅ p (e i) (e j) = dualBasis e i u ⋅ q (e i) (e j)
        := by rw [‹∀ r s, p (e r) (e s) = q (e r) (e s)› i j]
    We have (∑ i, dualBasis e i u ⋅ p (e i) (e j)) = ∑ i, dualBasis e i u ⋅ q (e i) (e j)
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By inner_product_first_expansion, the desired result holds
      := by
        rw [inner_product_first_expansion ‹IsBasis e Set.univ› ‹IsInnerProduct p› u (e j),
          inner_product_first_expansion ‹IsBasis e Set.univ› ‹IsInnerProduct q› u (e j)]
        exact this
  We claim that (∀ v : V, ∀ i, p (e i) v = q (e i) v)
    Let v ∈ V
    Let i ∈ Fin n
    We have p (e i) v
      = star (p v (e i)), since (p) is an inner product on V
        := ‹IsInnerProduct p›.2.2.2.2 (e i) v
      = star (q v (e i))
        := by rw [‹∀ u : V, ∀ j, p u (e j) = q u (e j)› v i]
      = q (e i) v, since (q) is an inner product on V
        := (‹IsInnerProduct q›.2.2.2.2 (e i) v).symm
  We claim that (∀ u v : V, p u v = q u v)
    Let u, v ∈ V
    We claim that (∀ i, dualBasis e i u ⋅ p (e i) v = dualBasis e i u ⋅ q (e i) v)
      Let i ∈ Fin n
      Because for every x ∈ V and every j, p (e j) x = q (e j) x, dualBasis e i u ⋅ p (e i) v = dualBasis e i u ⋅ q (e i) v
        := by rw [‹∀ v : V, ∀ i, p (e i) v = q (e i) v› v i]
    We have (∑ i, dualBasis e i u ⋅ p (e i) v) = ∑ i, dualBasis e i u ⋅ q (e i) v
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    By inner_product_first_expansion, the desired result holds
      := by
        rw [inner_product_first_expansion ‹IsBasis e Set.univ› ‹IsInnerProduct p› u v,
          inner_product_first_expansion ‹IsBasis e Set.univ› ‹IsInnerProduct q› u v]
        exact this
  Then the desired result holds using Arta.Almanac.Functions.equal_two_variables
    := Arta.Almanac.Functions.equal_two_variables this

Theorem tensor_basis_coordinates
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose V ≠ {0} and W ≠ {0}.
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose e is a basis of V and f is a basis of W.
  Let k ∈ Fin (m ⋅ n) and v ∈ V and w ∈ W.
  Then dualBasis (tensorList e f) k (v ⊗ w) =
    dualBasis e (finProdFinEquiv.symm k).1 v ⋅ dualBasis f (finProdFinEquiv.symm k).2 w.
Proof
  Define index = finProdFinEquiv.symm k
  By 9.74, (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V)))
    := (tensor_basis ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
      ‹V ≠ {0}› ‹W ≠ {0}› e f).2 ‹IsBasis e Set.univ› ‹IsBasis f Set.univ›
  Choose R ∈ LinearMap (TensorSpace (V := V) (W := W)) F such that
      ∀ β : TensorSpace, R β = β (dualBasis e index.1) (dualBasis f index.2)
      using functional_evaluation_linear
    := functional_evaluation_linear (dualBasis e index.1) (dualBasis f index.2)
  We claim that (∀ l, R (tensorList e f l) = dualBasis (tensorList e f) k (tensorList e f l))
    Let l ∈ Fin (m ⋅ n)
    Define pair = finProdFinEquiv.symm l
    We have R (tensorList e f l) = (tensorList e f l) (dualBasis e index.1) (dualBasis f index.2)
      := ‹∀ β : TensorSpace, R β = β (dualBasis e index.1) (dualBasis f index.2)› (tensorList e f l)
    By 9.71, R (tensorList e f l) = dualBasis e index.1 (e pair.1) ⋅ dualBasis f index.2 (f pair.2)
      := by rw [this]; exact tensor_spec (e pair.1) (f pair.2) (dualBasis e index.1) (dualBasis f index.2)
    By 3.112, R (tensorList e f l) = (if pair.1 = index.1 then 1 else 0) ⋅ (if pair.2 = index.2 then 1 else 0)
      := by rw [this, (dualBasis_spec e).1 ‹IsBasis e Set.univ›, (dualBasis_spec f).1 ‹IsBasis f Set.univ›]
    We have R (tensorList e f l) = if l = k then 1 else 0 using Arta.Almanac.FiniteSums.paired_indicator
      := by rw [this]; exact Arta.Almanac.FiniteSums.paired_indicator finProdFinEquiv.symm l k
    By 3.112, the desired result holds
      := by
        rw [this, (dualBasis_spec (tensorList e f)).1
          ‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)› k l]
  By maps_agree_on_basis, R = dualBasis (tensorList e f) k
    := maps_agree_on_basis ‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)› this
  We have R (v ⊗ w) = (v ⊗ w) (dualBasis e index.1) (dualBasis f index.2)
    := ‹∀ β : TensorSpace, R β = β (dualBasis e index.1) (dualBasis f index.2)› (v ⊗ w)
  By 9.71, the desired result holds
    := by
      rw [← ‹R = dualBasis (tensorList e f) k›, this]
      exact tensor_spec v w (dualBasis e index.1) (dualBasis f index.2)

Theorem orthonormal_basis_coordinates
  Let V be an inner product space over F.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis V e.
  Let v ∈ V and k ∈ Fin n.
  Then dualBasis e k v = ⟪v, e k⟫.
Proof
  Define a = fun j ↦ dualBasis e j v
  Define b = fun j ↦ ⟪v, e j⟫
  By 3.114, v = ∑ j, a j • e j
    := dualBasis_coefficients ‹IsOrthonormalBasis V e›.2 v
  By 6.30, v = ∑ j, b j • e j
    := (orthonormal_expansion v v ‹IsOrthonormalBasis V e›).1
  By 2.28, ∃! c : Fin n → F, v = ∑ j, c j • e j
    := (isBasis_iff_unique e).mp ‹IsOrthonormalBasis V e›.2 v
  By Arta.Almanac.Logic.unique_equal, a = b
    := Arta.Almanac.Logic.unique_equal this ‹v = ∑ j, a j • e j› ‹v = ∑ j, b j • e j›
  Then dualBasis e k v = ⟪v, e k⟫
    := congrFun this k

Theorem orthonormal_coordinate_inner_product
  Let V be an inner product space over F.
  Let n ∈ ℕ and e : Fin n → V.
  Suppose IsOrthonormalBasis V e.
  Let u, v ∈ V.
  Then (∑ k, dualBasis e k u ⋅ star (dualBasis e k v)) = ⟪u, v⟫.
Proof
  We claim that (∀ k, dualBasis e k u ⋅ star (dualBasis e k v) = ⟪u, e k⟫ ⋅ star ⟪v, e k⟫)
    Let k ∈ Fin n
    By orthonormal_basis_coordinates, the desired result holds
      := by rw [orthonormal_basis_coordinates ‹IsOrthonormalBasis V e›,
        orthonormal_basis_coordinates ‹IsOrthonormalBasis V e›]
  We have (∑ k, dualBasis e k u ⋅ star (dualBasis e k v)) = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
  By 6.30, the desired result holds
    := by rw [this]; exact (orthonormal_expansion u v ‹IsOrthonormalBasis V e›).2.2.symm

Theorem dual_zero_space
  Suppose V = {0}.
  Then ∀ φ : Dual (V := V), φ = 0.
Proof
  Let φ ∈ Dual (V := V)
  We claim that (∀ v : V, φ v = (0 : Dual) v)
    Let v ∈ V
    By Arta.Almanac.Sets.equal_singleton, (0 : V) ∈ Set.univ ∧ ∀ x ∈ V, x = 0
      := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mp ‹V = {0}›
    Hence v = 0
      := this.2 v True.intro
    By 3.10 and map_zero_apply, the desired result holds
      := by rw [map_zero_apply, this]; exact linear_map_zero φ
  By linear_map_ext, the desired result holds
    := linear_map_ext this

Theorem tensor_zero_space
  Suppose V = {0} ∨ W = {0}.
  Then ∀ β : TensorSpace (V := V) (W := W), β = 0.
Proof
  Let β ∈ TensorSpace (V := V) (W := W)
  We claim that (∀ φ : Dual, ∀ τ : Dual (V := W), β φ τ = 0)
    Let φ ∈ Dual (V := V)
    Let τ ∈ Dual (V := W)
    We consider the cases of V = {0}
    Case V = {0}
      By dual_zero_space, φ = 0
        := dual_zero_space ‹V = {0}› φ
      We have β ((0 : F) • φ) τ = 0 ⋅ β φ τ
        := β.homogeneity_in_the_first_slot 0 φ τ
      We have β 0 τ = 0 using zero_smul and Arta.Almanac.RealOrComplex.zero_mul
        := by rw [zero_smul, Arta.Almanac.RealOrComplex.zero_mul] at this; exact this
      Then β φ τ = 0
        := by rw [‹φ = 0›]; exact this
    Case V ≠ {0}
      We have W = {0}
        := by inspection
      By dual_zero_space, τ = 0
        := dual_zero_space ‹W = {0}› τ
      We have β φ ((0 : F) • τ) = 0 ⋅ β φ τ
        := β.homogeneity_in_the_second_slot 0 φ τ
      We have β φ 0 = 0 using zero_smul and Arta.Almanac.RealOrComplex.zero_mul
        := by rw [zero_smul, Arta.Almanac.RealOrComplex.zero_mul] at this; exact this
      Then β φ τ = 0
        := by rw [‹τ = 0›]; exact this
  We claim that (∀ φ : Dual, ∀ τ : Dual (V := W),
      β φ τ = (0 : TensorSpace (V := V)) φ τ)
    Let φ ∈ Dual (V := V)
    Let τ ∈ Dual (V := W)
    By functional_zero_apply, (0 : TensorSpace (V := V)) φ τ = 0
      := functional_zero_apply φ τ
    Then β φ τ = (0 : TensorSpace (V := V)) φ τ
      := by rw [this]; exact ‹∀ φ : Dual, ∀ τ : Dual (V := W), β φ τ = 0› φ τ
  By bilinear_functional_ext, the desired result holds
    := bilinear_functional_ext this

Theorem zero_space_inner_product
  Suppose ∀ v : V, v = 0.
  Then (fun _ _ : V ↦ (0 : F)) is an inner product on V.
Proof
  We have im (0 : F) = 0 ∧ 0 ≤ re (0 : F) using imaginary_part_zero and real_part_zero
    := by rw [imaginary_part_zero, real_part_zero]; norm_num
  We claim that (∀ v : V, (0 : F) = 0 ↔ v = 0)
    Let v ∈ V
    Because for every x ∈ V, x = 0, (0 : F) = 0 ↔ v = 0
      := ⟨fun _ ↦ ‹∀ v : V, v = 0› v, fun _ ↦ rfl⟩
  We claim that (∀ u v w : V, (0 : F) = 0 + 0)
    Let u, v, w ∈ V
    By addition_zero, (0 : F) = 0 + 0
      := (addition_zero (0 : F)).symm
  We claim that (∀ a : F, ∀ u v : V, 0 = a ⋅ 0)
    Let a ∈ F
    Let u, v ∈ V
    By 1.31, 0 = a ⋅ 0
      := (smul_zero (V := F) a).symm
  We have 0 = star (0 : F) using Arta.Almanac.RealOrComplex.conjugate_zero
    := Arta.Almanac.RealOrComplex.conjugate_zero.symm
  Hence (fun _ _ : V ↦ (0 : F)) is an inner product on V
    := ⟨fun _ ↦ ‹im (0 : F) = 0 ∧ 0 ≤ re (0 : F)›,
      ‹∀ v : V, (0 : F) = 0 ↔ v = 0›,
      ‹∀ u v w : V, (0 : F) = 0 + 0›,
      ‹∀ a : F, ∀ u v : V, 0 = a ⋅ 0›, fun _ _ ↦ this⟩

section InnerProducts

Throughout, let V be an inner product space over F.
Throughout, let W be an inner product space over F.
Throughout, suppose V is finite-dimensional.
Throughout, suppose W is finite-dimensional.
Throughout, suppose V ≠ {0}.
Throughout, suppose W ≠ {0}.

Theorem 9.80 tensor_inner_exists_unique (inner product on the tensor product)
  ∃! p : TensorSpace → TensorSpace (V := V) → F,
    (p is an inner product on (TensorSpace (F := F) (V := V) (W := W))) ∧
    ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫.
Proof
  Choose m ∈ ℕ such that ∃ e : Fin m → V,
      IsOrthonormalBasis V e using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional V›
  Choose e ∈ Fin m → V such that IsOrthonormalBasis V e
    := this
  Choose n ∈ ℕ such that ∃ f : Fin n → W,
      IsOrthonormalBasis W f using 6.35
    := exists_orthonormalBasis ‹IsFiniteDimensional W›
  Choose f ∈ Fin n → W such that IsOrthonormalBasis W f
    := this
  By 9.74, (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V)))
    := (tensor_basis ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
      ‹V ≠ {0}› ‹W ≠ {0}› e f).2
      ‹IsOrthonormalBasis V e›.2
      ‹IsOrthonormalBasis W f›.2
  Define p = fun u v : TensorSpace ↦
    ∑ k, dualBasis (tensorList e f) k u ⋅ star (dualBasis (tensorList e f) k v)
  By basis_coordinate_inner_product, p is an inner product on (TensorSpace (V := V) (W := W))
    := basis_coordinate_inner_product ‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)›
  We claim that (∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫)
    Let v, u ∈ V
    Let w, x ∈ W
    Define a = fun i ↦ dualBasis e i v ⋅ star (dualBasis e i u)
    Define b = fun j ↦ dualBasis f j w ⋅ star (dualBasis f j x)
    We claim that (∀ k, dualBasis (tensorList e f) k (v ⊗ w) ⋅ star (dualBasis (tensorList e f) k (u ⊗ x)) =
        a (finProdFinEquiv.symm k).1 ⋅ b (finProdFinEquiv.symm k).2)
      Let k ∈ Fin (m ⋅ n)
      Define index = finProdFinEquiv.symm k
      By tensor_basis_coordinates, dualBasis (tensorList e f) k (v ⊗ w) = dualBasis e index.1 v ⋅ dualBasis f index.2 w
        := tensor_basis_coordinates ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
          ‹V ≠ {0}› ‹W ≠ {0}›
          ‹IsOrthonormalBasis V e›.2
          ‹IsOrthonormalBasis W f›.2 k v w
      By tensor_basis_coordinates, dualBasis (tensorList e f) k (u ⊗ x) = dualBasis e index.1 u ⋅ dualBasis f index.2 x
        := tensor_basis_coordinates ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
          ‹V ≠ {0}› ‹W ≠ {0}›
          ‹IsOrthonormalBasis V e›.2
          ‹IsOrthonormalBasis W f›.2 k u x
      Then dualBasis (tensorList e f) k (v ⊗ w) ⋅ star (dualBasis (tensorList e f) k (u ⊗ x)) =
          (dualBasis e index.1 v ⋅ star (dualBasis e index.1 u)) ⋅ (dualBasis f index.2 w ⋅ star (dualBasis f index.2 x)), as desired
          using Arta.Almanac.RealOrComplex.conjugate_mul
        := by rw [‹dualBasis (tensorList e f) k (v ⊗ w) = dualBasis e index.1 v ⋅ dualBasis f index.2 w›,
          this, Arta.Almanac.RealOrComplex.conjugate_mul]; ring
    We have p (v ⊗ w) (u ⊗ x) = ∑ k, a (finProdFinEquiv.symm k).1 ⋅ b (finProdFinEquiv.symm k).2
        using Arta.Almanac.FiniteSums.sum_equal
      := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
    We have p (v ⊗ w) (u ⊗ x) = (∑ i, a i) ⋅ (∑ j, b j) using Arta.Almanac.FiniteSums.paired_sum_product
      := by rw [this]; exact Arta.Almanac.FiniteSums.paired_sum_product finProdFinEquiv.symm a b
    By orthonormal_coordinate_inner_product, (∑ i, a i) = ⟪v, u⟫
      := orthonormal_coordinate_inner_product ‹IsOrthonormalBasis V e› v u
    By orthonormal_coordinate_inner_product, (∑ j, b j) = ⟪w, x⟫
      := orthonormal_coordinate_inner_product ‹IsOrthonormalBasis W f› w x
    Then p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫
      := by rw [‹p (v ⊗ w) (u ⊗ x) = (∑ i, a i) ⋅ (∑ j, b j)›, ‹(∑ i, a i) = ⟪v, u⟫›, this]
  Take p
  Then (p is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫, as desired
    := ⟨‹IsInnerProduct p›, this⟩
  Let q ∈ TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F
    Suppose (q is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, q (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫
    We claim that (∀ i j, q (tensorList e f i) (tensorList e f j) = p (tensorList e f i) (tensorList e f j))
      Let i, j ∈ Fin (m ⋅ n)
      Define r = finProdFinEquiv.symm i
      Define s = finProdFinEquiv.symm j
      We have tensorList e f i = e r.1 ⊗ f r.2
        := rfl
      We have tensorList e f j = e s.1 ⊗ f s.2
        := rfl
      Then q (tensorList e f i) (tensorList e f j) = p (tensorList e f i) (tensorList e f j)
        := by
          rw [‹tensorList e f i = e r.1 ⊗ f r.2›, this,
            ‹IsInnerProduct q ∧ ∀ v u : V, ∀ w x : W, q (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫›.2,
            ‹∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫›]
    By inner_product_ext_on_basis, q = p, as desired
      := inner_product_ext_on_basis
        ‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)›
        ‹IsInnerProduct q ∧ ∀ v u : V, ∀ w x : W, q (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫›.1
        ‹IsInnerProduct p› this

end InnerProducts

section TensorInnerDefinition

Throughout, let V be an inner product space over F.
Throughout, let W be an inner product space over F.

Theorem tensor_inner_including_zero
  Suppose V is finite-dimensional and W is finite-dimensional.
  Then ∃! p : TensorSpace (V := V) → TensorSpace → F,
    (p is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫.
Proof
  We consider the cases of V = {0} ∨ W = {0}
  Case V = {0} ∨ W = {0}
    By tensor_zero_space, ∀ β : TensorSpace (V := V) (W := W), β = 0
      := tensor_zero_space ‹V = {0} ∨ W = {0}›
    Define p = fun u v : TensorSpace (V := V) (W := W) ↦ (0 : F)
    By zero_space_inner_product, p is an inner product on (TensorSpace (V := V) (W := W))
      := zero_space_inner_product this
    We claim that (∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫)
      Let v, u ∈ V
      Let w, x ∈ W
      We consider the cases of V = {0}
      Case V = {0}
        By Arta.Almanac.Sets.equal_singleton, (0 : V) ∈ Set.univ ∧ ∀ y ∈ V, y = 0
          := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mp ‹V = {0}›
        Hence v = 0
          := this.2 v True.intro
        By 6.6, ⟪v, u⟫ = 0
          := by rw [this]; exact inner_basic.2.1 u
        Then 0 = ⟪v, u⟫ ⋅ ⟪w, x⟫, as desired
          := by rw [this]; ring
      Case V ≠ {0}
        We have W = {0}
          := by inspection
        By Arta.Almanac.Sets.equal_singleton, (0 : W) ∈ Set.univ ∧ ∀ y ∈ W, y = 0
          := (Arta.Almanac.Sets.equal_singleton Set.univ 0).mp this
        Hence w = 0
          := this.2 w True.intro
        By 6.6, ⟪w, x⟫ = 0
          := by rw [this]; exact (inner_basic (V := W)).2.1 x
        Then 0 = ⟪v, u⟫ ⋅ ⟪w, x⟫, as desired
          := by rw [this]; ring
    Take p
    Then (p is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫, as desired
      := ⟨‹IsInnerProduct p›, this⟩
    Let q ∈ TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F
      Suppose (q is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, q (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫
      We have q 0 0 = 0
        := (‹IsInnerProduct q ∧ ∀ v u : V, ∀ w x : W, q (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫›.1.2.1 0).mpr rfl
      We claim that (∀ β γ : TensorSpace, q β γ = p β γ)
        Let β, γ ∈ TensorSpace (V := V) (W := W)
        Then q β γ = 0, as desired
          := by rw [‹∀ β : TensorSpace (V := V), β = 0› β,
            ‹∀ β : TensorSpace (V := V), β = 0› γ]; exact ‹q 0 0 = 0›
      Then q = p, as desired using Arta.Almanac.Functions.equal_two_variables
        := Arta.Almanac.Functions.equal_two_variables this
  Case ¬ (V = {0} ∨ W = {0})
    We have V ≠ {0} ∧ W ≠ {0}
      := by inspection
    By 9.80, the desired result holds
      := tensor_inner_exists_unique ‹IsFiniteDimensional V› ‹IsFiniteDimensional W› this.1 this.2

Definition 9.82 tensorInnerProduct (inner product on the tensor product)
  Define tensorInnerProduct to be the unique p ∈
    (TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F) such that
      (((V is finite-dimensional) ∧ (W is finite-dimensional)) →
        (p is an inner product on TensorSpace) ∧
        ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫) ∧
      (¬ ((V is finite-dimensional) ∧ (W is finite-dimensional)) →
        p = fun _ _ ↦ 0).
Proof of existence and uniqueness
  Define finite = (V is finite-dimensional) ∧ (W is finite-dimensional)
  Define compatible = fun p : TensorSpace (V := V) → TensorSpace → F ↦
    (p is an inner product on (TensorSpace (V := V) (W := W))) ∧ ∀ v u : V, ∀ w x : W, p (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫
  Define zeroProduct = fun u v : TensorSpace (V := V) (W := W) ↦ (0 : F)
  We consider the cases of finite
  Case finite
    By tensor_inner_including_zero, ∃! p, compatible p
      := tensor_inner_including_zero ‹finite›.1 ‹finite›.2
    Choose p ∈ TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F such that compatible p
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (¬ finite → p = zeroProduct)
      Suppose ¬ finite
      This is a contradiction
    Take p
    Then (if finite, then compatible p) ∧ (if ¬ finite, then p = zeroProduct)
      := ⟨fun _ ↦ ‹compatible p›, this⟩
    Let q ∈ TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F
      Suppose (finite → compatible q) ∧ (¬ finite → q = zeroProduct)
      Then compatible q
        := this.1 ‹finite›
      Then q = p, as desired using Arta.Almanac.Logic.unique_equal
        := Arta.Almanac.Logic.unique_equal ‹∃! p, compatible p› this ‹compatible p›
  Case ¬ finite
    We claim that (finite → compatible zeroProduct)
      Suppose finite
      This is a contradiction
    Take zeroProduct
    Then (if finite, then compatible zeroProduct) ∧ (if ¬ finite, then zeroProduct = zeroProduct)
      := ⟨this, fun _ ↦ rfl⟩
    Let q ∈ TensorSpace (V := V) (W := W) → TensorSpace (V := V) (W := W) → F
      Suppose (finite → compatible q) ∧ (¬ finite → q = zeroProduct)
      Then q = zeroProduct, as desired
        := this.2 ‹¬ finite›

Theorem 9.83 tensor_orthonormal_basis (orthonormal basis of a tensor product)
  Suppose V is finite-dimensional and W is finite-dimensional.
  Suppose V ≠ {0} and W ≠ {0}.
  Let m, n ∈ ℕ and e : Fin m → V and f : Fin n → W.
  Suppose IsOrthonormalBasis V e.
  Suppose IsOrthonormalBasis W f.
  Then (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V))) ∧
    ∀ j k, tensorInnerProduct (tensorList e f j) (tensorList e f k) = if j = k then 1 else 0.
Proof
  By 9.74, (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V)))
    := (tensor_basis ‹IsFiniteDimensional V› ‹IsFiniteDimensional W›
      ‹V ≠ {0}› ‹W ≠ {0}› e f).2
      ‹IsOrthonormalBasis V e›.2
      ‹IsOrthonormalBasis W f›.2
  We claim that (∀ j k, tensorInnerProduct (tensorList e f j) (tensorList e f k) = if j = k then 1 else 0)
    Let j, k ∈ Fin (m ⋅ n)
    Define p = finProdFinEquiv.symm j
    Define q = finProdFinEquiv.symm k
    By 9.82, ∀ v u : V, ∀ w x : W,
        tensorInnerProduct (v ⊗ w) (u ⊗ x) = ⟪v, u⟫ ⋅ ⟪w, x⟫
      := (tensorInnerProduct_spec.1
        ⟨‹IsFiniteDimensional V›, ‹IsFiniteDimensional W›⟩).2
    Hence tensorInnerProduct (tensorList e f j) (tensorList e f k) =
        ⟪e p.1, e q.1⟫ ⋅ ⟪f p.2, f q.2⟫
      := this (e p.1) (e q.1) (f p.2) (f q.2)
    We have tensorInnerProduct (tensorList e f j) (tensorList e f k) =
        (if p.1 = q.1 then 1 else 0) ⋅ (if p.2 = q.2 then 1 else 0), and call this innerValue
      := by rw [this, ‹IsOrthonormalBasis V e›.1,
        ‹IsOrthonormalBasis W f›.1]
    Then the desired result holds using innerValue and Arta.Almanac.FiniteSums.paired_indicator
      := by rw [innerValue]; exact Arta.Almanac.FiniteSums.paired_indicator finProdFinEquiv.symm j k
  Hence (tensorList e f) is a basis of (Set.univ : Set (TensorSpace (V := V))) ∧
    ∀ j k, tensorInnerProduct (tensorList e f j) (tensorList e f k) = if j = k then 1 else 0
    := ⟨‹IsBasis (tensorList e f) (Set.univ : Set TensorSpace)›, this⟩

end TensorInnerDefinition

end BinaryTensors

section MultipleTensors

Throughout, let F be ℝ or ℂ.

Definition 9.84 VectorFamily (notation for multiple finite-dimensional vector spaces)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  VectorFamily iff
    1 < m ∧ ∀ k, (Set.univ : Set (X k)) is finite-dimensional.

Definition 9.85 MultilinearFunctional (multilinear functional)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  A multilinear functional on X is a function β : ((k : Fin m) → X k) → F such that
    (additivity in each slot) for all u ∈ ((k : Fin m) → X k) and k ∈ Fin m and v, w ∈ X k,
      β (Function.update u k (v + w)) = β (Function.update u k v) + β (Function.update u k w);
    (homogeneity in each slot) for all u ∈ ((k : Fin m) → X k) and k ∈ Fin m and a ∈ F and v ∈ X k,
      β (Function.update u k (a • v)) = a ⋅ β (Function.update u k v).

Definition multilinear_functionals (9.85 vector space of multilinear functionals)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Define multilinear_functionals = MultilinearFunctional (F := F) X.

Theorem multilinear_functional_ext
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let α, β ∈ MultilinearFunctional (F := F) X.
  Suppose ∀ v : (k : Fin m) → X k, α v = β v.
  Then α = β.
Proof
  We have α.toFun = β.toFun
    := funext ‹∀ v : (k : Fin m) → X k, α v = β v›
  Then α = β, as desired
    := (MultilinearFunctional.mk.injEq α.toFun α.additivity_in_each_slot α.homogeneity_in_each_slot
      β.toFun β.additivity_in_each_slot β.homogeneity_in_each_slot).mpr this

Definition multifunc_zero (zero multilinear functional)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Define multifunc_zero to be the unique β ∈ MultilinearFunctional (F := F) X such that
    ∀ v : (k : Fin m) → X k, β v = 0.
Proof of existence and uniqueness
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, (0 : F) = (0 : F) + (0 : F))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let v, w ∈ X k
    By addition_zero, (0 : F) = 0 + 0
      := (addition_zero (0 : F)).symm
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ b : F, ∀ v : X k, (0 : F) = b ⋅ (0 : F))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let b ∈ F
    Let v ∈ X k
    By 1.31, 0 = b ⋅ 0
      := (smul_zero (V := F) b).symm
  Choose γ ∈ MultilinearFunctional (F := F) X such that ∀ v : (k : Fin m) → X k, γ v = 0
    := ⟨⟨fun v ↦ 0, ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, 0 = (0 : F) + 0›, this⟩, fun _ ↦ rfl⟩
  Take γ
  Then ∀ v : (k : Fin m) → X k, γ v = 0, as desired
    := ‹∀ v : (k : Fin m) → X k, γ v = 0›
  Let δ ∈ MultilinearFunctional (F := F) X
    Suppose ∀ v : (k : Fin m) → X k, δ v = 0
    We claim that (∀ v : (k : Fin m) → X k, δ v = γ v)
      Let v ∈ ((k : Fin m) → X k)
      Then δ v = γ v
        := by rw [‹∀ v : (k : Fin m) → X k, δ v = 0›, ‹∀ v : (k : Fin m) → X k, γ v = 0›]
    By multilinear_functional_ext, δ = γ, as desired
      := multilinear_functional_ext this

noncomputable instance multifuncZero {F : RealOrComplex} {m : ℕ} {X : Fin m → Type*}
    [∀ k, VectorSpace (X k) F] : Zero (MultilinearFunctional (F := F) X) :=
  ⟨_root_.Corpus.Axler.multifunc_zero⟩

Definition multifunc_add (addition of multilinear functionals)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let α, β ∈ MultilinearFunctional (F := F) X.
  Define α + β to be the unique γ ∈ MultilinearFunctional (F := F) X such that
    ∀ v : (k : Fin m) → X k, γ v = α v + β v.
Proof of existence and uniqueness
  Define f = fun v : (k : Fin m) → X k ↦ α v + β v
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, α (Function.update u k (v + w)) + β (Function.update u k (v + w)) = (α (Function.update u k v) + β (Function.update u k v)) + (α (Function.update u k w) + β (Function.update u k w)))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let v, w ∈ X k
    By MultilinearFunctional.additivity_in_each_slot,
      α (Function.update u k (v + w)) + β (Function.update u k (v + w))
        = (α (Function.update u k v) + β (Function.update u k v)) + (α (Function.update u k w) + β (Function.update u k w))
      := by rw [α.additivity_in_each_slot, β.additivity_in_each_slot]; ring
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ b : F, ∀ v : X k, α (Function.update u k (b • v)) + β (Function.update u k (b • v)) = b ⋅ (α (Function.update u k v) + β (Function.update u k v)))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let b ∈ F
    Let v ∈ X k
    By MultilinearFunctional.homogeneity_in_each_slot,
      α (Function.update u k (b • v)) + β (Function.update u k (b • v))
        = b ⋅ (α (Function.update u k v) + β (Function.update u k v))
      := by rw [α.homogeneity_in_each_slot, β.homogeneity_in_each_slot]; ring
  Choose γ ∈ MultilinearFunctional (F := F) X such that ∀ v : (k : Fin m) → X k, γ v = α v + β v
    := ⟨⟨f, ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, α (Function.update u k (v + w)) + β (Function.update u k (v + w)) = (α (Function.update u k v) + β (Function.update u k v)) + (α (Function.update u k w) + β (Function.update u k w))›, this⟩, fun _ ↦ rfl⟩
  Take γ
  Then ∀ v : (k : Fin m) → X k, γ v = α v + β v, as desired
    := ‹∀ v : (k : Fin m) → X k, γ v = α v + β v›
  Let δ ∈ MultilinearFunctional (F := F) X
    Suppose ∀ v : (k : Fin m) → X k, δ v = α v + β v
    We claim that (∀ v : (k : Fin m) → X k, δ v = γ v)
      Let v ∈ ((k : Fin m) → X k)
      Then δ v = γ v
        := by rw [‹∀ v : (k : Fin m) → X k, δ v = α v + β v›, ‹∀ v : (k : Fin m) → X k, γ v = α v + β v›]
    By multilinear_functional_ext, δ = γ, as desired
      := multilinear_functional_ext this

Definition multifunc_smul (scalar multiplication of multilinear functionals)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let a ∈ F and α ∈ MultilinearFunctional (F := F) X.
  Define a • α to be the unique β ∈ MultilinearFunctional (F := F) X such that
    ∀ v : (k : Fin m) → X k, β v = a ⋅ α v.
Proof of existence and uniqueness
  Define f = fun v : (k : Fin m) → X k ↦ a ⋅ α v
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, a ⋅ α (Function.update u k (v + w)) = (a ⋅ α (Function.update u k v)) + (a ⋅ α (Function.update u k w)))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let v, w ∈ X k
    By MultilinearFunctional.additivity_in_each_slot,
      a ⋅ α (Function.update u k (v + w))
        = (a ⋅ α (Function.update u k v)) + (a ⋅ α (Function.update u k w))
      := by rw [α.additivity_in_each_slot]; ring
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ b : F, ∀ v : X k, a ⋅ α (Function.update u k (b • v)) = b ⋅ (a ⋅ α (Function.update u k v)))
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let b ∈ F
    Let v ∈ X k
    By MultilinearFunctional.homogeneity_in_each_slot,
      a ⋅ α (Function.update u k (b • v))
        = b ⋅ (a ⋅ α (Function.update u k v))
      := by rw [α.homogeneity_in_each_slot]; ring
  Choose γ ∈ MultilinearFunctional (F := F) X such that ∀ v : (k : Fin m) → X k, γ v = a ⋅ α v
    := ⟨⟨f, ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k, a ⋅ α (Function.update u k (v + w)) = (a ⋅ α (Function.update u k v)) + (a ⋅ α (Function.update u k w))›, this⟩, fun _ ↦ rfl⟩
  Take γ
  Then ∀ v : (k : Fin m) → X k, γ v = a ⋅ α v, as desired
    := ‹∀ v : (k : Fin m) → X k, γ v = a ⋅ α v›
  Let δ ∈ MultilinearFunctional (F := F) X
    Suppose ∀ v : (k : Fin m) → X k, δ v = a ⋅ α v
    We claim that (∀ v : (k : Fin m) → X k, δ v = γ v)
      Let v ∈ ((k : Fin m) → X k)
      Then δ v = γ v
        := by rw [‹∀ v : (k : Fin m) → X k, δ v = a ⋅ α v›, ‹∀ v : (k : Fin m) → X k, γ v = a ⋅ α v›]
    By multilinear_functional_ext, δ = γ, as desired
      := multilinear_functional_ext this

noncomputable instance multifuncAdd {F : RealOrComplex} {m : ℕ} {X : Fin m → Type*}
    [∀ k, VectorSpace (X k) F] : Add (MultilinearFunctional (F := F) X) := ⟨multifunc_add⟩

noncomputable instance multifuncSMul {F : RealOrComplex} {m : ℕ} {X : Fin m → Type*}
    [∀ k, VectorSpace (X k) F] : SMul F (MultilinearFunctional (F := F) X) := ⟨multifunc_smul⟩

Theorem multifunc_zero_apply
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let v ∈ ((k : Fin m) → X k).
  Then (0 : MultilinearFunctional (F := F) X) v = 0.
Proof
  The desired result follows from the definition of multifunc_zero
    := multifunc_zero_spec v

Theorem multifunc_add_apply
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let α, β ∈ MultilinearFunctional (F := F) X and v ∈ ((k : Fin m) → X k).
  Then (α + β) v = α v + β v.
Proof
  The desired result follows from the definition of multifunc_add
    := multifunc_add_spec α β v

Theorem multifunc_smul_apply
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let a ∈ F and α ∈ MultilinearFunctional (F := F) X and v ∈ ((k : Fin m) → X k).
  Then (a • α) v = a ⋅ α v.
Proof
  The desired result follows from the definition of multifunc_smul
    := multifunc_smul_spec a α v

Theorem multilinear_functionals_vector_space (multilinear functionals form a vector space)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Then (MultilinearFunctional (F := F) X), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ α β : MultilinearFunctional (F := F) X, α + β = β + α)
    Let α, β ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, (α + β) v = (β + α) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_add_apply, (α + β) v
        = α v + β v
          := multifunc_add_apply α β v
        = β v + α v
          := addition_commutative _ _
        = (β + α) v
          := (multifunc_add_apply β α v).symm
    By multilinear_functional_ext, α + β = β + α, as desired
      := multilinear_functional_ext this
  We claim that (∀ α β γ : MultilinearFunctional (F := F) X, (α + β) + γ = α + (β + γ))
    Let α, β, γ ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, ((α + β) + γ) v = (α + (β + γ)) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_add_apply, ((α + β) + γ) v
        = (α v + β v) + γ v
          := by simp only [multifunc_add_apply]
        = α v + (β v + γ v)
          := addition_associative _ _ _
        = (α + (β + γ)) v
          := by simp only [multifunc_add_apply]
    By multilinear_functional_ext, (α + β) + γ = α + (β + γ), as desired
      := multilinear_functional_ext this
  We claim that (∀ a b : F, ∀ α : MultilinearFunctional (F := F) X, (a ⋅ b) • α = a • (b • α))
    Let a, b ∈ F
    Let α ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, ((a ⋅ b) • α) v = (a • (b • α)) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_smul_apply, ((a ⋅ b) • α) v
        = (a ⋅ b) ⋅ α v
          := multifunc_smul_apply (a ⋅ b) α v
        = a ⋅ (b ⋅ α v)
          := multiplication_associative _ _ _
        = (a • (b • α)) v
          := by simp only [multifunc_smul_apply]
    By multilinear_functional_ext, (a ⋅ b) • α = a • (b • α), as desired
      := multilinear_functional_ext this
  We claim that (∀ α : MultilinearFunctional (F := F) X, α + 0 = α)
    Let α ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, (α + 0) v = α v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_add_apply and multifunc_zero_apply, (α + 0) v
        = α v + 0
          := by rw [multifunc_add_apply, multifunc_zero_apply]
        = α v
          := addition_zero _
    By multilinear_functional_ext, α + 0 = α, as desired
      := multilinear_functional_ext this
  We claim that (∀ α : MultilinearFunctional (F := F) X, ∃ β : MultilinearFunctional (F := F) X, α + β = 0)
    Let α ∈ MultilinearFunctional (F := F) X
    Take (-1 : F) • α
    We claim that (∀ v : (k : Fin m) → X k, (α + (-1 : F) • α) v = (0 : MultilinearFunctional X) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_add_apply and multifunc_smul_apply, (α + (-1 : F) • α) v
        = α v + (-1) ⋅ α v
          := by rw [multifunc_add_apply, multifunc_smul_apply]
        = 0
          := by ring
        = (0 : MultilinearFunctional X) v
          := (multifunc_zero_apply v).symm
    By multilinear_functional_ext, α + (-1 : F) • α = 0, as desired
      := multilinear_functional_ext this
  We claim that (∀ α : MultilinearFunctional (F := F) X, (1 : F) • α = α)
    Let α ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, ((1 : F) • α) v = α v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_smul_apply, ((1 : F) • α) v
        = 1 ⋅ α v
          := multifunc_smul_apply 1 α v
        = α v
          := one_multiplication _
    By multilinear_functional_ext, (1 : F) • α = α, as desired
      := multilinear_functional_ext this
  We claim that (∀ a : F, ∀ α β : MultilinearFunctional (F := F) X, a • (α + β) = a • α + a • β)
    Let a ∈ F
    Let α, β ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, (a • (α + β)) v = (a • α + a • β) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_smul_apply and multifunc_add_apply, (a • (α + β)) v
        = a ⋅ (α v + β v)
          := by rw [multifunc_smul_apply, multifunc_add_apply]
        = a ⋅ α v + a ⋅ β v
          := multiplication_distributes _ _ _
        = (a • α + a • β) v
          := by rw [multifunc_add_apply, multifunc_smul_apply, multifunc_smul_apply]
    By multilinear_functional_ext, a • (α + β) = a • α + a • β, as desired
      := multilinear_functional_ext this
  We claim that (∀ a b : F, ∀ α : MultilinearFunctional (F := F) X, (a + b) • α = a • α + b • α)
    Let a, b ∈ F
    Let α ∈ MultilinearFunctional (F := F) X
    We claim that (∀ v : (k : Fin m) → X k, ((a + b) • α) v = (a • α + b • α) v)
      Let v ∈ ((k : Fin m) → X k)
      By multifunc_smul_apply, ((a + b) • α) v
        = (a + b) ⋅ α v
          := multifunc_smul_apply (a + b) α v
        = a ⋅ α v + b ⋅ α v
          := multiplication_distributes_right _ _ _
        = (a • α + b • α) v
          := by rw [multifunc_add_apply, multifunc_smul_apply, multifunc_smul_apply]
    By multilinear_functional_ext, (a + b) • α = a • α + b • α, as desired
      := multilinear_functional_ext this
  Then (MultilinearFunctional (F := F) X), with the additive identity, addition and scalar multiplication,
    is a vector space over F
    := ⟨‹∀ α β : MultilinearFunctional X, α + β = β + α›,
      ‹∀ α β γ : MultilinearFunctional X, (α + β) + γ = α + (β + γ)›,
      ‹∀ a b : F, ∀ α : MultilinearFunctional X, (a ⋅ b) • α = a • (b • α)›,
      ‹∀ α : MultilinearFunctional X, α + 0 = α›,
      ‹∀ α : MultilinearFunctional X, ∃ β : MultilinearFunctional X, α + β = 0›,
      ‹∀ α : MultilinearFunctional X, (1 : F) • α = α›,
      ‹∀ a : F, ∀ α β : MultilinearFunctional X, a • (α + β) = a • α + a • β›, this⟩

Theorem multilinear_slot_expansion
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let U be a vector space over F.
  Let g : ((k : Fin m) → X k) → U.
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
    g (Function.update u k (v + w)) = g (Function.update u k v) + g (Function.update u k w).
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
    g (Function.update u k (a • v)) = a • g (Function.update u k v).
  Let u : (k : Fin m) → X k and k ∈ Fin m and n ∈ ℕ and e : Fin n → X k.
  Suppose e is a basis of (Set.univ : Set (X k)).
  Then g u = ∑ j, dualBasis e j (u k) • g (Function.update u k (e j)).
Proof
  Define evaluate = fun v : X k ↦ g (Function.update u k v)
  Define coefficients = fun j ↦ dualBasis e j (u k)
  By hypothesis and the definition of evaluate, ∀ v w : X k, evaluate (v + w) = evaluate v + evaluate w
    := by
      simp only [evaluate_def]
      exact ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
        g (Function.update u k (v + w)) = g (Function.update u k v) + g (Function.update u k w)› u k
  By hypothesis and the definition of evaluate, ∀ a : F, ∀ v : X k, evaluate (a • v) = a • evaluate v
    := by
      simp only [evaluate_def]
      exact ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
        g (Function.update u k (a • v)) = a • g (Function.update u k v)› u k
  Choose T ∈ LinearMap (X k) U such that ∀ v : X k, T v = evaluate v
    := ⟨⟨evaluate, ‹∀ v w : X k, evaluate (v + w) = evaluate v + evaluate w›, this⟩, fun _ ↦ rfl⟩
  By linear_map_combination, T (∑ j, dualBasis e j (u k) • e j) = ∑ j, dualBasis e j (u k) • T (e j)
    := linear_map_combination T e coefficients
  By 3.114, T (u k) = ∑ j, dualBasis e j (u k) • T (e j)
    := by rw [← dualBasis_coefficients ‹IsBasis e Set.univ› (u k)] at this; exact this
  By Arta.Almanac.Functions.dependent_update_unchanged, Function.update u k (u k) = u
    := Arta.Almanac.Functions.dependent_update_unchanged u k
  We have T (u k) = g u
    := by rw [‹∀ v : X k, T v = evaluate v› (u k)]; exact congrArg g this
  We claim that (∀ j, dualBasis e j (u k) • T (e j) = dualBasis e j (u k) • g (Function.update u k (e j)))
    Let j ∈ Fin n
    Because for every x ∈ X k, T x = evaluate x, dualBasis e j (u k) • T (e j) = dualBasis e j (u k) • g (Function.update u k (e j))
      := by rw [‹∀ v : X k, T v = evaluate v› (e j)]
  We have (∑ j, dualBasis e j (u k) • T (e j)) = ∑ j, dualBasis e j (u k) • g (Function.update u k (e j))
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
  Then g u = ∑ j, dualBasis e j (u k) • g (Function.update u k (e j))
    := by rw [← ‹T (u k) = g u›, ‹T (u k) = ∑ j, dualBasis e j (u k) • T (e j)›]; exact this

Theorem multilinear_values_on_bases
  Let m ∈ ℕ and X ∈ SetFamily (Fin m) and n : Fin m → ℕ.
  Suppose for every k, (X k) is a vector space over F.
  Let U be a vector space over F.
  Let e : (k : Fin m) → Fin (n k) → X k.
  Suppose ∀ k, (e k) is a basis of (Set.univ : Set (X k)).
  Let g, h : ((k : Fin m) → X k) → U.
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
    g (Function.update u k (v + w)) = g (Function.update u k v) + g (Function.update u k w).
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
    g (Function.update u k (a • v)) = a • g (Function.update u k v).
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
    h (Function.update u k (v + w)) = h (Function.update u k v) + h (Function.update u k w).
  Suppose ∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
    h (Function.update u k (a • v)) = a • h (Function.update u k v).
  Suppose ∀ i : (k : Fin m) → Fin (n k), g (fun k ↦ e k (i k)) = h (fun k ↦ e k (i k)).
  Then ∀ u : (k : Fin m) → X k, g u = h u.
Proof
  We claim that (∀ r : ℕ, r ≤ m → ∀ u : (k : Fin m) → X k,
      (∀ k, r ≤ k.val → ∃ j, u k = e k j) → g u = h u)
    Let r ∈ ℕ
    We use induction on r
    Case 0
      Suppose 0 ≤ m
      Let u ∈ (k : Fin m) → X k
      Suppose ∀ k, 0 ≤ k.val → ∃ j, u k = e k j
      We claim that (∀ k, ∃ j, u k = e k j)
        Let k ∈ Fin m
        Because 0 ≤ k.val, ∃ j, u k = e k j
          := ‹∀ k, 0 ≤ k.val → ∃ j, u k = e k j› k (by omega)
      Choose i ∈ (k : Fin m) → Fin (n k) such that ∀ k, u k = e k (i k)
        := Classical.axiomOfChoice this
      Hence u = fun k ↦ e k (i k)
        := funext this
      Because ∀ t : (l : Fin m) → Fin (n l), g (fun l ↦ e l (t l)) = h (fun l ↦ e l (t l)), g u = h u
        := by rw [‹u = fun k ↦ e k (i k)›]; exact ‹∀ t : (l : Fin m) → Fin (n l), g (fun l ↦ e l (t l)) = h (fun l ↦ e l (t l))› i
    Case r + 1
      Suppose r + 1 ≤ m
      Let u ∈ (k : Fin m) → X k
      Suppose ∀ k, r + 1 ≤ k.val → ∃ j, u k = e k j
      We have r < m
        := by omega
      Define k = (⟨r, this⟩ : Fin m)
      We have k.val = r
        := rfl
      We claim that (∀ j, g (Function.update u k (e k j)) = h (Function.update u k (e k j)))
        Let j ∈ Fin (n k)
        We claim that (∀ l, r ≤ l.val → ∃ q, Function.update u k (e k j) l = e l q)
          Let l ∈ Fin m
          Suppose r ≤ l.val
          We consider the cases of l = k
          Case l = k
            We have Function.update u k (e k j) k = e k j using Arta.Almanac.Functions.update_at
              := Arta.Almanac.Functions.update_at u (e k j)
            We have ∃ q, Function.update u k (e k j) k = e k q
              := ⟨j, this⟩
            Then ∃ q, Function.update u k (e k j) l = e l q
              := by rw [‹l = k›]; exact this
          Case l ≠ k
            We have r + 1 ≤ l.val
              := by omega
            Choose q ∈ Fin (n l) such that u l = e l q
              := ‹∀ k, r + 1 ≤ k.val → ∃ j, u k = e k j› l this
            Take q
            Then the desired result holds using Arta.Almanac.Functions.update_elsewhere
              := by
                rw [Arta.Almanac.Functions.update_elsewhere (u := u) (j := l) (v := e k j) ‹l ≠ k›]
                exact this
        By the induction hypothesis for r, the desired result holds
          := ihr (by omega) (Function.update u k (e k j)) this
      We have (e k) is a basis of (Set.univ : Set (X k))
        := ‹∀ k, IsBasis (e k) Set.univ› k
      We claim that (∀ j, dualBasis (e k) j (u k) • g (Function.update u k (e k j)) =
          dualBasis (e k) j (u k) • h (Function.update u k (e k j)))
        Let j ∈ Fin (n k)
        Because for every l, g (Function.update u k (e k l)) = h (Function.update u k (e k l)),
          dualBasis (e k) j (u k) • g (Function.update u k (e k j)) = dualBasis (e k) j (u k) • h (Function.update u k (e k j))
          := by rw [‹∀ j, g (Function.update u k (e k j)) = h (Function.update u k (e k j))› j]
      We have (∑ j, dualBasis (e k) j (u k) • g (Function.update u k (e k j))) =
          ∑ j, dualBasis (e k) j (u k) • h (Function.update u k (e k j)) using Arta.Almanac.FiniteSums.sum_equal
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun j _ ↦ this j)
      By hypothesis and multilinear_slot_expansion, g u = h u
        := by
          rw [multilinear_slot_expansion ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
              g (Function.update u k (v + w)) = g (Function.update u k v) + g (Function.update u k w)›
              ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
              g (Function.update u k (a • v)) = a • g (Function.update u k v)› u ‹IsBasis (e k) Set.univ›,
            multilinear_slot_expansion ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
              h (Function.update u k (v + w)) = h (Function.update u k v) + h (Function.update u k w)›
              ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
              h (Function.update u k (a • v)) = a • h (Function.update u k v)› u ‹IsBasis (e k) Set.univ›]
          exact this
  Let u ∈ (k : Fin m) → X k
  We claim that (∀ k : Fin m, m ≤ k.val → ∃ j, u k = e k j)
    Let k ∈ Fin m
    Suppose m ≤ k.val
    This is a contradiction
  Then g u = h u
    := ‹∀ r : ℕ, r ≤ m → ∀ u : (k : Fin m) → X k,
      (∀ k, r ≤ k.val → ∃ j, u k = e k j) → g u = h u› m (by omega) u this

Theorem product_multilinear_functional
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let evaluate : (k : Fin m) → X k → F.
  Suppose ∀ k, ∀ v w : X k, evaluate k (v + w) = evaluate k v + evaluate k w.
  Suppose ∀ k, ∀ a : F, ∀ v : X k, evaluate k (a • v) = a ⋅ evaluate k v.
  Then ∃! t : MultilinearFunctional X, ∀ u : (k : Fin m) → X k, t u = ∏ k, evaluate k (u k).
Proof
  Define f = fun φ : (k : Fin m) → X k ↦ ∏ k, evaluate k (φ k)
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m,
      ∀ φ ψ : X k,
        f (Function.update u k (φ + ψ)) = f (Function.update u k φ) + f (Function.update u k ψ)),
      and call this productAdditivity
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let φ, ψ ∈ X k
    Because ∀ l, ∀ v w : X l, evaluate l (v + w) = evaluate l v + evaluate l w, evaluate k (φ + ψ) = evaluate k φ + evaluate k ψ
      := ‹∀ l, ∀ v w : X l, evaluate l (v + w) = evaluate l v + evaluate l w› k φ ψ
    We have f (Function.update u k (φ + ψ)) =
        evaluate k (φ + ψ) ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)
        using Arta.Almanac.FiniteSums.evaluation_product_update
      := Arta.Almanac.FiniteSums.evaluation_product_update evaluate u k (φ + ψ)
    We have f (Function.update u k φ) = evaluate k φ ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)
        using Arta.Almanac.FiniteSums.evaluation_product_update
      := Arta.Almanac.FiniteSums.evaluation_product_update evaluate u k φ
    We have f (Function.update u k ψ) = evaluate k ψ ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)
        using Arta.Almanac.FiniteSums.evaluation_product_update
      := Arta.Almanac.FiniteSums.evaluation_product_update evaluate u k ψ
    Then f (Function.update u k (φ + ψ)) = f (Function.update u k φ) + f (Function.update u k ψ)
      := by rw [‹f (Function.update u k (φ + ψ)) =
          evaluate k (φ + ψ) ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)›,
        ‹evaluate k (φ + ψ) = evaluate k φ + evaluate k ψ›,
        ‹f (Function.update u k φ) = evaluate k φ ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)›, this]; ring
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m,
      ∀ a : F, ∀ φ : X k,
        f (Function.update u k (a • φ)) = a ⋅ f (Function.update u k φ)), and call this productHomogeneity
    Let u ∈ ((k : Fin m) → X k)
    Let k ∈ Fin m
    Let a ∈ F
    Let φ ∈ X k
    Because ∀ l, ∀ c : F, ∀ v : X l, evaluate l (c • v) = c ⋅ evaluate l v, evaluate k (a • φ) = a ⋅ evaluate k φ
      := ‹∀ l, ∀ c : F, ∀ v : X l, evaluate l (c • v) = c ⋅ evaluate l v› k a φ
    We have f (Function.update u k (a • φ)) =
        evaluate k (a • φ) ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)
        using Arta.Almanac.FiniteSums.evaluation_product_update
      := Arta.Almanac.FiniteSums.evaluation_product_update evaluate u k (a • φ)
    We have f (Function.update u k φ) = evaluate k φ ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)
        using Arta.Almanac.FiniteSums.evaluation_product_update
      := Arta.Almanac.FiniteSums.evaluation_product_update evaluate u k φ
    Then f (Function.update u k (a • φ)) = a ⋅ f (Function.update u k φ)
      := by rw [‹f (Function.update u k (a • φ)) =
          evaluate k (a • φ) ⋅ ∏ i ∈ Finset.univ \ {k}, evaluate i (u i)›,
        ‹evaluate k (a • φ) = a ⋅ evaluate k φ›, this]; ring
  Choose t ∈ MultilinearFunctional (F := F) X such that
      ∀ φ : (k : Fin m) → X k, t φ = f φ
      using productAdditivity and productHomogeneity
    := ⟨⟨f, productAdditivity, productHomogeneity⟩, fun _ ↦ rfl⟩
  Take t
  Then ∀ φ : (k : Fin m) → X k, t φ = f φ, as desired
    := ‹∀ φ : (k : Fin m) → X k, t φ = f φ›
  Let s ∈ MultilinearFunctional (F := F) X
    Suppose ∀ φ : (k : Fin m) → X k, s φ = f φ
    We claim that (∀ φ : (k : Fin m) → X k, s φ = t φ)
      Let φ ∈ ((k : Fin m) → X k)
      Then s φ = t φ
        := by rw [‹∀ φ : (k : Fin m) → X k, s φ = f φ›, ‹∀ φ : (k : Fin m) → X k, t φ = f φ›]
    By multilinear_functional_ext, s = t, as desired
      := multilinear_functional_ext this

Theorem multilinear_evaluation_linear
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let u : (k : Fin m) → X k.
  Then ∃ R : LinearMap (MultilinearFunctional X) F,
    ∀ α : MultilinearFunctional X, R α = α u.
Proof
  Define evaluate = fun α : MultilinearFunctional (F := F) X ↦ α u
  We have ∀ α β : MultilinearFunctional X, evaluate (α + β) = evaluate α + evaluate β
    := fun α β ↦ multifunc_add_apply α β u
  We have ∀ a : F, ∀ α : MultilinearFunctional X, evaluate (a • α) = a • evaluate α
    := fun a α ↦ multifunc_smul_apply a α u
  Then ∃ R : LinearMap (MultilinearFunctional X) F,
    ∀ α : MultilinearFunctional X, R α = α u
    := ⟨⟨evaluate, ‹∀ α β : MultilinearFunctional X, evaluate (α + β) = evaluate α + evaluate β›,
      this⟩, fun _ ↦ rfl⟩

Theorem multilinear_prescribed_basis
  Let m ∈ ℕ and X ∈ SetFamily (Fin m) and n : Fin m → ℕ.
  Suppose for every k, (X k) is a vector space over F.
  Let e : (k : Fin m) → Fin (n k) → X k.
  Suppose ∀ k, (e k) is a basis of (Set.univ : Set (X k)).
  Let N ∈ ℕ and ι : Fin N ≃ ((k : Fin m) → Fin (n k)) and A : Fin N → F.
  Then ∃ α : MultilinearFunctional X, ∀ j, α (fun k ↦ e k (ι j k)) = A j.
Proof
  We claim that (∀ i : Fin N, ∃ β : MultilinearFunctional X,
      ∀ u : (k : Fin m) → X k, β u = ∏ k, dualBasis (e k) (ι i k) (u k))
    Let i ∈ Fin N
    Define evaluate = fun k : Fin m ↦ dualBasis (e k) (ι i k)
    We have ∀ k, ∀ v w : X k, evaluate k (v + w) = evaluate k v + evaluate k w
      := fun k v w ↦ (evaluate k).additivity v w
    We have ∀ k, ∀ a : F, ∀ v : X k, evaluate k (a • v) = a ⋅ evaluate k v
      := fun k a v ↦ (evaluate k).homogeneity a v
    By product_multilinear_functional, ∃! t : MultilinearFunctional X,
        ∀ u : (k : Fin m) → X k, t u = ∏ k, evaluate k (u k)
      := product_multilinear_functional
        ‹∀ k, ∀ v w : X k, evaluate k (v + w) = evaluate k v + evaluate k w› this
    By Arta.Almanac.Logic.unique_exists, the desired result holds
      := Arta.Almanac.Logic.unique_exists this
  Choose b ∈ Fin N → MultilinearFunctional (F := F) X such that
      ∀ i : Fin N, ∀ u : (k : Fin m) → X k, b i u = ∏ k, dualBasis (e k) (ι i k) (u k)
    := Classical.axiomOfChoice this
  Define α = ∑ i, A i • b i
  Take α
  Let j ∈ Fin N
  Define v = fun k ↦ e k (ι j k)
  Choose R ∈ LinearMap (MultilinearFunctional (F := F) X) F such that
      ∀ β : MultilinearFunctional X, R β = β v using multilinear_evaluation_linear
    := multilinear_evaluation_linear v
  We claim that (∀ i, R (b i) = if j = i then 1 else 0), and call this basisValues
    Let i ∈ Fin N
    We have R (b i) = ∏ k, dualBasis (e k) (ι i k) (v k)
      := by
        rw [‹∀ β : MultilinearFunctional X, R β = β v› (b i)]
        exact ‹∀ i : Fin N, ∀ u : (k : Fin m) → X k, b i u = ∏ k, dualBasis (e k) (ι i k) (u k)› i v
    We claim that (∀ k, dualBasis (e k) (ι i k) (v k) = if ι j k = ι i k then 1 else 0)
      Let k ∈ Fin m
      We have (e k) is a basis of (Set.univ : Set (X k))
        := ‹∀ k, IsBasis (e k) Set.univ› k
      By 3.112, the desired result holds
        := (dualBasis_spec (e k)).1 this (ι i k) (ι j k)
    We have (∏ k, dualBasis (e k) (ι i k) (v k)) = ∏ k, if ι j k = ι i k then 1 else 0
        using Arta.Almanac.FiniteSums.product_equal
      := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ this k)
    Then the desired result holds using Arta.Almanac.FiniteSums.family_indicator
      := by
        rw [‹R (b i) = ∏ k, dualBasis (e k) (ι i k) (v k)›, this]
        exact Arta.Almanac.FiniteSums.family_indicator ι j i
  By linear_map_combination, R α = ∑ i, A i ⋅ R (b i)
    := linear_map_combination R b A
  We claim that (∀ i, A i ⋅ R (b i) = A i ⋅ (if j = i then 1 else 0))
    Let i ∈ Fin N
    Then the desired result holds using basisValues
      := by rw [basisValues i]
  We have (∑ i, A i ⋅ R (b i)) = ∑ i, A i ⋅ (if j = i then 1 else 0)
      using Arta.Almanac.FiniteSums.sum_equal
    := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  We have R α = A j using Arta.Almanac.FiniteSums.sum_coordinate_entry
    := by rw [‹R α = ∑ i, A i ⋅ R (b i)›, this]; exact Arta.Almanac.FiniteSums.sum_coordinate_entry A j
  We have α v = A j
    := by rw [← ‹∀ β : MultilinearFunctional X, R β = β v› α]; exact this

Theorem multilinear_functionals_finite_dimension
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Then (Set.univ : Set (MultilinearFunctional (F := F) X)) is finite-dimensional ∧
    dim (Set.univ : Set (MultilinearFunctional (F := F) X)) = ∏ k, dim (Set.univ : Set (X k)).
Proof
  Define n = fun k ↦ dim (Set.univ : Set (X k))
  We claim that (∀ k, ∃ e : Fin (n k) → X k, e is a basis of (Set.univ : Set (X k)))
    Let k ∈ Fin m
    We have (Set.univ : Set (X k)) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
    By basis_at_dimension, the desired result holds
      := basis_at_dimension this
  Choose e ∈ (k : Fin m) → Fin (n k) → X k such that ∀ k, (e k) is a basis of (Set.univ : Set (X k))
    := Classical.axiomOfChoice this
  By Arta.Almanac.FiniteSets.index_finite_family, Nonempty (Fin (∏ k, n k) ≃ ((k : Fin m) → Fin (n k)))
    := Arta.Almanac.FiniteSets.index_finite_family n
  Define ι = Classical.choice this
  Define assemble = fun i : (k : Fin m) → Fin (n k) ↦ fun k ↦ e k (i k)
  Define evaluate = fun (α : MultilinearFunctional (F := F) X) (j : Fin (∏ k, n k)) ↦ α (assemble (ι j))
  We claim that (∀ α β : MultilinearFunctional X, evaluate (α + β) = evaluate α + evaluate β)
    Let α, β ∈ MultilinearFunctional (F := F) X
    We claim that (∀ j, evaluate (α + β) j = (evaluate α + evaluate β) j)
      Let j ∈ Fin (∏ k, n k)
      By multifunc_add_apply, evaluate (α + β) j = (evaluate α + evaluate β) j
        := multifunc_add_apply α β (assemble (ι j))
    Then evaluate (α + β) = evaluate α + evaluate β
      := funext this
  We claim that (∀ a : F, ∀ α : MultilinearFunctional X, evaluate (a • α) = a • evaluate α)
    Let a ∈ F
    Let α ∈ MultilinearFunctional (F := F) X
    We claim that (∀ j, evaluate (a • α) j = (a • evaluate α) j)
      Let j ∈ Fin (∏ k, n k)
      By multifunc_smul_apply, evaluate (a • α) j = (a • evaluate α) j
        := multifunc_smul_apply a α (assemble (ι j))
    Then evaluate (a • α) = a • evaluate α
      := funext this
  Choose R ∈ LinearMap (MultilinearFunctional (F := F) X) (Fin (∏ k, n k) → F) such that
      ∀ α : MultilinearFunctional X, R α = evaluate α
    := ⟨⟨evaluate,
      ‹∀ α β : MultilinearFunctional X, evaluate (α + β) = evaluate α + evaluate β›, this⟩, fun _ ↦ rfl⟩
  We claim that (R is injective)
    Let α, β ∈ MultilinearFunctional (F := F) X
    Suppose R α = R β
    We have evaluate α = evaluate β
      := by
        rw [← ‹∀ α : MultilinearFunctional X, R α = evaluate α› α,
          ← ‹∀ α : MultilinearFunctional X, R α = evaluate α› β]
        exact ‹R α = R β›
    We claim that (∀ i : (k : Fin m) → Fin (n k), α (assemble i) = β (assemble i))
      Let i ∈ (k : Fin m) → Fin (n k)
      Define j = ι.symm i
      We have α (assemble (ι j)) = β (assemble (ι j))
        := congrFun ‹evaluate α = evaluate β› j
      We have ι j = i using Arta.Almanac.FiniteSets.apply_inverse
        := Arta.Almanac.FiniteSets.apply_inverse ι i
      Then α (assemble i) = β (assemble i)
        := by rw [← this]; exact ‹α (assemble (ι j)) = β (assemble (ι j))›
    By multilinear_values_on_bases, ∀ u : (k : Fin m) → X k, α u = β u
      := multilinear_values_on_bases ‹∀ k, IsBasis (e k) Set.univ›
        α.additivity_in_each_slot α.homogeneity_in_each_slot β.additivity_in_each_slot β.homogeneity_in_each_slot this
    By multilinear_functional_ext, the desired result holds
      := multilinear_functional_ext this
  We claim that (R is surjective)
    Let A ∈ Fin (∏ k, n k) → F
    Choose α ∈ MultilinearFunctional (F := F) X such that ∀ j, α (assemble (ι j)) = A j using multilinear_prescribed_basis
      := multilinear_prescribed_basis ‹∀ k, IsBasis (e k) Set.univ› ι A
    We have evaluate α = A
      := funext this
    Take α
    Then R α = A, as desired
      := by rw [‹∀ α : MultilinearFunctional X, R α = evaluate α› α]; exact this
  By 3.63, R is invertible
    := (invertible_iff R).mpr ⟨‹Function.Injective R›, ‹Function.Surjective R›⟩
  By coordinate_dimension, (Set.univ : Set (Fin (∏ k, n k) → F)) is finite-dimensional ∧
      dim (Set.univ : Set (Fin (∏ k, n k) → F)) = ∏ k, n k, and call this coordinates
    := coordinate_dimension (∏ k, n k)
  By finite_dimension_of_invertible and coordinates,
      (Set.univ : Set (MultilinearFunctional (F := F) X)) is finite-dimensional ∧
      dim (Set.univ : Set (MultilinearFunctional (F := F) X)) =
        dim (Set.univ : Set (Fin (∏ k, n k) → F))
    := finite_dimension_of_invertible ‹IsInvertible R› coordinates.1
  We have (Set.univ : Set (MultilinearFunctional (F := F) X)) is finite-dimensional
    := this.1
  By coordinates, dim (Set.univ : Set (MultilinearFunctional (F := F) X)) = ∏ k, n k
    := by
      rw [‹IsFiniteDimensional (Set.univ : Set (MultilinearFunctional X)) ∧
        dim (Set.univ : Set (MultilinearFunctional X)) =
          dim (Set.univ : Set (Fin (∏ k, n k) → F))›.2]
      exact coordinates.2
  Then (MultilinearFunctional (F := F) X) is finite-dimensional ∧
    dim (MultilinearFunctional (F := F) X) = ∏ k, dim (X k)
    := ⟨‹IsFiniteDimensional (Set.univ : Set (MultilinearFunctional X))›, this⟩

Theorem 9.87 dim_multilinear_functionals (dimension of the vector space of multilinear functionals)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose 1 < m.
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Then dim (Set.univ : Set (MultilinearFunctional (F := F) X)) =
    ∏ k, dim (Set.univ : Set (X k)).
Proof
  By multilinear_functionals_finite_dimension, the desired result holds
    := (multilinear_functionals_finite_dimension ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))›).2

@[reducible]
Definition 9.88 MultiTensorSpace (tensor product of multiple vector spaces)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Define MultiTensorSpace = MultilinearFunctional (F := F) (fun k ↦ Dual (V := X k)).

Definition multiTensor (9.88 tensor product of multiple vectors)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let v : (k : Fin m) → X k.
  Define multiTensor v to be the unique t ∈ MultiTensorSpace (F := F) (X := X) such that
    ∀ φ : (k : Fin m) → Dual (V := X k), t φ = ∏ k, φ k (v k).
Proof of existence and uniqueness
  Define evaluate = fun k : Fin m ↦ fun φ : Dual (V := X k) ↦ φ (v k)
  We claim that (∀ k, ∀ φ ψ : Dual (V := X k), evaluate k (φ + ψ) = evaluate k φ + evaluate k ψ)
    Let k ∈ Fin m
    Let φ, ψ ∈ Dual (V := X k)
    By map_add_apply, evaluate k (φ + ψ) = evaluate k φ + evaluate k ψ
      := map_add_apply φ ψ (v k)
  We claim that (∀ k, ∀ a : F, ∀ φ : Dual (V := X k), evaluate k (a • φ) = a ⋅ evaluate k φ)
    Let k ∈ Fin m
    Let a ∈ F
    Let φ ∈ Dual (V := X k)
    By map_smul_apply, evaluate k (a • φ) = a ⋅ evaluate k φ
      := map_smul_apply a φ (v k)
  By product_multilinear_functional, the desired result holds
    := product_multilinear_functional
      ‹∀ k, ∀ φ ψ : Dual (V := X k), evaluate k (φ + ψ) = evaluate k φ + evaluate k ψ› this

Theorem multiTensor_evaluation
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let φ : (k : Fin m) → Dual (V := X k).
  Then ∃ α : MultilinearFunctional X, ∀ u : (k : Fin m) → X k, α u = multiTensor u φ.
Proof
  We have ∀ k, ∀ v w : X k, φ k (v + w) = φ k v + φ k w
    := fun k v w ↦ (φ k).additivity v w
  We have ∀ k, ∀ a : F, ∀ v : X k, φ k (a • v) = a ⋅ φ k v
    := fun k a v ↦ (φ k).homogeneity a v
  By product_multilinear_functional, ∃! α : MultilinearFunctional X,
      ∀ u : (k : Fin m) → X k, α u = ∏ k, φ k (u k)
    := product_multilinear_functional ‹∀ k, ∀ v w : X k, φ k (v + w) = φ k v + φ k w› this
  Choose α ∈ MultilinearFunctional (F := F) X such that ∀ u : (k : Fin m) → X k, α u = ∏ k, φ k (u k)
      using Arta.Almanac.Logic.unique_exists
    := Arta.Almanac.Logic.unique_exists this
  Take α
  Let u ∈ (k : Fin m) → X k
  By multiTensor, the desired result holds
    := by rw [‹∀ u : (k : Fin m) → X k, α u = ∏ k, φ k (u k)› u, multiTensor_spec u φ]

Theorem multiTensor_addition
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let u : (k : Fin m) → X k and k ∈ Fin m and v, w ∈ X k.
  Then multiTensor (Function.update u k (v + w)) = multiTensor (F := F) (Function.update u k v) + multiTensor (F := F) (Function.update u k w).
Proof
  We claim that (∀ φ : (k : Fin m) → Dual (V := X k),
      multiTensor (Function.update u k (v + w)) φ =
        (multiTensor (F := F) (Function.update u k v) + multiTensor (F := F) (Function.update u k w)) φ)
    Let φ ∈ (k : Fin m) → Dual (V := X k)
    Choose α ∈ MultilinearFunctional (F := F) X such that ∀ t : (k : Fin m) → X k, α t = multiTensor t φ,
        and call this values using multiTensor_evaluation
      := multiTensor_evaluation φ
    We have multiTensor (Function.update u k (v + w)) φ =
        multiTensor (Function.update u k v) φ + multiTensor (Function.update u k w) φ using values
      := by rw [← values, ← values, ← values]; exact α.additivity_in_each_slot u k v w
    By multifunc_add_apply, the desired result holds
      := by
        rw [this, multifunc_add_apply (multiTensor (Function.update u k v))
          (multiTensor (Function.update u k w)) φ]
  By multilinear_functional_ext, the desired result holds
    := multilinear_functional_ext this

Theorem multiTensor_homogeneity
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let u : (k : Fin m) → X k and k ∈ Fin m and a ∈ F and v ∈ X k.
  Then multiTensor (Function.update u k (a • v)) = a • multiTensor (Function.update u k v).
Proof
  We claim that (∀ φ : (k : Fin m) → Dual (V := X k),
      multiTensor (Function.update u k (a • v)) φ = (a • multiTensor (Function.update u k v)) φ)
    Let φ ∈ (k : Fin m) → Dual (V := X k)
    Choose α ∈ MultilinearFunctional (F := F) X such that ∀ t : (k : Fin m) → X k, α t = multiTensor t φ,
        and call this values using multiTensor_evaluation
      := multiTensor_evaluation φ
    We have multiTensor (Function.update u k (a • v)) φ = a ⋅ multiTensor (Function.update u k v) φ using values
      := by rw [← values, ← values]; exact α.homogeneity_in_each_slot u k a v
    By multifunc_smul_apply, the desired result holds
      := by rw [this, multifunc_smul_apply a (multiTensor (Function.update u k v)) φ]
  By multilinear_functional_ext, the desired result holds
    := multilinear_functional_ext this

Theorem 9.89 dim_multiTensor (dimension of the tensor product)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose 1 < m.
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Then dim (Set.univ : Set (MultiTensorSpace (F := F) (X := X))) =
    ∏ k, dim (Set.univ : Set (X k)).
Proof
  We claim that (∀ k, (Set.univ : Set (Dual (V := X k))) is finite-dimensional)
    Let k ∈ Fin m
    We have (Set.univ : Set (X k)) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
    By 3.111, the desired result holds
      := (dim_dual this).1
  By 9.87, dim (Set.univ : Set (MultiTensorSpace (F := F) (X := X))) =
      ∏ k, dim (Set.univ : Set (Dual (V := X k)))
    := dim_multilinear_functionals ‹1 < m› this
  We claim that (∀ k, dim (Set.univ : Set (Dual (V := X k))) =
      dim (Set.univ : Set (X k)))
    Let k ∈ Fin m
    We have (Set.univ : Set (X k)) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
    By 3.111, the desired result holds
      := (dim_dual this).2
  We have (fun k ↦ dim (Set.univ : Set (Dual (V := X k)))) =
      (fun k ↦ dim (Set.univ : Set (X k))), and call this dualDimensions
    := funext this
  Then the desired result holds using dualDimensions
    := by rw [dualDimensions] at ‹dim (Set.univ : Set MultiTensorSpace) =
      ∏ k, dim (Set.univ : Set (Dual (V := X k)))›; assumption

Theorem 9.90 multiTensor_basis (basis of a multiple tensor product)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m) and n : Fin m → ℕ.
  Suppose 1 < m.
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Let e : (k : Fin m) → Fin (n k) → X k.
  Suppose ∀ k, n k = dim (Set.univ : Set (X k)).
  Suppose ∀ k, (e k) is a basis of (Set.univ : Set (X k)).
  Then ∀ N : ℕ, ∀ ι : Fin N ≃ ((k : Fin m) → Fin (n k)),
    (fun j ↦ multiTensor (fun k ↦ e k (ι j k))) is a basis of
      (Set.univ : Set (MultiTensorSpace (F := F))).
Proof
  Let N ∈ ℕ
  Let ι ∈ Fin N ≃ ((k : Fin m) → Fin (n k))
  Define assemble = fun i : (k : Fin m) → Fin (n k) ↦ fun k ↦ e k (i k)
  Define b = fun j ↦ multiTensor (F := F) (assemble (ι j))
  We claim that (∀ i : Fin N, ∃ R : Dual (V := MultiTensorSpace (F := F) (X := X)),
      ∀ j, R (b j) = if j = i then 1 else 0)
    Let i ∈ Fin N
    Define φ = fun k ↦ dualBasis (e k) (ι i k)
    Choose R ∈ Dual (V := MultiTensorSpace (F := F) (X := X)) such that
        ∀ t : MultiTensorSpace, R t = t φ using multilinear_evaluation_linear
      := multilinear_evaluation_linear φ
    Take R
    Let j ∈ Fin N
    By multiTensor, R (b j) = ∏ k, φ k (assemble (ι j) k)
      := by
        rw [‹∀ t : MultiTensorSpace, R t = t φ› (b j)]
        exact multiTensor_spec (assemble (ι j)) φ
    We claim that (∀ k, φ k (assemble (ι j) k) = if ι j k = ι i k then 1 else 0)
      Let k ∈ Fin m
      We have (e k) is a basis of (Set.univ : Set (X k))
        := ‹∀ k, IsBasis (e k) Set.univ› k
      By 3.112, the desired result holds
        := (dualBasis_spec (e k)).1 this (ι i k) (ι j k)
    We have (∏ k, φ k (assemble (ι j) k)) = ∏ k, if ι j k = ι i k then 1 else 0
        using Arta.Almanac.FiniteSums.product_equal
      := Arta.Almanac.FiniteSums.product_equal (S := Finset.univ) (fun k _ ↦ this k)
    Then the desired result holds using Arta.Almanac.FiniteSums.family_indicator
      := by
        rw [‹R (b j) = ∏ k, φ k (assemble (ι j) k)›, this]
        exact Arta.Almanac.FiniteSums.family_indicator ι j i
  By separating_functionals_independent, b is linearly independent
    := separating_functionals_independent this
  We claim that (∀ k, (Set.univ : Set (Dual (V := X k))) is finite-dimensional)
    Let k ∈ Fin m
    We have (Set.univ : Set (X k)) is finite-dimensional
      := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
    By 3.111, the desired result holds
      := (dim_dual this).1
  By multilinear_functionals_finite_dimension, (Set.univ : Set (MultiTensorSpace (F := F) (X := X))) is finite-dimensional
    := (multilinear_functionals_finite_dimension this).1
  By Arta.Almanac.FiniteSets.card_finite_family, N = ∏ k, n k
    := Arta.Almanac.FiniteSets.card_finite_family ι
  We have n = fun k ↦ dim (Set.univ : Set (X k)), and call this lengths
    := funext ‹∀ k, n k = dim (Set.univ : Set (X k))›
  We have N = ∏ k, dim (Set.univ : Set (X k)) using lengths
    := by rw [lengths] at ‹N = ∏ k, n k›; exact ‹N = ∏ k, dim (Set.univ : Set (X k))›
  By 9.89, N = dim (Set.univ : Set (MultiTensorSpace (F := F) (X := X)))
    := by rw [this]; exact (dim_multiTensor ‹1 < m› ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))›).symm
  By 2.38, the desired result holds
    := isBasis_of_linIndep ‹IsFiniteDimensional (Set.univ : Set MultiTensorSpace)› this ‹LinIndep b›

Definition 9.91 MultilinearMap (multilinear map)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let U be a vector space over F.
  A multilinear map from X to U is a function Γ : ((k : Fin m) → X k) → U such that
    (additivity in each slot) for all u ∈ ((k : Fin m) → X k) and k ∈ Fin m and v, w ∈ X k,
      Γ (Function.update u k (v + w)) = Γ (Function.update u k v) + Γ (Function.update u k w);
    (homogeneity in each slot) for all u ∈ ((k : Fin m) → X k) and k ∈ Fin m and a ∈ F and v ∈ X k,
      Γ (Function.update u k (a • v)) = a • Γ (Function.update u k v).

Theorem multilinear_map_ext
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let U be a vector space over F.
  Let Γ, Δ ∈ MultilinearMap X U.
  Suppose ∀ u : (k : Fin m) → X k, Γ u = Δ u.
  Then Γ = Δ.
Proof
  We have Γ.toFun = Δ.toFun
    := funext ‹∀ u : (k : Fin m) → X k, Γ u = Δ u›
  Then Γ = Δ
    := (MultilinearMap.mk.injEq Γ.toFun Γ.additivity_in_each_slot Γ.homogeneity_in_each_slot
      Δ.toFun Δ.additivity_in_each_slot Δ.homogeneity_in_each_slot).mpr this

Theorem multiTensor_composition
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose for every k, (X k) is a vector space over F.
  Let U be a vector space over F.
  Let T be a linear map from (MultiTensorSpace (F := F) (X := X)) to U.
  Then ∃! Γ : MultilinearMap X U, ∀ v : (k : Fin m) → X k, Γ v = T (multiTensor v).
Proof
  Define f = fun v : (k : Fin m) → X k ↦ T (multiTensor v)
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
      f (Function.update u k (v + w)) = f (Function.update u k v) + f (Function.update u k w))
    Let u ∈ (k : Fin m) → X k
    Let k ∈ Fin m
    Let v, w ∈ X k
    By multiTensor_addition, T (multiTensor (Function.update u k (v + w))) =
        T (multiTensor (Function.update u k v)) + T (multiTensor (Function.update u k w)), as desired
      := by rw [multiTensor_addition, T.additivity]
  We claim that (∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ a : F, ∀ v : X k,
      f (Function.update u k (a • v)) = a • f (Function.update u k v))
    Let u ∈ (k : Fin m) → X k
    Let k ∈ Fin m
    Let a ∈ F
    Let v ∈ X k
    By multiTensor_homogeneity, T (multiTensor (Function.update u k (a • v))) =
        a • T (multiTensor (Function.update u k v)), as desired
      := by rw [multiTensor_homogeneity, T.homogeneity]
  Choose Γ ∈ MultilinearMap X U such that ∀ v : (k : Fin m) → X k, Γ v = f v
    := ⟨⟨f, ‹∀ u : (k : Fin m) → X k, ∀ k : Fin m, ∀ v w : X k,
      f (Function.update u k (v + w)) = f (Function.update u k v) + f (Function.update u k w)›, this⟩, fun _ ↦ rfl⟩
  Take Γ
  Then ∀ v : (k : Fin m) → X k, Γ v = T (multiTensor v), as desired
    := ‹∀ v : (k : Fin m) → X k, Γ v = f v›
  Let Δ ∈ MultilinearMap X U
    Suppose ∀ v : (k : Fin m) → X k, Δ v = T (multiTensor v)
    We claim that (∀ v : (k : Fin m) → X k, Δ v = Γ v)
      Let v ∈ (k : Fin m) → X k
      We have Δ v
        = T (multiTensor v)
          := ‹∀ v : (k : Fin m) → X k, Δ v = T (multiTensor v)› v
        = Γ v
          := (‹∀ v : (k : Fin m) → X k, Γ v = f v› v).symm
    By multilinear_map_ext, the desired result holds
      := multilinear_map_ext this

Theorem 9.92 multiTensor_universal_property (converting multilinear maps to linear maps)
  Let m ∈ ℕ and X ∈ SetFamily (Fin m).
  Suppose 1 < m.
  Suppose for every k, (X k) is a vector space over F.
  Suppose ∀ k, (Set.univ : Set (X k)) is finite-dimensional.
  Let U be a vector space over F.
  Then the following hold:
    (a) ∀ Γ : MultilinearMap X U,
      ∃! R : LinearMap (MultiTensorSpace (F := F) (X := X)) U,
        ∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v;
    (b) ∀ T : LinearMap (MultiTensorSpace (F := F)) U,
      ∃! Γ : MultilinearMap X U,
        ∀ v : (k : Fin m) → X k, Γ v = T (multiTensor v).
Proof
  We claim that (∀ Γ : MultilinearMap X U,
      ∃! R : LinearMap (F := F) (MultiTensorSpace (X := X)) U,
        ∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v)
    Let Γ ∈ MultilinearMap X U
    Define n = fun k ↦ dim (Set.univ : Set (X k))
    We claim that (∀ k, ∃ e : Fin (n k) → X k, e is a basis of (Set.univ : Set (X k)))
      Let k ∈ Fin m
      We have (Set.univ : Set (X k)) is finite-dimensional
        := ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› k
      By basis_at_dimension, the desired result holds
        := basis_at_dimension this
    Choose e ∈ (k : Fin m) → Fin (n k) → X k such that ∀ k, (e k) is a basis of (Set.univ : Set (X k))
      := Classical.axiomOfChoice this
    By Arta.Almanac.FiniteSets.index_finite_family, Nonempty (Fin (∏ k, n k) ≃ ((k : Fin m) → Fin (n k)))
      := Arta.Almanac.FiniteSets.index_finite_family n
    Define ι = Classical.choice this
    Define assemble = fun i : (k : Fin m) → Fin (n k) ↦ fun k ↦ e k (i k)
    Define b = fun j ↦ multiTensor (F := F) (assemble (ι j))
    By 9.90, b is a basis of (Set.univ : Set MultiTensorSpace)
      := multiTensor_basis ‹1 < m› ‹∀ k, IsFiniteDimensional (Set.univ : Set (X k))› (fun _ ↦ rfl)
        ‹∀ k, IsBasis (e k) Set.univ› (∏ k, n k) ι
    Define images = fun j ↦ Γ (assemble (ι j))
    By 3.4, ∃! R : LinearMap (MultiTensorSpace (X := X)) U, ∀ j, R (b j) = images j
      := linear_map_lemma images this
    Choose R ∈ LinearMap (MultiTensorSpace (F := F) (X := X)) U such that ∀ j, R (b j) = images j
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    By multiTensor_composition, ∃! Δ : MultilinearMap X U,
        ∀ v : (k : Fin m) → X k, Δ v = R (multiTensor v)
      := multiTensor_composition R
    Choose Δ ∈ MultilinearMap X U such that ∀ v : (k : Fin m) → X k, Δ v = R (multiTensor v)
        using Arta.Almanac.Logic.unique_exists
      := Arta.Almanac.Logic.unique_exists this
    We claim that (∀ i : (k : Fin m) → Fin (n k), Δ (assemble i) = Γ (assemble i))
      Let i ∈ (k : Fin m) → Fin (n k)
      Define j = ι.symm i
      We have Δ (assemble (ι j)) = Γ (assemble (ι j))
        := by
          rw [‹∀ v : (k : Fin m) → X k, Δ v = R (multiTensor v)›]
          exact ‹∀ j, R (b j) = images j› j
      We have ι j = i using Arta.Almanac.FiniteSets.apply_inverse
        := Arta.Almanac.FiniteSets.apply_inverse ι i
      Then Δ (assemble i) = Γ (assemble i)
        := by rw [← this]; exact ‹Δ (assemble (ι j)) = Γ (assemble (ι j))›
    By multilinear_values_on_bases, ∀ v : (k : Fin m) → X k, Δ v = Γ v
      := multilinear_values_on_bases ‹∀ k, IsBasis (e k) Set.univ›
        Δ.additivity_in_each_slot Δ.homogeneity_in_each_slot Γ.additivity_in_each_slot Γ.homogeneity_in_each_slot this
    We claim that (∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v)
      Let v ∈ (k : Fin m) → X k
      We have R (multiTensor v)
        = Δ v
          := (‹∀ v : (k : Fin m) → X k, Δ v = R (multiTensor v)› v).symm
        = Γ v
          := ‹∀ v : (k : Fin m) → X k, Δ v = Γ v› v
    Take R
    Then ∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v, as desired
      := ‹∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v›
    Let S ∈ LinearMap (MultiTensorSpace (F := F) (X := X)) U
      Suppose ∀ v : (k : Fin m) → X k, S (multiTensor v) = Γ v
      We claim that (∀ j, S (b j) = R (b j))
        Let j ∈ Fin (∏ k, n k)
        We have b j = multiTensor (assemble (ι j))
          := rfl
        Then S (b j) = R (b j)
          := by
            rw [this, ‹∀ v : (k : Fin m) → X k, S (multiTensor v) = Γ v›,
              ‹∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v›]
      By maps_agree_on_basis, the desired result holds
        := maps_agree_on_basis ‹IsBasis b (Set.univ : Set MultiTensorSpace)› this
  We claim that (∀ T : LinearMap (MultiTensorSpace (F := F)) U,
      ∃! Γ : MultilinearMap X U, ∀ v : (k : Fin m) → X k, Γ v = T (multiTensor v))
    Let T ∈ LinearMap (MultiTensorSpace (F := F) (X := X)) U
    By multiTensor_composition, the desired result holds
      := multiTensor_composition T
  Then (∀ Γ : MultilinearMap X U, ∃! R : LinearMap (MultiTensorSpace (F := F)) U,
      ∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v) ∧
    (∀ T : LinearMap (MultiTensorSpace (F := F)) U, ∃! Γ : MultilinearMap X U,
      ∀ v : (k : Fin m) → X k, Γ v = T (multiTensor v))
    := ⟨‹∀ Γ : MultilinearMap X U,
      ∃! R : LinearMap MultiTensorSpace U,
        ∀ v : (k : Fin m) → X k, R (multiTensor v) = Γ v›, this⟩

end MultipleTensors

end Corpus.Axler
