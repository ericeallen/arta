import Corpus.Axler.Ch9A

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Functions Arta.Almanac.Field Arta.Almanac.FiniteSums
open scoped BigOperators Classical

namespace Corpus.Axler

arta_book source Axler2024

section Forms

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Definition 9.24 vectorPower (power of a vector space)
  Let m ∈ ℕ.
  Define vectorPower m = Fin m → V.

Definition 9.25 MultilinearForm (multilinear form)
  Let m ∈ ℕ.
  A multilinear form of degree m on V is a function α : (Fin m → V) → F such that
    (additivity in each slot) for all u ∈ (Fin m → V) and k ∈ Fin m and v, w ∈ V,
      α (Function.update u k (v + w)) = α (Function.update u k v) + α (Function.update u k w);
    (homogeneity in each slot) for all u ∈ (Fin m → V) and k ∈ Fin m and a ∈ F and v ∈ V,
      α (Function.update u k (a • v)) = a ⋅ α (Function.update u k v).

Definition multilinear_forms (9.25 set of multilinear forms)
  Let m ∈ ℕ.
  Define multilinear_forms m = MultilinearForm (V := V) m.

Theorem multilinear_ext
  Let m ∈ ℕ and α, β ∈ MultilinearForm (V := V) m.
  Suppose ∀ v : Fin m → V, α v = β v.
  Then α = β.
Proof
  We have α.toFun = β.toFun
    := funext ‹∀ v : Fin m → V, α v = β v›
  Then α = β, as desired
    := (MultilinearForm.mk.injEq α.toFun α.additivity_in_each_slot
      α.homogeneity_in_each_slot β.toFun β.additivity_in_each_slot
      β.homogeneity_in_each_slot).mpr this

Definition multilinear_zero (zero multilinear form)
  Let m ∈ ℕ.
  Define multilinear_zero m to be the unique α ∈ MultilinearForm (V := V) m such that
    ∀ v : Fin m → V, α v = 0.
Proof of existence and uniqueness
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V, (0 : F) = 0 + 0
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let v, w ∈ V
    Then (0 : F) = 0 + 0
      := by ring
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ a : F, ∀ v : V, 0 = a ⋅ 0
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let a ∈ F
    Let v ∈ V
    Then 0 = a ⋅ 0
      := by ring
  Choose α ∈ MultilinearForm (V := V) m such that ∀ v : Fin m → V, α v = 0
    := ⟨⟨fun _ ↦ 0,
      ‹∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V, (0 : F) = 0 + 0›, this⟩, fun _ ↦ rfl⟩
  Take α
  Then ∀ v : Fin m → V, α v = 0, as desired
    := ‹∀ v : Fin m → V, α v = 0›
  Let β ∈ MultilinearForm (V := V) m
    Suppose ∀ v : Fin m → V, β v = 0
    We claim that ∀ v : Fin m → V, β v = α v
      Let v ∈ Fin m → V
      Then β v = α v
        := by rw [‹∀ v : Fin m → V, β v = 0›, ‹∀ v : Fin m → V, α v = 0›]
    By multilinear_ext, β = α, as desired
      := multilinear_ext this

noncomputable instance multilinearZero {F : RealOrComplex} {V : Type*} [VectorSpace V F] {m : ℕ} :
    Zero (MultilinearForm (V := V) m) :=
  ⟨_root_.Corpus.Axler.multilinear_zero m⟩

Definition multilinear_add (addition of multilinear forms)
  Let m ∈ ℕ and α, β ∈ MultilinearForm (V := V) m.
  Define α + β to be the unique γ ∈ MultilinearForm (V := V) m such that
    ∀ v : Fin m → V, γ v = α v + β v.
Proof of existence and uniqueness
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
      α (Function.update u k (v + w)) + β (Function.update u k (v + w)) =
        (α (Function.update u k v) + β (Function.update u k v)) +
        (α (Function.update u k w) + β (Function.update u k w))
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let v, w ∈ V
    Then α (Function.update u k (v + w)) + β (Function.update u k (v + w)) =
        (α (Function.update u k v) + β (Function.update u k v)) +
        (α (Function.update u k w) + β (Function.update u k w))
      := by rw [MultilinearForm.additivity_in_each_slot, MultilinearForm.additivity_in_each_slot]; ring
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ a : F, ∀ v : V,
      α (Function.update u k (a • v)) + β (Function.update u k (a • v)) =
        a ⋅ (α (Function.update u k v) + β (Function.update u k v))
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let a ∈ F
    Let v ∈ V
    Then α (Function.update u k (a • v)) + β (Function.update u k (a • v)) =
        a ⋅ (α (Function.update u k v) + β (Function.update u k v))
      := by rw [MultilinearForm.homogeneity_in_each_slot, MultilinearForm.homogeneity_in_each_slot]; ring
  Choose γ ∈ MultilinearForm (V := V) m such that ∀ v : Fin m → V, γ v = α v + β v
    := ⟨⟨fun v ↦ α v + β v,
      ‹∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
        α (Function.update u k (v + w)) + β (Function.update u k (v + w)) =
          (α (Function.update u k v) + β (Function.update u k v)) +
          (α (Function.update u k w) + β (Function.update u k w))›, this⟩, fun _ ↦ rfl⟩
  Take γ
  Then ∀ v : Fin m → V, γ v = α v + β v, as desired
    := ‹∀ v : Fin m → V, γ v = α v + β v›
  Let δ ∈ MultilinearForm (V := V) m
    Suppose ∀ v : Fin m → V, δ v = α v + β v
    We claim that ∀ v : Fin m → V, δ v = γ v
      Let v ∈ Fin m → V
      Then δ v = γ v
        := by rw [‹∀ v : Fin m → V, δ v = α v + β v›, ‹∀ v : Fin m → V, γ v = α v + β v›]
    By multilinear_ext, δ = γ, as desired
      := multilinear_ext this

Definition multilinear_smul (scalar multiplication of multilinear forms)
  Let m ∈ ℕ and a ∈ F and α ∈ MultilinearForm (V := V) m.
  Define a • α to be the unique β ∈ MultilinearForm (V := V) m such that
    ∀ v : Fin m → V, β v = a ⋅ α v.
Proof of existence and uniqueness
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
      a ⋅ α (Function.update u k (v + w)) =
        a ⋅ α (Function.update u k v) + a ⋅ α (Function.update u k w)
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let v, w ∈ V
    Then a ⋅ α (Function.update u k (v + w)) =
        a ⋅ α (Function.update u k v) + a ⋅ α (Function.update u k w)
      := by rw [MultilinearForm.additivity_in_each_slot]; ring
  We claim that ∀ u : Fin m → V, ∀ k : Fin m, ∀ b : F, ∀ v : V,
      a ⋅ α (Function.update u k (b • v)) = b ⋅ (a ⋅ α (Function.update u k v))
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let b ∈ F
    Let v ∈ V
    Then a ⋅ α (Function.update u k (b • v)) = b ⋅ (a ⋅ α (Function.update u k v))
      := by rw [MultilinearForm.homogeneity_in_each_slot]; ring
  Choose β ∈ MultilinearForm (V := V) m such that ∀ v : Fin m → V, β v = a ⋅ α v
    := ⟨⟨fun v ↦ a ⋅ α v,
      ‹∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
        a ⋅ α (Function.update u k (v + w)) =
          a ⋅ α (Function.update u k v) + a ⋅ α (Function.update u k w)›, this⟩, fun _ ↦ rfl⟩
  Take β
  Then ∀ v : Fin m → V, β v = a ⋅ α v, as desired
    := ‹∀ v : Fin m → V, β v = a ⋅ α v›
  Let γ ∈ MultilinearForm (V := V) m
    Suppose ∀ v : Fin m → V, γ v = a ⋅ α v
    We claim that ∀ v : Fin m → V, γ v = β v
      Let v ∈ Fin m → V
      Then γ v = β v
        := by rw [‹∀ v : Fin m → V, γ v = a ⋅ α v›, ‹∀ v : Fin m → V, β v = a ⋅ α v›]
    By multilinear_ext, γ = β, as desired
      := multilinear_ext this

noncomputable instance multilinearAdd {F : RealOrComplex} {V : Type*} [VectorSpace V F] {m : ℕ} :
    Add (MultilinearForm (V := V) m) := ⟨multilinear_add⟩

noncomputable instance multilinearSMul {F : RealOrComplex} {V : Type*} [VectorSpace V F] {m : ℕ} :
    SMul F (MultilinearForm (V := V) m) := ⟨multilinear_smul⟩

Theorem multilinear_zero_apply
  Let m ∈ ℕ and v : Fin m → V.
  Then (0 : MultilinearForm m) v = 0.
Proof
  Then (0 : MultilinearForm m) v = 0
    := multilinear_zero_spec m v

Theorem multilinear_add_apply
  Let m ∈ ℕ and α, β ∈ MultilinearForm (V := V) m and v : Fin m → V.
  Then (α + β) v = α v + β v.
Proof
  Then (α + β) v = α v + β v
    := multilinear_add_spec α β v

Theorem multilinear_smul_apply
  Let m ∈ ℕ and a ∈ F and α ∈ MultilinearForm (V := V) m and v : Fin m → V.
  Then (a • α) v = a ⋅ α v.
Proof
  Then (a • α) v = a ⋅ α v
    := multilinear_smul_spec a α v

Theorem multilinear_forms_vector_space (multilinear forms form a vector space)
  Let m ∈ ℕ.
  Then (MultilinearForm (V := V) m), with the additive identity, addition and scalar multiplication,
    is a vector space over F.
Proof
  We claim that (∀ β γ : MultilinearForm (V := V) m, β + γ = γ + β)
    Let β, γ ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, (β + γ) v = (γ + β) v
      Let v ∈ Fin m → V
      Then (β + γ) v = (γ + β) v
        := by simp only [multilinear_add_apply]; ring
    By multilinear_ext, β + γ = γ + β, as desired
      := multilinear_ext this
  We claim that (∀ α β γ : MultilinearForm (V := V) m, (α + β) + γ = α + (β + γ))
    Let α, β, γ ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, ((α + β) + γ) v = (α + (β + γ)) v
      Let v ∈ Fin m → V
      Then ((α + β) + γ) v = (α + (β + γ)) v
        := by simp only [multilinear_add_apply]; ring
    By multilinear_ext, (α + β) + γ = α + (β + γ), as desired
      := multilinear_ext this
  We claim that (∀ a b : F, ∀ β : MultilinearForm (V := V) m, (a ⋅ b) • β = a • (b • β))
    Let a, b ∈ F
    Let β ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, ((a ⋅ b) • β) v = (a • (b • β)) v
      Let v ∈ Fin m → V
      Then ((a ⋅ b) • β) v = (a • (b • β)) v
        := by simp only [multilinear_smul_apply]; ring
    By multilinear_ext, (a ⋅ b) • β = a • (b • β), as desired
      := multilinear_ext this
  We claim that (∀ β : MultilinearForm (V := V) m, β + 0 = β)
    Let β ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, (β + 0) v = β v
      Let v ∈ Fin m → V
      Then (β + 0) v = β v
        := by simp only [multilinear_add_apply, multilinear_zero_apply]; ring
    By multilinear_ext, β + 0 = β, as desired
      := multilinear_ext this
  We claim that (∀ β : MultilinearForm (V := V) m, ∃ γ : MultilinearForm (V := V) m, β + γ = 0)
    Let β ∈ MultilinearForm (V := V) m
    Take (-1 : F) • β
    We claim that ∀ v : Fin m → V, (β + (-1 : F) • β) v = (0 : MultilinearForm m) v
      Let v ∈ Fin m → V
      Then (β + (-1 : F) • β) v = (0 : MultilinearForm m) v
        := by simp only [multilinear_add_apply, multilinear_smul_apply, multilinear_zero_apply]; ring
    By multilinear_ext, β + (-1 : F) • β = 0, as desired
      := multilinear_ext this
  We claim that (∀ β : MultilinearForm (V := V) m, (1 : F) • β = β)
    Let β ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, ((1 : F) • β) v = β v
      Let v ∈ Fin m → V
      Then ((1 : F) • β) v = β v
        := by simp only [multilinear_smul_apply]; ring
    By multilinear_ext, (1 : F) • β = β, as desired
      := multilinear_ext this
  We claim that (∀ a : F, ∀ β γ : MultilinearForm (V := V) m, a • (β + γ) = a • β + a • γ)
    Let a ∈ F
    Let β, γ ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, (a • (β + γ)) v = (a • β + a • γ) v
      Let v ∈ Fin m → V
      Then (a • (β + γ)) v = (a • β + a • γ) v
        := by simp only [multilinear_add_apply, multilinear_smul_apply]; ring
    By multilinear_ext, a • (β + γ) = a • β + a • γ, as desired
      := multilinear_ext this
  We claim that (∀ a b : F, ∀ β : MultilinearForm (V := V) m, (a + b) • β = a • β + b • β)
    Let a, b ∈ F
    Let β ∈ MultilinearForm (V := V) m
    We claim that ∀ v : Fin m → V, ((a + b) • β) v = (a • β + b • β) v
      Let v ∈ Fin m → V
      Then ((a + b) • β) v = (a • β + b • β) v
        := by simp only [multilinear_add_apply, multilinear_smul_apply]; ring
    By multilinear_ext, (a + b) • β = a • β + b • β, as desired
      := multilinear_ext this
  Then (MultilinearForm (V := V) m), with the additive identity, addition and scalar multiplication,
      is a vector space over F, as desired
    := ⟨‹∀ β γ : MultilinearForm m, β + γ = γ + β›,
      ‹∀ α β γ : MultilinearForm m, (α + β) + γ = α + (β + γ)›,
      ‹∀ a b : F, ∀ β : MultilinearForm m, (a ⋅ b) • β = a • (b • β)›,
      ‹∀ β : MultilinearForm m, β + 0 = β›,
      ‹∀ β : MultilinearForm m, ∃ γ : MultilinearForm m, β + γ = 0›,
      ‹∀ β : MultilinearForm m, (1 : F) • β = β›,
      ‹∀ a : F, ∀ β γ : MultilinearForm m, a • (β + γ) = a • β + a • γ›, this⟩

Definition 9.27 IsAlternatingMultilinear (alternating multilinear form)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  α is an alternating multilinear form iff
    ∀ v : Fin m → V, (∃ j k : Fin m, j ≠ k ∧ v j = v k) → α v = 0.

Definition alternating_multilinear_forms (9.27 set of alternating multilinear forms)
  Let m ∈ ℕ.
  Define alternating_multilinear_forms m =
    {α : MultilinearForm (V := V) m | α is an alternating multilinear form}.

Theorem alternating_multilinear_subspace (alternating forms form a subspace)
  Let m ∈ ℕ.
  Then (alternating_multilinear_forms (V := V) m) is a subspace of (MultilinearForm (V := V) m).
Proof
  We claim that (0 : MultilinearForm (V := V) m) ∈ alternating_multilinear_forms m
    Let v ∈ Fin m → V
    Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
    Then (0 : MultilinearForm m) v = 0
      := multilinear_zero_apply v
  We claim that (∀ α ∈ alternating_multilinear_forms (V := V) m,
      ∀ β ∈ alternating_multilinear_forms m, α + β ∈ alternating_multilinear_forms m)
    Let α, β ∈ alternating_multilinear_forms (V := V) m
    Let v ∈ Fin m → V
    Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
    We have α v = 0
      := ‹α ∈ alternating_multilinear_forms m› v ‹∃ j k : Fin m, j ≠ k ∧ v j = v k›
    We have β v = 0
      := ‹β ∈ alternating_multilinear_forms m› v ‹∃ j k : Fin m, j ≠ k ∧ v j = v k›
    Then (α + β) v = 0
      := by rw [multilinear_add_apply, ‹α v = 0›, this]; ring
  We claim that (∀ a : F, ∀ α ∈ alternating_multilinear_forms (V := V) m,
      a • α ∈ alternating_multilinear_forms m)
    Let a ∈ F
    Let α ∈ alternating_multilinear_forms (V := V) m
    Let v ∈ Fin m → V
    Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
    We have α v = 0
      := ‹α ∈ alternating_multilinear_forms m› v ‹∃ j k : Fin m, j ≠ k ∧ v j = v k›
    Then (a • α) v = 0
      := by rw [multilinear_smul_apply, this]; ring
  By 1.34, (alternating_multilinear_forms (V := V) m) is a subspace of (MultilinearForm (V := V) m), as desired
    := (subspace_iff _).mpr ⟨‹0 ∈ alternating_multilinear_forms m›,
      ‹∀ α ∈ alternating_multilinear_forms m,
        ∀ β ∈ alternating_multilinear_forms m, α + β ∈ alternating_multilinear_forms m›, this⟩


Theorem multilinear_zero_slot
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m and v : Fin m → V and k ∈ Fin m.
  Then α (Function.update v k 0) = 0.
Proof
  We have α (Function.update v k ((0 : F) • (0 : V))) = 0 ⋅ α (Function.update v k 0)
    := MultilinearForm.homogeneity_in_each_slot α v k 0 0
  Then α (Function.update v k 0) = 0
    := by rw [zero_smul, Arta.Almanac.RealOrComplex.zero_mul] at this; exact this

Theorem multilinear_combination_slot
  Let m, n ∈ ℕ and α ∈ MultilinearForm (V := V) m and v : Fin m → V and k ∈ Fin m.
  Let a : Fin n → F and w : Fin n → V.
  Then α (Function.update v k (∑ j, a j • w j)) = ∑ j, a j ⋅ α (Function.update v k (w j)).
Proof
  Define slot = fun x : V ↦ α (Function.update v k x)
  By multilinear_zero_slot, α (Function.update v k 0) = 0
    := multilinear_zero_slot α v k
  We have α (Function.update v k (∑ j, a j • w j)) =
      ∑ j, α (Function.update v k (a j • w j)) using sum_map
    := sum_map Finset.univ (f := slot) _
      ‹α (Function.update v k 0) = 0› (fun x y ↦ MultilinearForm.additivity_in_each_slot α v k x y)
  We claim that ∀ j : Fin n, α (Function.update v k (a j • w j)) =
      a j ⋅ α (Function.update v k (w j))
    Let j ∈ Fin n
    Then α (Function.update v k (a j • w j)) = a j ⋅ α (Function.update v k (w j))
      := MultilinearForm.homogeneity_in_each_slot α v k (a j) (w j)
  Then α (Function.update v k (∑ j, a j • w j)) = ∑ j, a j ⋅ α (Function.update v k (w j))
    := by rw [‹α (Function.update v k (∑ j, a j • w j)) = ∑ j, α (Function.update v k (a j • w j))›]
          exact sum_equal (S := Finset.univ) (fun j _ ↦ this j)

Theorem multilinear_tail
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) (m + 1) and x ∈ V.
  Then ∃ β : MultilinearForm m, ∀ v : Fin m → V, β v = α (Fin.cons (α := fun _ ↦ V) x v).
Proof
  We claim that (∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
      α (Fin.cons (α := fun _ ↦ V) x (Function.update u k (v + w))) =
        α (Fin.cons (α := fun _ ↦ V) x (Function.update u k v)) + α (Fin.cons (α := fun _ ↦ V) x (Function.update u k w)))
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let v, w ∈ V
    Then α (Fin.cons (α := fun _ ↦ V) x (Function.update u k (v + w))) =
        α (Fin.cons (α := fun _ ↦ V) x (Function.update u k v)) + α (Fin.cons (α := fun _ ↦ V) x (Function.update u k w))
        using Arta.Almanac.FiniteSets.tuple_cons_update
      := by rw [Arta.Almanac.FiniteSets.tuple_cons_update, Arta.Almanac.FiniteSets.tuple_cons_update,
        Arta.Almanac.FiniteSets.tuple_cons_update, MultilinearForm.additivity_in_each_slot]
  We claim that (∀ u : Fin m → V, ∀ k : Fin m, ∀ a : F, ∀ v : V,
      α (Fin.cons (α := fun _ ↦ V) x (Function.update u k (a • v))) = a ⋅ α (Fin.cons (α := fun _ ↦ V) x (Function.update u k v)))
    Let u ∈ Fin m → V
    Let k ∈ Fin m
    Let a ∈ F
    Let v ∈ V
    Then α (Fin.cons (α := fun _ ↦ V) x (Function.update u k (a • v))) = a ⋅ α (Fin.cons (α := fun _ ↦ V) x (Function.update u k v))
        using Arta.Almanac.FiniteSets.tuple_cons_update
      := by rw [Arta.Almanac.FiniteSets.tuple_cons_update, Arta.Almanac.FiniteSets.tuple_cons_update,
        MultilinearForm.homogeneity_in_each_slot]
  Define form = fun v : Fin m → V ↦ α (Fin.cons (α := fun _ ↦ V) x v)
  Then ∃ β : MultilinearForm m, ∀ v : Fin m → V, β v = α (Fin.cons (α := fun _ ↦ V) x v)
    := ⟨⟨form, ‹∀ u : Fin m → V, ∀ k : Fin m, ∀ v w : V,
      α (Fin.cons (α := fun _ ↦ V) x (Function.update u k (v + w))) =
        α (Fin.cons (α := fun _ ↦ V) x (Function.update u k v)) + α (Fin.cons (α := fun _ ↦ V) x (Function.update u k w))›, this⟩, fun _ ↦ rfl⟩

Theorem multilinear_cons_combination
  Let m, n ∈ ℕ and α ∈ MultilinearForm (V := V) (m + 1) and v : Fin m → V.
  Let e : Fin n → V and a : Fin n → F.
  Then α (Fin.cons (α := fun _ ↦ V) (∑ j, a j • e j) v) = ∑ j, a j ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v).
Proof
  By multilinear_combination_slot, α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (∑ j, a j • e j)) =
      ∑ j, a j ⋅ α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (e j))
    := multilinear_combination_slot α (Fin.cons (α := fun _ ↦ V) 0 v) 0 a e
  We have α (Fin.cons (α := fun _ ↦ V) (∑ j, a j • e j) v) =
      ∑ j, a j ⋅ α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (e j)) using Arta.Almanac.FiniteSets.tuple_update_zero
    := by rw [Arta.Almanac.FiniteSets.tuple_update_zero] at this; exact this
  We claim that (∀ j : Fin n, a j ⋅ α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (e j)) =
      a j ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v))
    Let j ∈ Fin n
    Then a j ⋅ α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (e j)) = a j ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v)
        using Arta.Almanac.FiniteSets.tuple_update_zero
      := by rw [Arta.Almanac.FiniteSets.tuple_update_zero]
  Then α (Fin.cons (α := fun _ ↦ V) (∑ j, a j • e j) v) = ∑ j, a j ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v)
    := by rw [‹α (Fin.cons (α := fun _ ↦ V) (∑ j, a j • e j) v) =
            ∑ j, a j ⋅ α (Function.update (Fin.cons (α := fun _ ↦ V) 0 v) 0 (e j))›]
          exact sum_equal (S := Finset.univ) (fun j _ ↦ this j)

Theorem multilinear_expansion
  Let n ∈ ℕ and e : Fin n → V and m ∈ ℕ.
  Then ∀ α : MultilinearForm m, ∀ b : Fin n → Fin m → F,
    α (fun k ↦ ∑ j, b j k • e j) =
      ∑ r : Fin m → Fin n, (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)).
Proof
  We use induction on m
  Case 0
    Let α ∈ MultilinearForm (V := V) 0
    Let b ∈ Fin n → Fin 0 → F
    Define term = fun r : Fin 0 → Fin n ↦ (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k))
    We have (∑ r : Fin 0 → Fin n, term r) = term Fin.elim0 using sum_empty_tuple
      := sum_empty_tuple term
    We have (∏ k : Fin 0, b (Fin.elim0 k) k) = 1 using product_empty
      := product_empty _
    We have (fun k : Fin 0 ↦ ∑ j, b j k • e j) = (fun k ↦ e (Fin.elim0 k)), and call this emptyInput
        using Arta.Almanac.FiniteSets.empty_tuple_equal
      := Arta.Almanac.FiniteSets.empty_tuple_equal _ _
    We have (∑ r : Fin 0 → Fin n, term r) =
        ∑ r : Fin 0 → Fin n, (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)), and call this emptySum
      := rfl
    We have term Fin.elim0 = (∏ k, b (Fin.elim0 k) k) ⋅ α (fun k ↦ e (Fin.elim0 k)), and call this emptyTermValue
      := rfl
    By emptyTermValue, term Fin.elim0 = α (fun k ↦ e (Fin.elim0 k)), and call this emptyTerm
      := by rw [emptyTermValue, ‹(∏ k : Fin 0, b (Fin.elim0 k) k) = 1›]; ring
    By emptySum, emptyTerm and emptyInput, α (fun k ↦ ∑ j, b j k • e j) =
        ∑ r : Fin 0 → Fin n, (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)), as desired
      := by rw [← emptySum, ‹(∑ r : Fin 0 → Fin n, term r) = term Fin.elim0›, emptyTerm,
        emptyInput]
  Case m + 1
    Let α ∈ MultilinearForm (V := V) (m + 1)
    Let b ∈ Fin n → Fin (m + 1) → F
    Define weights = fun (j : Fin n) (k : Fin m) ↦ b j k.succ
    Define v = fun k : Fin m ↦ ∑ j, weights j k • e j
    Define terms = fun r : Fin (m + 1) → Fin n ↦ (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k))
    We have ∀ r : Fin (m + 1) → Fin n, terms r = (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)), and call this termValues
      := fun _ ↦ rfl
    We have (fun k ↦ ∑ j, b j k • e j) = Fin.cons (α := fun _ ↦ V) (∑ j, b j 0 • e j) v
        using Arta.Almanac.FiniteSets.tuple_cons_tail
      := (Arta.Almanac.FiniteSets.tuple_cons_tail _).symm
    By multilinear_cons_combination, α (fun k ↦ ∑ j, b j k • e j) = ∑ j, b j 0 ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v), and call this headExpansion
      := by rw [this]; exact multilinear_cons_combination α v e (fun j ↦ b j 0)
    We claim that (∀ j : Fin n, b j 0 ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v) = ∑ r : Fin m → Fin n, terms (Fin.cons (α := fun _ ↦ Fin n) j r))
      Let j ∈ Fin n
      Choose β ∈ MultilinearForm (V := V) m such that ∀ w : Fin m → V, β w = α (Fin.cons (α := fun _ ↦ V) (e j) w)
          using multilinear_tail
        := multilinear_tail α (e j)
      By the induction hypothesis, β v = ∑ r : Fin m → Fin n, (∏ k, weights (r k) k) ⋅ β (fun k ↦ e (r k))
        := ih β weights
      We have α (Fin.cons (α := fun _ ↦ V) (e j) v) = ∑ r : Fin m → Fin n, (∏ k, weights (r k) k) ⋅ β (fun k ↦ e (r k))
        := by rw [← ‹∀ w : Fin m → V, β w = α (Fin.cons (α := fun _ ↦ V) (e j) w)› v]; exact this
      We have b j 0 ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v) =
          ∑ r : Fin m → Fin n, b j 0 ⋅ ((∏ k, weights (r k) k) ⋅ β (fun k ↦ e (r k))), and call this tailExpansion using mul_sum
        := by rw [this, mul_sum]
      We claim that (∀ r : Fin m → Fin n,
          b j 0 ⋅ ((∏ k, weights (r k) k) ⋅ β (fun k ↦ e (r k))) = terms (Fin.cons (α := fun _ ↦ Fin n) j r))
        Let r ∈ Fin m → Fin n
        We have β (fun k ↦ e (r k)) = α (Fin.cons (α := fun _ ↦ V) (e j) (fun k ↦ e (r k))), and call this betaValue
          := ‹∀ w : Fin m → V, β w = α (Fin.cons (α := fun _ ↦ V) (e j) w)› _
        We have (fun k ↦ e (Fin.cons (α := fun _ ↦ Fin n) j r k)) = Fin.cons (α := fun _ ↦ V) (e j) (fun k ↦ e (r k)), and call this consValues
            using Arta.Almanac.FiniteSets.tuple_map_cons
          := Arta.Almanac.FiniteSets.tuple_map_cons e j r
        We have (∏ k, b (Fin.cons (α := fun _ ↦ Fin n) j r k) k) = b j 0 ⋅ ∏ k, weights (r k) k using product_tuple_cons
          := product_tuple_cons b j r
        By termValues, betaValue and consValues, b j 0 ⋅ ((∏ k, weights (r k) k) ⋅ β (fun k ↦ e (r k))) = terms (Fin.cons (α := fun _ ↦ Fin n) j r)
          := by rw [termValues, this, consValues, betaValue]; ring
      By tailExpansion, b j 0 ⋅ α (Fin.cons (α := fun _ ↦ V) (e j) v) = ∑ r : Fin m → Fin n, terms (Fin.cons (α := fun _ ↦ Fin n) j r)
        := by rw [tailExpansion]; exact sum_equal (S := Finset.univ) (fun r _ ↦ this r)
    By headExpansion, α (fun k ↦ ∑ j, b j k • e j) = ∑ j : Fin n, ∑ r : Fin m → Fin n, terms (Fin.cons (α := fun _ ↦ Fin n) j r)
      := by rw [headExpansion]; exact sum_equal (S := Finset.univ) (fun j _ ↦ this j)
    Then α (fun k ↦ ∑ j, b j k • e j) =
        ∑ r : Fin (m + 1) → Fin n, (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)), as desired using sum_tuple_cons
      := by rw [this]; exact (sum_tuple_cons terms).symm

Theorem 9.28 alternating_apply_dependent (alternating multilinear forms and linear dependence)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m and v : Fin m → V.
  Suppose 0 < m.
  Suppose α is an alternating multilinear form.
  Suppose v is linearly dependent.
  Then α v = 0.
Proof
  Choose k ∈ Fin m such that v k ∈ span (before v k) using 2.19
    := (linear_dependence_lemma ‹LinDep v›).1
  Choose b ∈ Fin ((List.ofFn v).take k.val).length → F such that
      v k = ∑ j, b j • before v k j
    := ‹v k ∈ span (before v k)›
  We have α v = α (Function.update v k (∑ j, b j • before v k j))
    := by rw [← ‹v k = ∑ j, b j • before v k j›, update_unchanged]
  By multilinear_combination_slot, we have α v =
      ∑ j, b j ⋅ α (Function.update v k (before v k j))
    := by rw [this]; exact multilinear_combination_slot α v k b (before v k)
  We claim that ∀ j : Fin ((List.ofFn v).take k.val).length,
      b j ⋅ α (Function.update v k (before v k j)) = 0
    Let j ∈ Fin ((List.ofFn v).take k.val).length
    Choose i ∈ Fin m such that i < k ∧ before v k j = v i using before_index
      := before_index j
    We have i ≠ k
      := by omega
    We have Function.update v k (before v k j) i = Function.update v k (before v k j) k
      := by rw [update_other (j := i) _ _ ‹i ≠ k›, update_value, ‹i < k ∧ before v k j = v i›.2]
    We have α (Function.update v k (before v k j)) = 0
      := ‹IsAlternatingMultilinear α› _ ⟨i, k, ‹i ≠ k›, this⟩
    Then b j ⋅ α (Function.update v k (before v k j)) = 0
      := by rw [this]; ring
  Then α v = 0, as desired using sum_equal and sum_zero
    := by rw [‹α v = ∑ j, b j ⋅ α (Function.update v k (before v k j))›,
          sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
          exact sum_zero _


Theorem 9.29 alternating_zero_of_degree_gt_dim (no nonzero alternating forms above dimension)
  Suppose V is finite-dimensional.
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m.
  Suppose dim V < m.
  Then (α is an alternating multilinear form) ↔ α = 0.
Proof
  First suppose α is an alternating multilinear form
    Choose e ∈ Fin (dim V) → V such that e is a basis of V
        using basis_at_dimension
      := basis_at_dimension ‹IsFiniteDimensional V›
    We have 0 < m
      := by omega
    We claim that ∀ v : Fin m → V, α v = (0 : MultilinearForm m) v
      Let v ∈ Fin m → V
      We claim that v is linearly dependent
        Suppose v is linearly independent
        By 2.22, m ≤ dim V
          := length_le_length ‹IsFiniteDimensional V›
            ‹LinIndep v› ‹IsBasis e V›.2
        Because dim V < m, ¬ (m ≤ dim V), a contradiction
          := by omega
      By 9.28, α v = 0
        := alternating_apply_dependent ‹0 < m› ‹IsAlternatingMultilinear α› this
      Then α v = (0 : MultilinearForm m) v
        := by rw [multilinear_zero_apply v]; exact this
    By multilinear_ext, α = 0, as desired
      := multilinear_ext this
  Conversely, suppose α = 0
    Let v ∈ Fin m → V
    Suppose ∃ j k : Fin m, j ≠ k ∧ v j = v k
    Then α v = 0, as desired
      := by rw [‹α = 0›, multilinear_zero_apply]


Theorem 9.30 alternating_swap (swapping input vectors in an alternating multilinear form)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m and v : Fin m → V.
  Suppose 0 < m.
  Suppose α is an alternating multilinear form.
  Let j, k ∈ Fin m.
  Suppose j ≠ k.
  Then α (Function.update (Function.update v j (v k)) k (v j)) = -α v.
Proof
  We claim that ∀ x : V, α (Function.update (Function.update v j x) k x) = 0
    Let x ∈ V
    We have Function.update (Function.update v j x) k x j =
        Function.update (Function.update v j x) k x k
      := by rw [update_other _ _ ‹j ≠ k›, update_value, update_value]
    Then α (Function.update (Function.update v j x) k x) = 0
      := ‹IsAlternatingMultilinear α› _ ⟨j, k, ‹j ≠ k›, this⟩
  We have 0 = α (Function.update (Function.update v j (v j + v k)) k (v j + v k))
    := (this (v j + v k)).symm
  We claim that ∀ a b x : V,
      α (Function.update (Function.update v j (a + b)) k x) =
        α (Function.update (Function.update v j a) k x) +
        α (Function.update (Function.update v j b) k x)
    Let a, b, x ∈ V
    Then α (Function.update (Function.update v j (a + b)) k x) =
        α (Function.update (Function.update v j a) k x) +
        α (Function.update (Function.update v j b) k x)
      := by rw [update_commute _ _ _ ‹j ≠ k›, update_commute _ _ _ ‹j ≠ k›,
        update_commute _ _ _ ‹j ≠ k›]; exact MultilinearForm.additivity_in_each_slot α _ j a b
  We have α (Function.update (Function.update v j (v j + v k)) k (v j + v k)) =
      α (Function.update (Function.update v j (v j)) k (v j)) +
      α (Function.update (Function.update v j (v k)) k (v j)) +
      α (Function.update (Function.update v j (v j)) k (v k)) +
      α (Function.update (Function.update v j (v k)) k (v k))
    := by rw [MultilinearForm.additivity_in_each_slot, this, this]; ring
  We have α (Function.update (Function.update v j (v k)) k (v j)) + α v = 0
    := by
      rw [‹∀ x : V, α (Function.update (Function.update v j x) k x) = 0› (v j),
      ‹∀ x : V, α (Function.update (Function.update v j x) k x) = 0› (v k),
      update_unchanged, update_unchanged] at this
      rw [← ‹0 = α (Function.update (Function.update v j (v j + v k)) k (v j + v k))›] at this
      rw [this]
      ring
  Then α (Function.update (Function.update v j (v k)) k (v j)) = -α v, as desired using add_eq_neg
    := (add_eq_neg _ _).mp this


end Forms

Definition 9.31 IsPermutation (permutation)
  Let m ∈ ℕ and j : Fin m → Fin m.
  j is a permutation iff j is a bijection.

Definition permutations (9.31 set of permutations)
  Let m ∈ ℕ.
  Define permutations m = {j : Fin m → Fin m | j is a permutation}.

abbrev Permutation (m : ℕ) := {j : Fin m → Fin m // IsPermutation j}

noncomputable instance {m : ℕ} : Fintype (Permutation m) := Subtype.fintype _

Definition 9.32 permutationSign (sign of a permutation)
  Let m ∈ ℕ and j : Fin m → Fin m.
  Define permutationSign j = (-1) ^
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ j p.2 < j p.1)).card.

Theorem permutationSign_identity
  Let m ∈ ℕ.
  Then permutationSign (fun k : Fin m ↦ k) = 1.
Proof
  We claim that ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)), ¬ (p.1 < p.2 ∧ p.2 < p.1)
    Let p ∈ (Finset.univ : Finset (Fin m × Fin m))
    Then ¬ (p.1 < p.2 ∧ p.2 < p.1)
      := by omega
  We have Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ p.2 < p.1) = ∅
      using Arta.Almanac.FiniteSets.filter_empty_iff
    := (Arta.Almanac.FiniteSets.filter_empty_iff _).mpr this
  Then permutationSign (fun k : Fin m ↦ k) = 1 using Arta.Almanac.FiniteSets.card_empty
    := by rw [permutationSign, this, Arta.Almanac.FiniteSets.card_empty]; norm_num

Definition pairDisorder
  Let m ∈ ℕ and σ : Fin m → Fin m and p, q ∈ Fin m.
  Define pairDisorder σ p q = if (p < q ↔ σ p < σ q) then (0 : ℤ) else 1.

Theorem pairDisorder_symmetric
  Let m ∈ ℕ and σ : Fin m → Fin m.
  Suppose σ is a permutation.
  Let p, q ∈ Fin m.
  Then pairDisorder σ p q = pairDisorder σ q p.
Proof
  We have σ p = σ q ↔ p = q
    := ‹IsPermutation σ›.1.eq_iff
  Then pairDisorder σ p q = pairDisorder σ q p
    := by simp only [pairDisorder, Fin.lt_def, Fin.ext_iff] at *; omega

Theorem pairDisorder_count
  Let m ∈ ℕ and σ : Fin m → Fin m.
  Suppose σ is a permutation.
  Then (∑ p, ∑ q, pairDisorder σ p q) =
    2 ⋅ (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card.
Proof
  Define inverted = fun p q : Fin m ↦ p < q ∧ σ q < σ p
  Define I = fun p q : Fin m ↦ if p < q ∧ σ q < σ p then (1 : ℤ) else 0
  We claim that ∀ p q : Fin m, pairDisorder σ p q = I p q + I q p
    Let p, q ∈ Fin m
    We have σ p = σ q ↔ p = q
      := ‹IsPermutation σ›.1.eq_iff
    Then pairDisorder σ p q = I p q + I q p
      := by simp only [pairDisorder, I, Fin.lt_def, Fin.ext_iff] at *; omega
  We claim that ∀ p : Fin m, (∑ q, pairDisorder σ p q) = (∑ q, I p q) + ∑ q, I q p
    Let p ∈ Fin m
    Then (∑ q, pairDisorder σ p q) = (∑ q, I p q) + ∑ q, I q p using sum_equal and sum_add_distrib
      := by rw [sum_equal (S := Finset.univ) (fun q _ ↦ ‹∀ p q : Fin m, pairDisorder σ p q = I p q + I q p› p q)]
            exact sum_add_distrib _ _ _
  We have (∑ p, ∑ q, pairDisorder σ p q) = (∑ p, ∑ q, I p q) + ∑ p, ∑ q, I q p
      using sum_equal and sum_add_distrib
    := by rw [sum_equal (S := Finset.univ) (fun p _ ↦ this p)]; exact sum_add_distrib _ _ _
  We have (∑ p, ∑ q, I q p) = ∑ q, ∑ p, I q p using sum_interchange
    := sum_interchange _ _ _
  We have (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card =
      ∑ p, ∑ q, I p q using count_pairs_as_sum
    := count_pairs_as_sum (p := inverted)
  Then (∑ p, ∑ q, pairDisorder σ p q) =
      2 ⋅ (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card
    := by omega

Theorem 9.34 permutationSign_swap (swapping two entries in a permutation)
  Let m ∈ ℕ and σ : Fin m → Fin m.
  Suppose 0 < m.
  Suppose σ is a permutation.
  Let j, k ∈ Fin m.
  Suppose j ≠ k.
  Then permutationSign (Function.update (Function.update σ j (σ k)) k (σ j)) = -permutationSign σ.
Proof
  Define τ = Function.update (Function.update σ j (σ k)) k (σ j)
  Define δ = fun p q : Fin m ↦ pairDisorder τ p q - pairDisorder σ p q
  Define R = (Finset.univ.erase j).erase k
  We have τ = Function.update (Function.update σ j (σ k)) k (σ j), and call this swappedValues
    := rfl
  We have ∀ p q : Fin m, δ p q = pairDisorder τ p q - pairDisorder σ p q, and call this changes
    := fun _ _ ↦ rfl
  We have τ j = σ k, and call this atFirst using swappedValues, update_value and update_other
    := by rw [swappedValues, update_other _ _ ‹j ≠ k›, update_value]
  We have τ k = σ j, and call this atSecond using update_value
    := update_value _ _ _
  We claim that ∀ p : Fin m, p ≠ j → p ≠ k → τ p = σ p, and call this unchanged
    Let p ∈ Fin m
    Suppose p ≠ j
    Suppose p ≠ k
    By swappedValues, τ p = σ p using update_other
      := by rw [swappedValues, update_other (j := p) _ _ ‹p ≠ k›, update_other (j := p) (k := j) _ _ ‹p ≠ j›]
  We have (fun i ↦ σ (Equiv.swap j k i)) = τ using Arta.Almanac.FiniteSets.compose_swap
    := Arta.Almanac.FiniteSets.compose_swap σ ‹j ≠ k›
  We have (fun i ↦ Equiv.swap j k i) is a bijection using Arta.Almanac.FiniteSets.permutation_bijective
    := Arta.Almanac.FiniteSets.permutation_bijective (Equiv.swap j k)
  We have τ is a permutation using bijective_compose
    := by rw [← ‹(fun i ↦ σ (Equiv.swap j k i)) = τ›]; exact bijective_compose this ‹IsPermutation σ›
  We have σ j ≠ σ k
    := ‹IsPermutation σ›.1.ne ‹j ≠ k›
  By changes, atFirst and atSecond, δ j k = 1 ∨ δ j k = -1, and call this swappedPair
    := by simp only [changes, pairDisorder, atFirst, atSecond, Fin.lt_def, Fin.ext_iff] at *; omega
  We claim that ∀ p q : Fin m, δ p q = δ q p, and call this symmetric
    Let p, q ∈ Fin m
    By pairDisorder_symmetric, pairDisorder τ p q = pairDisorder τ q p
      := pairDisorder_symmetric ‹IsPermutation τ› p q
    By pairDisorder_symmetric, pairDisorder σ p q = pairDisorder σ q p
      := pairDisorder_symmetric ‹IsPermutation σ› p q
    By changes, δ p q = δ q p
      := by rw [changes, changes, this, ‹pairDisorder τ p q = pairDisorder τ q p›]
  We claim that ∀ p : Fin m, δ p p = 0, and call this diagonal
    Let p ∈ Fin m
    By changes, δ p p = 0
      := by simp only [changes, pairDisorder]; omega
  We claim that ∀ p ∈ R, ∀ q ∈ R, δ p q = 0, and call this otherPairs
    Let p ∈ R
    Let q ∈ R
    We have p ≠ j ∧ p ≠ k using removed_two_member
      := (removed_two_member j k p).mp ‹p ∈ R›
    We have q ≠ j ∧ q ≠ k using removed_two_member
      := (removed_two_member j k q).mp ‹q ∈ R›
    By unchanged, τ p = σ p
      := unchanged p ‹p ≠ j ∧ p ≠ k›.1 ‹p ≠ j ∧ p ≠ k›.2
    By unchanged, τ q = σ q
      := unchanged q ‹q ≠ j ∧ q ≠ k›.1 ‹q ≠ j ∧ q ≠ k›.2
    By changes, δ p q = 0
      := by simp only [changes, pairDisorder, this, ‹τ p = σ p›]; ring
  We claim that ∀ p ∈ R, δ j p + δ k p = 2 ∨ δ j p + δ k p = -2 ∨ δ j p + δ k p = 0, and call this pairedChanges
    Let p ∈ R
    We have p ≠ j ∧ p ≠ k using removed_two_member
      := (removed_two_member j k p).mp ‹p ∈ R›
    By unchanged, τ p = σ p
      := unchanged p ‹p ≠ j ∧ p ≠ k›.1 ‹p ≠ j ∧ p ≠ k›.2
    By changes, atFirst and atSecond, δ j p + δ k p = 2 ∨ δ j p + δ k p = -2 ∨ δ j p + δ k p = 0
      := by simp only [changes, pairDisorder, atFirst, atSecond, this, Fin.lt_def, Fin.ext_iff] at *; omega
  We claim that ∀ p ∈ R, ∃ a : ℤ, δ j p + δ k p = 2 ⋅ a
    Let p ∈ R
    We consider the cases δ j p + δ k p = 2 and δ j p + δ k p = -2 and δ j p + δ k p = 0 using pairedChanges
      := pairedChanges p ‹p ∈ R›
    Case δ j p + δ k p = 2
      Take 1
      Then δ j p + δ k p = 2 ⋅ 1, as desired
        := by omega
    Case δ j p + δ k p = -2
      Take -1
      Then δ j p + δ k p = 2 ⋅ (-1), as desired
        := by omega
    Case δ j p + δ k p = 0
      Take 0
      Then δ j p + δ k p = 2 ⋅ 0, as desired
        := by omega
  Choose a ∈ ℤ such that (∑ p ∈ R, (δ j p + δ k p)) = 2 ⋅ a using sum_even_integers
    := sum_even_integers this
  We claim that ∀ p ∈ R, (∑ q, δ p q) = δ p j + δ p k
    Let p ∈ R
    By otherPairs, (∑ q ∈ R, δ p q) = ∑ q ∈ R, 0 using sum_equal
      := sum_equal (fun q hq ↦ otherPairs p ‹p ∈ R› q hq)
    We have (∑ q ∈ R, δ p q) = 0 using sum_zero
      := by rw [this]; exact sum_zero R
    By sum_remove_two, (∑ q, δ p q) = δ p j + δ p k + ∑ q ∈ R, δ p q
      := sum_remove_two (δ p) ‹j ≠ k›
    Then (∑ q, δ p q) = δ p j + δ p k
      := by omega
  We have (∑ p ∈ R, ∑ q, δ p q) = ∑ p ∈ R, (δ p j + δ p k) using sum_equal
    := sum_equal this
  We claim that ∀ p ∈ R, δ p j + δ p k = δ j p + δ k p
    Let p ∈ R
    By symmetric, δ p j + δ p k = δ j p + δ k p
      := by rw [symmetric p j, symmetric p k]
  We have (∑ p ∈ R, ∑ q, δ p q) = ∑ p ∈ R, (δ j p + δ k p) using sum_equal
    := by rw [‹(∑ p ∈ R, ∑ q, δ p q) = ∑ p ∈ R, (δ p j + δ p k)›]; exact sum_equal this
  We have (∑ p ∈ R, (δ j p + δ k p)) = (∑ p ∈ R, δ j p) + ∑ p ∈ R, δ k p using sum_add_distrib
    := sum_add_distrib _ _ _
  We have (∑ q, δ j q) = δ j j + δ j k + ∑ q ∈ R, δ j q, and call this firstRow using sum_remove_two
    := sum_remove_two (δ j) ‹j ≠ k›
  We have (∑ q, δ k q) = δ k j + δ k k + ∑ q ∈ R, δ k q, and call this secondRow using sum_remove_two
    := sum_remove_two (δ k) ‹j ≠ k›
  Define rows = fun p : Fin m ↦ ∑ q, δ p q
  We have (∑ p, ∑ q, δ p q) = (∑ q, δ j q) + (∑ q, δ k q) + ∑ p ∈ R, ∑ q, δ p q using sum_remove_two
    := sum_remove_two rows ‹j ≠ k›
  By symmetric, diagonal, firstRow and secondRow, (∑ p, ∑ q, δ p q) = 2 ⋅ δ j k + 4 ⋅ a, and call this totalChange
    := by rw [diagonal j] at firstRow
          rw [diagonal k, symmetric k j] at secondRow
          omega
  Define N = (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card
  Define M = (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ τ p.2 < τ p.1)).card
  By pairDisorder_count, (∑ p, ∑ q, pairDisorder σ p q) = 2 ⋅ N
    := pairDisorder_count ‹IsPermutation σ›
  By pairDisorder_count, (∑ p, ∑ q, pairDisorder τ p q) = 2 ⋅ M
    := pairDisorder_count ‹IsPermutation τ›
  We claim that ∀ p : Fin m, (∑ q, δ p q) = (∑ q, pairDisorder τ p q) - ∑ q, pairDisorder σ p q
    Let p ∈ Fin m
    Then (∑ q, δ p q) = (∑ q, pairDisorder τ p q) - ∑ q, pairDisorder σ p q using sum_subtract
      := sum_subtract _ _ _
  We have (∑ p, ∑ q, δ p q) = (∑ p, ∑ q, pairDisorder τ p q) - ∑ p, ∑ q, pairDisorder σ p q
      using sum_equal and sum_subtract
    := by rw [sum_equal (S := Finset.univ) (fun p _ ↦ this p)]; exact sum_subtract _ _ _
  By totalChange and swappedPair, M + N = 2 ⋅ ((M + N) / 2) + 1
    := by omega
  We have ∃ r : ℕ, M + N = 2 ⋅ r + 1
    := ⟨(M + N) / 2, this⟩
  Choose r ∈ ℕ such that M + N = 2 ⋅ r + 1
    := this
  We claim that ∀ t : ℕ, (-1) ^ (2 ⋅ t) = 1
    Let t ∈ ℕ
    We use induction on t
    Case 0
      Then (-1) ^ (2 ⋅ 0) = 1, as desired
        := by norm_num
    Case t + 1
      Then (-1) ^ (2 ⋅ (t + 1)) = 1, as desired using Arta.Almanac.FiniteSums.integer_power_add
        := by rw [Nat.mul_add, Arta.Almanac.FiniteSums.integer_power_add, ih]; norm_num
  We have ((-1) ^ M) ⋅ ((-1) ^ N) = -1, and call this oddProduct using Arta.Almanac.FiniteSums.integer_power_add and Arta.Almanac.FiniteSums.integer_power_succ
    := by rw [← Arta.Almanac.FiniteSums.integer_power_add, ‹M + N = 2 ⋅ r + 1›, Arta.Almanac.FiniteSums.integer_power_succ, this r]; norm_num
  We have ((-1) ^ N) ⋅ ((-1) ^ N) = 1, and call this square using Arta.Almanac.FiniteSums.integer_power_add
    := by rw [← Arta.Almanac.FiniteSums.integer_power_add, ← Nat.two_mul, ‹∀ t : ℕ, (-1) ^ (2 ⋅ t) = 1›]
  By oddProduct, (((-1) ^ M) ⋅ ((-1) ^ N)) ⋅ ((-1) ^ N) = (-1) ⋅ ((-1) ^ N), and call this multiplied
    := congrArg (fun x : ℤ ↦ x ⋅ ((-1) ^ N)) oddProduct
  We have (((-1) ^ M) ⋅ ((-1) ^ N)) ⋅ ((-1) ^ N) =
      ((-1) ^ M) ⋅ (((-1) ^ N) ⋅ ((-1) ^ N)), and call this regroup
    := by ring
  By multiplied, regroup and square, (-1) ^ M = -((-1) ^ N)
    := by rw [regroup, square] at multiplied; omega
  Then permutationSign (Function.update (Function.update σ j (σ k)) k (σ j)) = -permutationSign σ, as desired
    := this

section FormPermutations

Throughout, let F be ℝ or ℂ.
Throughout, let V be a vector space over F.

Theorem 9.35 alternating_permute (permutations and alternating multilinear forms)
  Let m ∈ ℕ and α ∈ MultilinearForm (V := V) m and v : Fin m → V.
  Suppose 0 < m.
  Suppose α is an alternating multilinear form.
  Let σ : Fin m → Fin m.
  Suppose σ is a permutation.
  Then α (fun k ↦ v (σ k)) = permutationSign σ ⋅ α v.
Proof
  Define P = fun τ : Equiv.Perm (Fin m) ↦
    α (fun k ↦ v (τ k)) = permutationSign (fun k ↦ τ k) ⋅ α v
  We have α v = permutationSign (fun k : Fin m ↦ k) ⋅ α v using permutationSign_identity
    := by rw [permutationSign_identity]; ring
  We have P 1
    := this
  We claim that ∀ τ : Equiv.Perm (Fin m), ∀ j k : Fin m, j ≠ k → P τ → P (τ ⋅ Equiv.swap j k), and call this swapStep
    Let τ ∈ Equiv.Perm (Fin m)
    Let j, k ∈ Fin m
    Suppose j ≠ k
    Suppose P τ
    Define w = fun i : Fin m ↦ v (τ i)
    By Arta.Almanac.FiniteSets.compose_swap, (fun i ↦ w (Equiv.swap j k i)) =
        Function.update (Function.update w j (w k)) k (w j)
      := Arta.Almanac.FiniteSets.compose_swap w ‹j ≠ k›
    By 9.30, α (fun i ↦ w (Equiv.swap j k i)) = -α w, and call this valueSwaps
      := by rw [this]; exact alternating_swap w ‹0 < m› ‹IsAlternatingMultilinear α› ‹j ≠ k›
    We have (fun i ↦ τ (Equiv.swap j k i)) =
        Function.update (Function.update (fun i ↦ τ i) j (τ k)) k (τ j), and call this swapEntries
        using Arta.Almanac.FiniteSets.compose_swap
      := Arta.Almanac.FiniteSets.compose_swap (fun i ↦ τ i) ‹j ≠ k›
    We have (fun i ↦ τ i) is a permutation using Arta.Almanac.FiniteSets.permutation_bijective
      := Arta.Almanac.FiniteSets.permutation_bijective τ
    By 9.34, permutationSign (Function.update (Function.update (fun i ↦ τ i) j (τ k)) k (τ j)) =
        -permutationSign (fun i ↦ τ i)
      := permutationSign_swap ‹0 < m› this ‹j ≠ k›
    By swapEntries, permutationSign (fun i ↦ τ (Equiv.swap j k i)) = -permutationSign (fun i ↦ τ i), and call this signUpdate
      := by rw [swapEntries]; exact this
    By valueSwaps, α (fun i ↦ v ((τ ⋅ Equiv.swap j k) i)) = -α (fun i ↦ v (τ i)), and call this swapped
      := valueSwaps
    We have α (fun i ↦ v (τ i)) = permutationSign (fun i ↦ τ i) ⋅ α v, and call this previous
      := ‹P τ›
    By signUpdate, permutationSign (fun i ↦ (τ ⋅ Equiv.swap j k) i) = -permutationSign (fun i ↦ τ i), and call this signSwaps
      := signUpdate
    By swapped, previous and signSwaps, α (fun i ↦ v ((τ ⋅ Equiv.swap j k) i)) =
        permutationSign (fun i ↦ (τ ⋅ Equiv.swap j k) i) ⋅ α v
        using Arta.Almanac.FiniteSums.integer_cast_negative
      := by rw [swapped, previous, signSwaps, Arta.Almanac.FiniteSums.integer_cast_negative]; ring
  Choose τ ∈ Equiv.Perm (Fin m) such that ∀ i, τ i = σ i using Arta.Almanac.FiniteSets.permutation_of_bijective
    := Arta.Almanac.FiniteSets.permutation_of_bijective ‹IsPermutation σ›
  By swapStep and Arta.Almanac.FiniteSets.permutation_induction, P τ
    := Arta.Almanac.FiniteSets.permutation_induction τ ‹P 1› swapStep
  We have α (fun k ↦ v (τ k)) = permutationSign (fun k ↦ τ k) ⋅ α v
    := ‹P τ›
  Then α (fun k ↦ v (σ k)) = permutationSign σ ⋅ α v, as desired
    := by simp only [‹∀ i, τ i = σ i›] at this; exact this


Theorem 9.36 alternating_coordinate_formula (formula for dimension-degree alternating forms)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let n ∈ ℕ and e, v : Fin n → V and b : Fin n → Fin n → F.
  Suppose n = dim V.
  Suppose e is a basis of V.
  Suppose ∀ k, v k = ∑ j, b j k • e j.
  Let α ∈ MultilinearForm (V := V) n.
  Suppose α is an alternating multilinear form.
  Then α v = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k.
Proof
  By bilinear_basis_positive, 0 < n
    := bilinear_basis_positive ‹IsBasis e Set.univ› ‹V ≠ {0}›
  Define terms = fun r : Fin n → Fin n ↦ (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k))
  We have ∀ r : Fin n → Fin n, terms r = (∏ k, b (r k) k) ⋅ α (fun k ↦ e (r k)), and call this termValues
    := fun _ ↦ rfl
  We have v = fun k ↦ ∑ j, b j k • e j
    := funext ‹∀ k, v k = ∑ j, b j k • e j›
  By multilinear_expansion, α v = ∑ r : Fin n → Fin n, terms r
    := by rw [this]; exact multilinear_expansion e n α b
  We claim that ∀ r : Fin n → Fin n, ¬ (r is a permutation) → terms r = 0
    Let r ∈ Fin n → Fin n
    Suppose ¬ (r is a permutation)
    Choose j ∈ Fin n such that ∃ k, r j = r k ∧ j ≠ k using Arta.Almanac.FiniteSets.nonbijective_collision
      := Arta.Almanac.FiniteSets.nonbijective_collision ‹¬ IsPermutation r›
    Choose k ∈ Fin n such that r j = r k ∧ j ≠ k
      := ‹∃ k, r j = r k ∧ j ≠ k›
    We have e (r j) = e (r k)
      := congrArg e ‹r j = r k ∧ j ≠ k›.1
    We have α (fun k ↦ e (r k)) = 0
      := ‹IsAlternatingMultilinear α› _ ⟨j, k, ‹r j = r k ∧ j ≠ k›.2, this⟩
    By termValues, terms r = 0
      := by rw [termValues, this]; ring
  We have α v = ∑ σ : Permutation n, terms σ.val using sum_supported_on
    := by rw [‹α v = ∑ r : Fin n → Fin n, terms r›]; exact sum_supported_on (f := terms) this
  We claim that ∀ σ : Permutation n, terms σ.val =
      α e ⋅ (permutationSign σ.val ⋅ ∏ k, b (σ.val k) k)
    Let σ ∈ Permutation n
    By 9.35, α (fun k ↦ e (σ.val k)) = permutationSign σ.val ⋅ α e
      := alternating_permute e ‹0 < n› ‹IsAlternatingMultilinear α› σ.property
    By termValues, terms σ.val = α e ⋅ (permutationSign σ.val ⋅ ∏ k, b (σ.val k) k)
      := by rw [termValues, this]; ring
  Then α v = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k, as desired
      using sum_equal and mul_sum
    := by rw [‹α v = ∑ σ : Permutation n, terms σ.val›, sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)]
          exact (mul_sum _ _ _).symm


Theorem alternating_proportional
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let n ∈ ℕ and e : Fin n → V and α, β ∈ MultilinearForm (V := V) n and c ∈ F.
  Suppose n = dim V.
  Suppose e is a basis of V.
  Suppose α is an alternating multilinear form.
  Suppose β is an alternating multilinear form.
  Suppose β e = c ⋅ α e.
  Then β = c • α.
Proof
  We claim that ∀ v : Fin n → V, β v = (c • α) v
    Let v ∈ Fin n → V
    We claim that ∀ k : Fin n, ∃ a : Fin n → F, v k = ∑ j, a j • e j
      Let k ∈ Fin n
      By 2.28, ∃! a : Fin n → F, v k = ∑ j, a j • e j
        := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› (v k)
      Hence ∃ a : Fin n → F, v k = ∑ j, a j • e j
        := Arta.Almanac.Logic.unique_exists this
    Choose d ∈ Fin n → Fin n → F such that ∀ k, v k = ∑ j, d k j • e j
      := Classical.axiomOfChoice this
    Define b = fun (j : Fin n) (k : Fin n) ↦ d k j
    By 9.36, α v = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k
      := alternating_coordinate_formula ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹n = dim V› ‹IsBasis e Set.univ›
        ‹∀ k, v k = ∑ j, d k j • e j› ‹IsAlternatingMultilinear α›
    By 9.36, β v = β e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k
      := alternating_coordinate_formula ‹IsFiniteDimensional V› ‹V ≠ {0}›
        ‹n = dim V› ‹IsBasis e Set.univ›
        ‹∀ k, v k = ∑ j, d k j • e j› ‹IsAlternatingMultilinear β›
    Then β v = (c • α) v using multilinear_smul_apply
      := by rw [multilinear_smul_apply, this, ‹β e = c ⋅ α e›,
        ‹α v = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k›]; ring
  By multilinear_ext, β = c • α, as desired
    := multilinear_ext this

Theorem alternating_nonzero_generates
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let n ∈ ℕ and α, β ∈ MultilinearForm (V := V) n.
  Suppose n = dim V.
  Suppose α is an alternating multilinear form.
  Suppose β is an alternating multilinear form.
  Suppose α ≠ 0.
  Then ∃ c : F, β = c • α.
Proof
  Choose f ∈ Fin (dim V) → V such that f is a basis of V
      using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional V›
  By bilinear_basis_positive, 0 < dim V
    := bilinear_basis_positive ‹IsBasis f Set.univ› ‹V ≠ {0}›
  We have 0 < n
    := by omega
  We claim that ¬ (∀ e : Fin n → V, α e = 0)
    Suppose ∀ e : Fin n → V, α e = 0
    We claim that ∀ e : Fin n → V, α e = (0 : MultilinearForm n) e
      Let e ∈ Fin n → V
      Then α e = (0 : MultilinearForm n) e using multilinear_zero_apply
        := by rw [multilinear_zero_apply e]; exact ‹∀ e : Fin n → V, α e = 0› e
    By multilinear_ext, α = 0
      := multilinear_ext this
    This is a contradiction
  Choose e ∈ Fin n → V such that α e ≠ 0
    := Classical.not_forall.mp this
  We claim that e is linearly independent
    Suppose for a contradiction that ¬ (e is linearly independent)
    By 9.28, α e = 0
      := alternating_apply_dependent ‹0 < n› ‹IsAlternatingMultilinear α› ‹¬ LinIndep e›
    This is a contradiction
  By 2.38, e is a basis of V
    := isBasis_of_linIndep ‹IsFiniteDimensional V› ‹n = dim V› this
  Define c = β e ⋅ (α e)⁻¹
  We have c = β e ⋅ (α e)⁻¹, and call this coefficient
    := rfl
  We have α e ⋅ (α e)⁻¹ = 1
    := ScalarField.multiplicative_inverse _ ‹α e ≠ 0›
  By coefficient, c ⋅ α e = (α e ⋅ (α e)⁻¹) ⋅ β e
    := by rw [coefficient]; ring
  We have β e = c ⋅ α e
    := by rw [this, ‹α e ⋅ (α e)⁻¹ = 1›, ScalarField.multiplicative_identity]
  Take c
  By alternating_proportional, β = c • α, as desired
    := alternating_proportional ‹IsFiniteDimensional V› ‹V ≠ {0}›
      ‹n = dim V› ‹IsBasis e Set.univ› ‹IsAlternatingMultilinear α› ‹IsAlternatingMultilinear β› this

Theorem signed_multilinear_form
  Let n ∈ ℕ and φ : Fin n → Dual.
  Then ∃ α : MultilinearForm n, ∀ v : Fin n → V,
    α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k).
Proof
  Define form = fun v : Fin n → V ↦ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k)
  We have ∀ v : Fin n → V, form v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k), and call this formula
    := fun _ ↦ rfl
  We claim that ∀ u : Fin n → V, ∀ k : Fin n, ∀ x : V, ∀ σ : Permutation n,
      (∏ i, φ (σ.val i) (Function.update u k x i)) = φ (σ.val k) x ⋅ ∏ i ∈ Finset.univ.erase k, φ (σ.val i) (u i), and call this slotProduct
    Let u ∈ Fin n → V
    Let k ∈ Fin n
    Let x ∈ V
    Let σ ∈ Permutation n
    Define evaluate = fun (i : Fin n) (v : V) ↦ φ (σ.val i) v
    We have (fun i ↦ φ (σ.val i) (Function.update u k x i)) =
        Function.update (fun i ↦ φ (σ.val i) (u i)) k (φ (σ.val k) x)
        using Arta.Almanac.FiniteSets.tuple_map_update
      := Arta.Almanac.FiniteSets.tuple_map_update evaluate u k x
    Then (∏ i, φ (σ.val i) (Function.update u k x i)) = φ (σ.val k) x ⋅ ∏ i ∈ Finset.univ.erase k, φ (σ.val i) (u i)
        using product_update
      := by rw [this, product_update]
  We claim that ∀ u : Fin n → V, ∀ k : Fin n, ∀ x y : V,
      form (Function.update u k (x + y)) = form (Function.update u k x) + form (Function.update u k y), and call this additive
    Let u ∈ Fin n → V
    Let k ∈ Fin n
    Let x, y ∈ V
    We claim that ∀ σ : Permutation n,
        permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k (x + y) i)) =
        permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k x i)) +
        permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k y i))
      Let σ ∈ Permutation n
      By slotProduct, permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k (x + y) i)) =
          permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k x i)) +
          permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k y i))
        := by rw [slotProduct, slotProduct, slotProduct, LinearMap.additivity]; ring
    By formula, form (Function.update u k (x + y)) = form (Function.update u k x) + form (Function.update u k y)
        using sum_equal and sum_add_distrib
      := by rw [formula, formula, formula, ← sum_add_distrib]; exact sum_equal (fun σ _ ↦ this σ)
  We claim that ∀ u : Fin n → V, ∀ k : Fin n, ∀ a : F, ∀ x : V,
      form (Function.update u k (a • x)) = a ⋅ form (Function.update u k x), and call this homogeneous
    Let u ∈ Fin n → V
    Let k ∈ Fin n
    Let a ∈ F
    Let x ∈ V
    We claim that ∀ σ : Permutation n,
        permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k (a • x) i)) =
        a ⋅ (permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k x i)))
      Let σ ∈ Permutation n
      By slotProduct, permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k (a • x) i)) =
          a ⋅ (permutationSign σ.val ⋅ (∏ i, φ (σ.val i) (Function.update u k x i)))
        := by rw [slotProduct, slotProduct, LinearMap.homogeneity]; ring
    By formula, form (Function.update u k (a • x)) = a ⋅ form (Function.update u k x) using sum_equal and mul_sum
      := by rw [formula, formula, mul_sum]; exact sum_equal (fun σ _ ↦ this σ)
  Choose α ∈ MultilinearForm (V := V) n such that ∀ v : Fin n → V, α v = form v using additive and homogeneous
    := ⟨⟨form, additive, homogeneous⟩, fun _ ↦ rfl⟩
  Take α
  Let v ∈ Fin n → V
  By formula, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k), as desired
    := by rw [‹∀ v : Fin n → V, α v = form v› v, formula v]

Theorem signed_form_alternating
  Let n ∈ ℕ and φ : Fin n → Dual (V := V) and α ∈ MultilinearForm (V := V) n.
  Suppose 0 < n.
  Suppose ∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k).
  Then α is an alternating multilinear form.
Proof
  Let v ∈ Fin n → V
  Suppose ∃ j k : Fin n, j ≠ k ∧ v j = v k
  Choose j ∈ Fin n such that ∃ k : Fin n, j ≠ k ∧ v j = v k
    := this
  Choose k ∈ Fin n such that j ≠ k ∧ v j = v k
    := this
  Choose E ∈ Equiv.Perm (Permutation n) such that ∀ σ i, (E σ).val i = σ.val (Equiv.swap j k i)
      using Arta.Almanac.FiniteSets.permutation_swap_equiv
    := Arta.Almanac.FiniteSets.permutation_swap_equiv j k
  We have ∀ σ i, (E σ).val i = σ.val (Equiv.swap j k i), and call this swapped
    := ‹∀ σ i, (E σ).val i = σ.val (Equiv.swap j k i)›
  We have (fun i ↦ v (Equiv.swap j k i)) = v, and call this repeated
      using Arta.Almanac.FiniteSets.swap_keeps_equal
    := Arta.Almanac.FiniteSets.swap_keeps_equal ‹j ≠ k ∧ v j = v k›.2
  Define term = fun σ : Permutation n ↦ permutationSign σ.val ⋅ ∏ i, φ (σ.val i) (v i)
  We have ∀ σ : Permutation n, term σ = permutationSign σ.val ⋅ ∏ i, φ (σ.val i) (v i), and call this termValue
    := fun _ ↦ rfl
  We claim that ∀ σ : Permutation n, term (E σ) = -term σ
    Let σ ∈ Permutation n
    We have (E σ).val = fun i ↦ σ.val (Equiv.swap j k i), and call this entries
      := funext (fun i ↦ swapped σ i)
    We have (E σ).val = Function.update (Function.update σ.val j (σ.val k)) k (σ.val j)
        using entries and Arta.Almanac.FiniteSets.compose_swap
      := by rw [entries]; exact Arta.Almanac.FiniteSets.compose_swap σ.val ‹j ≠ k ∧ v j = v k›.1
    By 9.34, permutationSign (E σ).val = -permutationSign σ.val, and call this oppositeSign
      := by rw [this]; exact permutationSign_swap ‹0 < n› σ.property ‹j ≠ k ∧ v j = v k›.1
    We claim that ∀ i : Fin n, φ ((E σ).val i) (v i) = φ (σ.val (Equiv.swap j k i)) (v (Equiv.swap j k i))
      Let i ∈ Fin n
      By repeated, v (Equiv.swap j k i) = v i
        := congrFun repeated i
      By swapped, φ ((E σ).val i) (v i) = φ (σ.val (Equiv.swap j k i)) (v (Equiv.swap j k i))
        := by rw [swapped, this]
    We have (∏ i, φ ((E σ).val i) (v i)) = ∏ i, φ (σ.val (Equiv.swap j k i)) (v (Equiv.swap j k i))
        using product_equal
      := product_equal (fun i _ ↦ this i)
    Define values = fun i : Fin n ↦ φ (σ.val i) (v i)
    We have (∏ i, φ ((E σ).val i) (v i)) = ∏ i, φ (σ.val i) (v i), and call this sameProduct using product_reindex
      := by rw [this]; exact product_reindex (Equiv.swap j k) values
    By termValue, oppositeSign and sameProduct, term (E σ) = -term σ using Arta.Almanac.FiniteSums.integer_cast_negative
      := by rw [termValue, termValue, oppositeSign, sameProduct, Arta.Almanac.FiniteSums.integer_cast_negative]; ring
  We have (∑ σ, term (E σ)) = ∑ σ, -term σ, and call this pairedSum using sum_equal
    := sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)
  We have (∑ σ, term (E σ)) = ∑ σ, term σ, and call this reindexedSum using sum_reindex
    := sum_reindex E term
  We have (∑ σ, -term σ) = -(∑ σ, term σ)
      using finset_sum_negate
    := finset_sum_negate _ _
  We have α v = ∑ σ, term σ
    := ‹∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k)› v
  By pairedSum and reindexedSum, α v = ∑ σ, term σ
                                       := this
                                     = ∑ σ, term (E σ)
                                       := reindexedSum.symm
                                     = ∑ σ, -term σ
                                       := pairedSum
                                     = -(∑ σ, term σ)
                                       := ‹(∑ σ, -term σ) = -(∑ σ, term σ)›
                                     = -α v
                                       := by rw [‹α v = ∑ σ, term σ›]
  Then α v = 0, as desired using equal_negative_iff_zero
    := (equal_negative_iff_zero _).mp this

Theorem signed_form_basis_value
  Let n ∈ ℕ and e : Fin n → V and φ : Fin n → Dual (V := V) and α ∈ MultilinearForm (V := V) n.
  Suppose ∀ j k, φ j (e k) = if k = j then 1 else 0.
  Suppose ∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k).
  Then α e = 1.
Proof
  We have (fun i : Fin n ↦ i) is a bijection, and call this identityBijective using bijective_identity
    := bijective_identity (Fin n)
  Choose identity ∈ Permutation n such that identity.val = fun i ↦ i using identityBijective
    := ⟨⟨fun i ↦ i, identityBijective⟩, rfl⟩
  We claim that ∀ σ : Permutation n,
      permutationSign σ.val ⋅ (∏ k, φ (σ.val k) (e k)) = if σ = identity then 1 else 0
    Let σ ∈ Permutation n
    We consider the cases σ = identity and σ ≠ identity
      := Classical.em (σ = identity)
    Case σ = identity
      We have σ.val = fun i ↦ i, and call this identityEntries
        := by rw [‹σ = identity›, ‹identity.val = fun i ↦ i›]
      We claim that ∀ k : Fin n, φ (σ.val k) (e k) = 1
        Let k ∈ Fin n
        By identityEntries, φ (σ.val k) (e k) = 1
          := by rw [identityEntries, ‹∀ j k, φ j (e k) = if k = j then 1 else 0›, ite_eq_left rfl]
      We have (∏ k, φ (σ.val k) (e k)) = 1 using product_is_one
        := product_is_one this
      By identityEntries, permutationSign σ.val ⋅ (∏ k, φ (σ.val k) (e k)) = if σ = identity then 1 else 0
          using permutationSign_identity
        := by rw [this, identityEntries, permutationSign_identity, ite_eq_left ‹σ = identity›]; norm_num
    Case σ ≠ identity
      We claim that ¬ (∀ k : Fin n, σ.val k = k)
        Suppose ∀ k : Fin n, σ.val k = k
        We have σ.val = identity.val
          := by rw [‹identity.val = fun i ↦ i›]; exact funext this
        We have σ = identity
          := Subtype.ext this
        This is a contradiction
      Choose k ∈ Fin n such that σ.val k ≠ k
        := Classical.not_forall.mp this
      Because ∀ a b, φ a (e b) = if b = a then 1 else 0, φ (σ.val k) (e k) = 0
        := by rw [‹∀ j k, φ j (e k) = if k = j then 1 else 0›, ite_eq_right ‹σ.val k ≠ k›.symm]
      We have (∏ i, φ (σ.val i) (e i)) = 0 using product_is_zero
        := product_is_zero this
      Then permutationSign σ.val ⋅ (∏ k, φ (σ.val k) (e k)) = if σ = identity then 1 else 0
        := by rw [this, ite_eq_right ‹σ ≠ identity›]; ring
  By sum_equal, α e = ∑ σ : Permutation n, if σ = identity then 1 else 0
    := by rw [‹∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k)› e]; exact sum_equal (S := Finset.univ) (fun σ _ ↦ this σ)
  Then α e = 1, as desired using sum_single_value
    := by rw [this]; exact sum_single_value identity 1

Theorem 9.37 dim_alternating_top_forms (top-degree alternating forms have dimension one)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Then dim (alternating_multilinear_forms (V := V) (dim V)) = 1.
Proof
  Define n = dim V
  Choose e ∈ Fin n → V such that e is a basis of V using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional V›
  By bilinear_basis_positive, 0 < n
    := bilinear_basis_positive ‹IsBasis e Set.univ› ‹V ≠ {0}›
  Define φ = dualBasis e
  We have ∀ j k, φ j (e k) = if k = j then 1 else 0, and call this coordinates using 3.112
    := (dualBasis_spec e).1 ‹IsBasis e Set.univ›
  Choose α ∈ MultilinearForm (V := V) n such that ∀ v : Fin n → V,
      α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k)
      using signed_multilinear_form
    := signed_multilinear_form φ
  We have ∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k), and call this formula
    := ‹∀ v : Fin n → V, α v = ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, φ (σ.val k) (v k)›
  By formula and signed_form_alternating, α is an alternating multilinear form
    := signed_form_alternating ‹0 < n› formula
  By formula, coordinates and signed_form_basis_value, α e = 1
    := signed_form_basis_value coordinates formula
  We claim that α ≠ 0
    Suppose α = 0
    We have α e = 0 using multilinear_zero_apply
      := by rw [‹α = 0›, multilinear_zero_apply]
    We have (1 : F) = 0
      := ‹α e = 1›.symm.trans this
    But (1 : F) ≠ 0, a contradiction
      := by norm_num
  Define singleton = fun _ : Fin 1 ↦ α
  We claim that singleton is linearly independent
    Let a ∈ Fin 1 → F
    Suppose (∑ k, a k • singleton k) = 0
    Define summands = fun k ↦ a k • singleton k
    We have (∑ k, summands k) = summands 0 using sum_one
      := sum_one summands
    Then a 0 • α = 0
      := this.symm.trans ‹(∑ k, a k • singleton k) = 0›
    We have (a 0 • α) e = (0 : MultilinearForm n) e
      := congrArg (fun β : MultilinearForm n ↦ β e) this
    We have a 0 = 0 using multilinear_smul_apply and multilinear_zero_apply
      := by rw [multilinear_smul_apply, multilinear_zero_apply, ‹α e = 1›, ScalarField.multiplicative_commutativity (a 0) 1, ScalarField.multiplicative_identity] at this; exact this
    Let k ∈ Fin 1
    We have k = 0
      := Subsingleton.elim _ _
    Then a k = 0, as desired
      := by rw [this]; exact ‹a 0 = 0›
  We have (alternating_multilinear_forms (V := V) n) is a subspace of (MultilinearForm (V := V) n) using alternating_multilinear_subspace
    := alternating_multilinear_subspace n
  We have ∀ k : Fin 1, singleton k ∈ alternating_multilinear_forms n
    := fun _ ↦ ‹IsAlternatingMultilinear α›
  By 2.6, span singleton ⊆ alternating_multilinear_forms n
    := (span_smallest singleton).2.2 _ ‹Subspace (alternating_multilinear_forms n)› this
  We claim that alternating_multilinear_forms n ⊆ span singleton
    Let β ∈ alternating_multilinear_forms (V := V) n
    Choose c ∈ F such that β = c • α using alternating_nonzero_generates
      := alternating_nonzero_generates ‹IsFiniteDimensional V› ‹V ≠ {0}›
        rfl ‹IsAlternatingMultilinear α› ‹β ∈ alternating_multilinear_forms n› ‹α ≠ 0›
    We have (∑ k : Fin 1, c • singleton k) = c • α using sum_one
      := sum_one _
    Then β ∈ span singleton
      := ⟨fun _ ↦ c, ‹β = c • α›.trans this.symm⟩
  We have span singleton = alternating_multilinear_forms n using Arta.Almanac.Sets.subset_antisymm
    := Arta.Almanac.Sets.subset_antisymm ‹span singleton ⊆ alternating_multilinear_forms n› this
  We have singleton is a basis of (alternating_multilinear_forms n)
    := ⟨‹LinIndep singleton›, this⟩
  By dim_eq_length, dim (alternating_multilinear_forms (V := V) (dim V)) = 1, as desired
    := dim_eq_length this

Theorem 9.39 alternating_nonzero_iff_independent (alternating top-degree forms and independence)
  Suppose V is finite-dimensional.
  Suppose V ≠ {0}.
  Let n ∈ ℕ and α ∈ MultilinearForm (V := V) n and e : Fin n → V.
  Suppose n = dim V.
  Suppose α is an alternating multilinear form.
  Suppose α ≠ 0.
  Then α e ≠ 0 ↔ e is linearly independent.
Proof
  Choose f ∈ Fin (dim V) → V such that f is a basis of V
      using basis_at_dimension
    := basis_at_dimension ‹IsFiniteDimensional V›
  By bilinear_basis_positive, 0 < dim V
    := bilinear_basis_positive ‹IsBasis f Set.univ› ‹V ≠ {0}›
  We have 0 < n
    := by omega
  First suppose α e ≠ 0
    Suppose for a contradiction that ¬ (e is linearly independent)
    By 9.28, α e = 0
      := alternating_apply_dependent ‹0 < n› ‹IsAlternatingMultilinear α› ‹¬ LinIndep e›
    This is a contradiction
  Conversely, suppose e is linearly independent
    By 2.38, e is a basis of V
      := isBasis_of_linIndep ‹IsFiniteDimensional V›
        ‹n = dim V› ‹LinIndep e›
    Suppose for a contradiction that α e = 0
    We claim that ∀ v : Fin n → V, α v = (0 : MultilinearForm n) v
      Let v ∈ Fin n → V
      We claim that ∀ k : Fin n, ∃ a : Fin n → F, v k = ∑ j, a j • e j
        Let k ∈ Fin n
        By 2.28, ∃! a : Fin n → F, v k = ∑ j, a j • e j
          := (isBasis_iff_unique e).mp ‹IsBasis e Set.univ› (v k)
        Hence ∃ a : Fin n → F, v k = ∑ j, a j • e j
          := Arta.Almanac.Logic.unique_exists this
      Choose c ∈ Fin n → Fin n → F such that ∀ k, v k = ∑ j, c k j • e j
        := Classical.axiomOfChoice this
      Define b = fun (j : Fin n) (k : Fin n) ↦ c k j
      By 9.36, α v = α e ⋅ ∑ σ : Permutation n, permutationSign σ.val ⋅ ∏ k, b (σ.val k) k
        := alternating_coordinate_formula ‹IsFiniteDimensional V› ‹V ≠ {0}›
          ‹n = dim V› ‹IsBasis e Set.univ›
          ‹∀ k, v k = ∑ j, c k j • e j› ‹IsAlternatingMultilinear α›
      Then α v = (0 : MultilinearForm n) v
        := by rw [‹α e = 0›, Arta.Almanac.RealOrComplex.zero_mul] at this
              rw [multilinear_zero_apply]; exact this
    By multilinear_ext, α = 0
      := multilinear_ext this
    This is a contradiction


end FormPermutations

end Corpus.Axler
