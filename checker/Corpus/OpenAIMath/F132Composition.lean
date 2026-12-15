-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Introduction
import Corpus.OpenAIMath.F132Support.Iterates
import Corpus.OpenAIMath.F132Support.PowerAmplification
import ArtaReader.Almanac.Limits
import ArtaReader.Almanac.LeanLibrary.Nat

namespace Corpus.OpenAIMath.F132


open Corpus.OpenAIMath.F132Main
open OAI.Paper320 Filter Arta.Almanac.Limits
open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums

attribute [local phrase "X is a set"] Arta.Almanac.Sets.IsSet

arta_book


Definition sensitive_block_family
  Let I be a set.
  Let p ∈ ℕ and B : Fin p → Finset I and f : (I → Bool) → Bool and x : I → Bool.
  B is a sensitive block family for f at x iff
    (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
    ∀ i, (B i) is nonempty ∧ f (flip x (B i)) ≠ f x.

Lemma 4.2 composition (disjoint composition)
  Let a, b ∈ ℕ and f : (Fin a → Bool) → Bool and g : (Fin b → Bool) → Bool.
  Then sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g ∧
    (g (fun _ ↦ false) = false →
      compose f g (fun _ ↦ false) = f (fun _ ↦ false) ∧
      blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
        blockSensitivityAt (compose f g) (fun _ ↦ false) ∧
      ∀ p q : ℕ, ∀ C : Fin p → Finset (Fin a), ∀ D : Fin q → Finset (Fin b),
        C is a sensitive block family for f at (fun _ ↦ false) →
        D is a sensitive block family for g at (fun _ ↦ false) →
        (Pairwise fun i j : Fin p × Fin q ↦ Disjoint (C i.1 ×ˢ D i.2) (C j.1 ×ˢ D j.2)) ∧
        ∀ i : Fin p × Fin q, (C i.1 ×ˢ D i.2) is nonempty ∧
          compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) ≠ compose f g (fun _ ↦ false)).
Proof
  To prove that sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g,
      by sensitivity_compose_le, sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g, as desired
    := sensitivity_compose_le f g
  Suppose g (fun _ ↦ false) = false
  To prove that compose f g (fun _ ↦ false) = f (fun _ ↦ false),
      by compose_zero, compose f g (fun _ ↦ false) = f (fun _ ↦ false), as desired
    := compose_zero (g := g) f ‹g (fun _ ↦ false) = false›
  To prove that blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
      blockSensitivityAt (compose f g) (fun _ ↦ false),
      by blockSensitivityAt_compose_zero_le,
        blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
          blockSensitivityAt (compose f g) (fun _ ↦ false), as desired
    := blockSensitivityAt_compose_zero_le (g := g) f ‹g (fun _ ↦ false) = false›
  Let p, q ∈ ℕ
  Let C : Fin p → Finset (Fin a)
  Let D : Fin q → Finset (Fin b)
  Suppose C is a sensitive block family for f at (fun _ ↦ false), and call this outer
  Suppose D is a sensitive block family for g at (fun _ ↦ false), and call this inner
  By outer, inner and pairwise_products,
      Pairwise fun i j : Fin p × Fin q ↦ Disjoint (C i.1 ×ˢ D i.2) (C j.1 ×ˢ D j.2)
    := pairwise_products outer.1 inner.1
  We claim that ∀ i : Fin p × Fin q, (C i.1 ×ˢ D i.2) is nonempty ∧
      compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) ≠ compose f g (fun _ ↦ false)
    Let i ∈ Fin p × Fin q
    By outer, (C i.1) is nonempty
      := (outer.2 i.1).1
    By inner, (D i.2) is nonempty
      := (inner.2 i.2).1
    By product_nonempty, (C i.1 ×ˢ D i.2) is nonempty
      := product_nonempty ‹(C i.1).Nonempty› this
    By inner, g (flip (fun _ ↦ false) (D i.2)) ≠ g (fun _ ↦ false)
      := (inner.2 i.2).2
    By compose_flip_product_zero,
        compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) = f (flip (fun _ ↦ false) (C i.1))
      := compose_flip_product_zero (g := g) (D := D i.2) f (C i.1) ‹g (fun _ ↦ false) = false› this
    By compose_zero, compose f g (fun _ ↦ false) = f (fun _ ↦ false)
      := compose_zero (g := g) f ‹g (fun _ ↦ false) = false›
    By outer, compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) ≠ compose f g (fun _ ↦ false)
      := by rw [this, ‹compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) = _›]; exact (outer.2 i.1).2
    Hence (C i.1 ×ˢ D i.2) is nonempty ∧
        compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) ≠ compose f g (fun _ ↦ false), as desired
      := ⟨‹(C i.1 ×ˢ D i.2).Nonempty›, this⟩
  Hence
      (Pairwise fun i j : Fin p × Fin q ↦ Disjoint (C i.1 ×ˢ D i.2) (C j.1 ×ˢ D j.2)) ∧
      ∀ i : Fin p × Fin q, (C i.1 ×ˢ D i.2) is nonempty ∧
        compose f g (flip (fun _ ↦ false) (C i.1 ×ˢ D i.2)) ≠ compose f g (fun _ ↦ false), as desired
    := ⟨‹Pairwise fun i j : Fin p × Fin q ↦ Disjoint (C i.1 ×ˢ D i.2) (C j.1 ×ˢ D j.2)›, this⟩

Corollary 4.3 power_separation (a fixed exponent by composition)
  ∃ α : ℝ, 2 < α ∧ ∃ n : ℕ → ℕ, ∃ F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool,
    (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ (F m) is nonconstant ∧
      (sensitivity (F m)) ^ α ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) ∧
    (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity.
Proof
  By fixed_power_separation, choose alpha ∈ ℝ such that 2 < alpha ∧
      ∃ n : ℕ → ℕ, ∃ F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool,
        (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ F m (fun _ ↦ false) = false ∧
          (∃ x y, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ)^alpha ≤ blockSensitivityAt (F m) (fun _ ↦ false) ∧
          (128/121)^m ≤ blockSensitivity (F m)/(sensitivity (F m) : ℝ)^2) ∧
        (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity
    := Corpus.OpenAIMath.F132Main.fixed_power_separation
  We have 2 < alpha, and call this exponent
    := (‹2 < alpha ∧ _›).1
  Choose n : ℕ → ℕ such that ∃ F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool,
        (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ F m (fun _ ↦ false) = false ∧
          (∃ x y, F m x ≠ F m y) ∧
          (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
          (128/121)^m ≤ blockSensitivity (F m)/(sensitivity (F m) : ℝ)^2) ∧
        (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity
    := (‹2 < alpha ∧ _›).2
  Choose F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool such that
        (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ F m (fun _ ↦ false) = false ∧
          (∃ x y, F m x ≠ F m y) ∧
          (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
          (128/121)^m ≤ blockSensitivity (F m)/(sensitivity (F m) : ℝ)^2) ∧
        (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity, and call this separation
    := ‹∃ F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool, (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ F m (fun _ ↦ false) = false ∧ (∃ x y, F m x ≠ F m y) ∧ (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧ (128/121)^m ≤ blockSensitivity (F m)/(sensitivity (F m) : ℝ)^2) ∧ (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity›
  We claim that ∀ m : ℕ, 1 ≤ m → 0 < n m ∧ (F m) is nonconstant ∧
      (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)
    Let m ∈ ℕ
    Suppose 1 ≤ m
    By separation, 0 < n m ∧ F m (fun _ ↦ false) = false ∧
        (∃ x y, F m x ≠ F m y) ∧
        (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
        (128/121)^m ≤ blockSensitivity (F m)/(sensitivity (F m) : ℝ)^2
      := separation.1 m ‹1 ≤ m›
    Hence 0 < n m ∧ (F m) is nonconstant ∧
        (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ), as desired
      := ⟨this.1, this.2.2.1, this.2.2.2.1⟩
  By exponent and separation, the desired result holds
    := ⟨alpha, exponent, n, F, this, separation.2⟩

end Corpus.OpenAIMath.F132
