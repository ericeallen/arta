-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Main
import ArtaReader.Almanac.LeanLibrary.Nat

namespace Corpus.OpenAIMath.F132

open Arta.Almanac.Sets

open Corpus.OpenAIMath.F132Main
open OAI.Paper320

arta_book


Definition nonconstant
  Let I be a set.
  Let f : (I → Bool) → Bool.
  f is nonconstant iff ∃ x y, f x ≠ f y.

Theorem 1.1 superquadratic_separation (superquadratic separation)
  (∀ C : ℝ, 0 < C → ∃ n : ℕ, 0 < n ∧
    ∃ f : (Fin n → Bool) → Bool,
      f is nonconstant ∧ C ⋅ (sensitivity f) ^ 2 < blockSensitivity f) ∧
    (∀ d M : ℕ, 1 ≤ d → 9 ^ (d + 1) ≤ M →
      ∀ T : RegularTournament M,
      ∀ A : GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M)),
        (finalWitness d T A) is nonconstant ∧
        (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
          blockSensitivity (finalWitness d T A) /
            (sensitivity (finalWitness d T A) : ℝ) ^ 2).
Proof
  To prove that ∀ C : ℝ, 0 < C → ∃ n : ℕ, 0 < n ∧ ∃ f : (Fin n → Bool) → Bool,
      f is nonconstant ∧ C ⋅ (sensitivity f)^2 < blockSensitivity f, let C ∈ ℝ
    Suppose 0 < C
    By unbounded_quadratic_separation,
        choose n ∈ ℕ such that ∃ f : (Fin n → Bool) → Bool,
        0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
        C ⋅ (sensitivity f)^2 < blockSensitivity f
      := Corpus.OpenAIMath.F132Main.unbounded_quadratic_separation ‹0 < C›
    Choose f : (Fin n → Bool) → Bool such that
        0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
        C ⋅ (sensitivity f)^2 < blockSensitivity f, and call this seed
      := this
    Take n, f
      := seed.1
    By seed, the desired result holds
      := ⟨seed.2.2.1, seed.2.2.2⟩
  Let d, M ∈ ℕ
    Suppose 1 ≤ d
    Suppose 9 ^ (d + 1) ≤ M
    Let T : RegularTournament M
    Let A : GoodLabeling T.toTournament (Nat.ceil (Real.sqrt M))
    By parameter_ge_eighty_one, 81 ≤ M
      := parameter_ge_eighty_one ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
    We have 0 < M
      := by omega
    By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
      := le_ceil_sqrt_sq M
    Hence 0 < Nat.ceil (Real.sqrt M)
      := by nlinarith
    Let f = finalWitness d T A
    By finalWitness_blockSensitivity,
        M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false)
      := finalWitness_blockSensitivity (d := d) (T := T) A
        ‹0 < Nat.ceil (Real.sqrt M)›
    We have 0 < M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d
      := by positivity
    By nonconstant_of_blockSensitivityAt_pos, f is nonconstant
      := nonconstant_of_blockSensitivityAt_pos (f := f) (x := fun _ ↦ false) (by omega)
    By parameter_epsilon_budget,
        ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2
      := parameter_epsilon_budget ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
    By finalWitness_sensitivity, sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)
      := finalWitness_sensitivity (d := d) (T := T) A
        ‹0 < M› ‹0 < Nat.ceil (Real.sqrt M)› this
    By quantitative_ratio_of_bounds,
        (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
          (blockSensitivity f : ℝ) / (sensitivity f) ^ 2
      := quantitative_ratio_of_bounds (f := f) (d := d) (M := M)
        ‹0 < M› ‹f is nonconstant› this
        ‹M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false)›
    Hence f is nonconstant ∧
        (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
          blockSensitivity f / (sensitivity f : ℝ) ^ 2, as desired
      := ⟨‹f is nonconstant›, this⟩

end Corpus.OpenAIMath.F132
