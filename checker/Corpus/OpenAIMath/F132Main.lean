-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.Limits
import ArtaReader
import Corpus.OpenAIMath.F132Support.Construction
import Corpus.OpenAIMath.F132Support.Labeling
import Corpus.OpenAIMath.F132Support.ParameterBounds
import Corpus.OpenAIMath.F132Support.Iterates
import Corpus.OpenAIMath.F132Support.PowerAmplification
import Corpus.OpenAIMath.F132Support.SeparationArithmetic
import Corpus.OpenAIMath.F132Support.FiniteDepthError
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

set_option maxHeartbeats 1600000

namespace Corpus.OpenAIMath.F132Main

open Arta.Almanac.Sets

arta_book

open OAI.Paper320 Filter Arta.Almanac.Reals Arta.Almanac.Limits Arta.Almanac.ElementaryFunctions
open scoped Classical BigOperators

Lemma telescoped_profile_bound
  Let d ∈ ℕ.
  Let u, v : ℕ → ℝ.
  Let epsilon, L ∈ ℝ.
  Suppose 0 ≤ epsilon.
  Suppose 0 < L.
  Suppose epsilon ⋅ 3 ^ (d + 1) ≤ 2.
  Suppose u 0 ≤ L.
  Suppose v 0 ≤ 0.
  Suppose ∀ n < d, u (n + 1) ≤ (1 + epsilon) ⋅ u n + 3 ⋅ v n.
  Suppose ∀ n < d, v (n + 1) ≤ epsilon ⋅ u n + 3 ⋅ v n.
  Then ∀ n ≤ d, u n ≤ L + epsilon ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) ∧
        u n < 2 ⋅ L ∧ v n ≤ epsilon ⋅ L ⋅ (3 ^ n - 1).
Proof
  Let n ≤ d
  By profiles_le_comparison, u n ≤ U epsilon L n ∧ v n ≤ V epsilon L n
    := profiles_le_comparison (d := d) (u := u) (v := v) (ε := epsilon) (L := L) ‹0 ≤ epsilon› ‹u 0 ≤ L› ‹v 0 ≤ 0›
      ‹∀ n < d, u (n + 1) ≤ (1 + epsilon) ⋅ u n + 3 ⋅ v n›
      ‹∀ n < d, v (n + 1) ≤ epsilon ⋅ u n + 3 ⋅ v n› n ‹n ≤ d›
  By comparisonU_refined, U epsilon L n ≤ L + epsilon ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := comparisonU_refined (d := d) (n := n) (ε := epsilon) (L := L) ‹n ≤ d› ‹0 ≤ epsilon› (by linarith) ‹epsilon ⋅ 3 ^ (d + 1) ≤ 2›
  By comparisonU_lt_two, U epsilon L n < 2 ⋅ L
    := comparisonU_lt_two (d := d) (n := n) (ε := epsilon) (L := L) ‹n ≤ d› ‹0 ≤ epsilon› ‹0 < L› ‹epsilon ⋅ 3 ^ (d + 1) ≤ 2›
  We have epsilon ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ (by positivity)).mpr ‹epsilon ⋅ 3 ^ (d + 1) ≤ 2›
  By comparison_bounds, V epsilon L n ≤ epsilon ⋅ L ⋅ (3 ^ n - 1)
    := (comparison_bounds (d := d) (ε := epsilon) (L := L) ‹0 ≤ epsilon› (by linarith) this n ‹n ≤ d›).2
  Hence u n ≤ L + epsilon ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := by linarith [‹u n ≤ U epsilon L n ∧ v n ≤ V epsilon L n›.1]
  We have u n < 2 ⋅ L
    := by linarith [‹u n ≤ U epsilon L n ∧ v n ≤ V epsilon L n›.1]
  We have v n ≤ epsilon ⋅ L ⋅ (3 ^ n - 1)
    := by linarith [‹u n ≤ U epsilon L n ∧ v n ≤ V epsilon L n›.2]
  Then u n ≤ L + epsilon ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) ∧
      u n < 2 ⋅ L ∧ v n ≤ epsilon ⋅ L ⋅ (3 ^ n - 1), as desired
    := ⟨‹u n ≤ L + epsilon ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)›, ‹u n < 2 ⋅ L›, this⟩

Lemma admissible_labels
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Then Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
        (Nat.ceil (Real.sqrt M))).
Proof
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  By goodLabeling_exists, Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
      (Nat.ceil (Real.sqrt M))), as desired
    := goodLabeling_exists ‹3 ≤ M› this (regularCyclicTournament M).toTournament

Lemma constructed_profile_bounds
  Let M ∈ ℕ.
  Let d ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Let A : GoodLabeling (regularCyclicTournament M).toTournament
        (Nat.ceil (Real.sqrt M)).
  Then ∀ ell ≤ d,
        towerSide (regularCyclicTournament M).toTournament A.label
          (constructionBase d M) (d + 1) ell false ≤ 2 ⋅ (d + 2) ⋅ M ^ ell ∧
        towerSide (regularCyclicTournament M).toTournament A.label
          (constructionBase d M) (d + 1) ell true ≤ 2 ⋅ (d + 2) ⋅ M ^ (ell + 1).
Proof
  By parameter_ge_eighty_one, 81 ≤ M
    := parameter_ge_eighty_one ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  We have 0 < M
    := by omega
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  Hence 0 < Nat.ceil (Real.sqrt M)
    := by nlinarith
  By parameter_epsilon_budget,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2
    := parameter_epsilon_budget ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  By construction_profiles, ∀ ell ≤ d,
      towerSide (regularCyclicTournament M).toTournament A.label (constructionBase d M) (d + 1) ell false ≤ 2 ⋅ (d + 2) ⋅ M ^ ell ∧
      towerSide (regularCyclicTournament M).toTournament A.label (constructionBase d M) (d + 1) ell true ≤ 2 ⋅ (d + 2) ⋅ M ^ (ell + 1), as desired
    := construction_profiles (d := d) (T := regularCyclicTournament M) A ‹0 < M› ‹0 < Nat.ceil (Real.sqrt M)› this

Lemma constructed_seed
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then ∃ f : (Fin (constructionDimension d M (Nat.ceil (Real.sqrt M))) → Bool) → Bool,
        0 < constructionDimension d M (Nat.ceil (Real.sqrt M)) ∧
        f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
        sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1) ∧
        M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false).
Proof
  By parameter_ge_eighty_one, 81 ≤ M
    := parameter_ge_eighty_one ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  We have 0 < M
    := by omega
  We have 3 ≤ M
    := by omega
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M)) ^ 2
    := le_ceil_sqrt_sq M
  Hence 0 < Nat.ceil (Real.sqrt M)
    := by nlinarith
  By admissible_labels, Nonempty (GoodLabeling (regularCyclicTournament M).toTournament
      (Nat.ceil (Real.sqrt M)))
    := admissible_labels (M := M) ‹3 ≤ M›
  Let A : GoodLabeling (regularCyclicTournament M).toTournament (Nat.ceil (Real.sqrt M)) = Arta.Almanac.Functions.choose_of_nonempty
  Let f = finalWitness d (regularCyclicTournament M) A
  By finalWitness_zero, f (fun _ ↦ false) = false
    := finalWitness_zero (d := d) (T := regularCyclicTournament M) A ‹0 < Nat.ceil (Real.sqrt M)›
  By parameter_epsilon_budget,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2
    := parameter_epsilon_budget ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  By finalWitness_sensitivity, sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)
    := finalWitness_sensitivity (d := d) (T := regularCyclicTournament M) A
      ‹0 < M› ‹0 < Nat.ceil (Real.sqrt M)› this
  By finalWitness_blockSensitivity, M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false)
    := finalWitness_blockSensitivity (d := d) (T := regularCyclicTournament M) A ‹0 < Nat.ceil (Real.sqrt M)›
  We have 0 < M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d
    := by positivity
  By nonconstant_of_blockSensitivityAt_pos, ∃ x y, f x ≠ f y
    := nonconstant_of_blockSensitivityAt_pos (f := f) (x := fun _ ↦ false) (by omega)
  By constructionDimension_pos, 0 < constructionDimension d M (Nat.ceil (Real.sqrt M))
    := constructionDimension_pos (d := d) ‹0 < M› ‹0 < Nat.ceil (Real.sqrt M)›
  Take f
  Hence 0 < constructionDimension d M (Nat.ceil (Real.sqrt M)) ∧
      f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1) ∧
      M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false), as desired
    := ⟨this, ‹f (fun _ ↦ false) = false›, ‹∃ x y, f x ≠ f y›,
      ‹sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)›, ‹M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false)›⟩

Lemma quantitative_separation
  Let d ∈ ℕ.
  Suppose 1 ≤ d.
  Then ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
        0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
        (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
          (blockSensitivity f : ℝ) / (sensitivity f) ^ 2.
Proof
  Let M : ℕ = 9 ^ (d + 1)
  We have 9 ^ (d + 1) ≤ M
    := Nat.le_refl _
  By constructed_seed, there exists f : (Fin (constructionDimension d M (Nat.ceil (Real.sqrt M))) → Bool) → Bool such that
      0 < constructionDimension d M (Nat.ceil (Real.sqrt M)) ∧
      f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1) ∧
      M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false), and call this seed
    := constructed_seed (d := d) (M := M) ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  We have 0 < M
    := by unfold M; positivity
  By quantitative_ratio_of_bounds and seed,
      (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
        (blockSensitivity f : ℝ) / (sensitivity f) ^ 2
    := quantitative_ratio_of_bounds (f := f) (d := d) (M := M) this seed.2.2.1 seed.2.2.2.1 seed.2.2.2.2
  Take constructionDimension d M (Nat.ceil (Real.sqrt M))
  Take f
  By seed, the desired result holds
    := ⟨seed.1, seed.2.1, seed.2.2.1, this⟩

Lemma unbounded_quadratic_separation
  Let C ∈ ℝ.
  Suppose 0 < C.
  Then ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
        0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
        C ⋅ (sensitivity f) ^ 2 < blockSensitivity f.
Proof
  Choose d ∈ ℕ such that 1 ≤ d ∧ C < (2 : ℝ)^d / (4 ⋅ ((d : ℝ)+2)^2), and call this depth
    := divergence_exceeds_after (C := C) (N := 1) quantitative_ratio_tendsto
  By quantitative_separation and depth, choose n ∈ ℕ such that ∃ f : (Fin n → Bool) → Bool,
      0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
      (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤ (blockSensitivity f : ℝ) / (sensitivity f) ^ 2
    := quantitative_separation (d := d) depth.1
  Choose f : (Fin n → Bool) → Bool such that
      0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
      (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤ (blockSensitivity f : ℝ) / (sensitivity f) ^ 2, and call this seed
    := ‹∃ f : (Fin n → Bool) → Bool, 0 < n ∧ f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧ (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤ (blockSensitivity f : ℝ) / (sensitivity f) ^ 2›
  By sensitivity_pos_of_nonconstant and seed, 0 < sensitivity f
    := sensitivity_pos_of_nonconstant (f := f) seed.2.2.1
  We have (0 : ℝ) < sensitivity f
    := natural_positive this
  By power_positive, 0 < (sensitivity f : ℝ)^2
    := power_positive (n := 2) this
  By depth and seed, C < (blockSensitivity f : ℝ) / (sensitivity f : ℝ)^2
    := by linarith [depth.2, seed.2.2.2]
  By lt_divide_iff, C ⋅ (sensitivity f)^2 < blockSensitivity f
    := (lt_divide_iff _ _ ‹(0 : ℝ) < (sensitivity f)^2›).mp this
  Take n
  Take f
  By seed, the desired result holds
    := ⟨seed.1, seed.2.1, seed.2.2.1, this⟩

Lemma disjoint_composition_bounds
  Let I be a set.
  Let J be a set.
  Suppose Fintype I.
  Suppose Fintype J.
  Let f : (I → Bool) → Bool.
  Let g : (J → Bool) → Bool.
  Suppose g (fun _ ↦ false) = false.
  Then sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g ∧
        compose f g (fun _ ↦ false) = f (fun _ ↦ false) ∧
        blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
          blockSensitivityAt (compose f g) (fun _ ↦ false).
Proof
  By sensitivity_compose_le, sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g
    := sensitivity_compose_le f g
  By compose_zero, compose f g (fun _ ↦ false) = f (fun _ ↦ false)
    := compose_zero (f := f) (g := g) ‹g (fun _ ↦ false) = false›
  By blockSensitivityAt_compose_zero_le,
      blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
        blockSensitivityAt (compose f g) (fun _ ↦ false)
    := blockSensitivityAt_compose_zero_le (f := f) (g := g) ‹g (fun _ ↦ false) = false›
  Hence sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g ∧
      compose f g (fun _ ↦ false) = f (fun _ ↦ false) ∧
      blockSensitivityAt f (fun _ ↦ false) ⋅ blockSensitivityAt g (fun _ ↦ false) ≤
        blockSensitivityAt (compose f g) (fun _ ↦ false), as desired
    := ⟨‹sensitivity (compose f g) ≤ sensitivity f ⋅ sensitivity g›,
      ‹compose f g (fun _ ↦ false) = f (fun _ ↦ false)›, this⟩

Lemma amplified_seed
  Let n ∈ ℕ.
  Suppose 0 < n.
  Let f : (Fin n → Bool) → Bool.
  Suppose f (fun _ ↦ false) = false.
  Let A, B ∈ ℕ.
  Suppose sensitivity f ≤ A.
  Suppose B ≤ blockSensitivityAt f (fun _ ↦ false).
  Suppose 1 < A.
  Suppose A ^ 2 < B.
  Then let alpha := Real.log B / Real.log A
      2 < alpha ∧
        (∀ m : ℕ, 0 < n ^ m ∧ iterateFin f m (fun _ ↦ false) = false ∧
          (∃ x y, iterateFin f m x ≠ iterateFin f m y) ∧
          (sensitivity (iterateFin f m) : ℝ) ^ alpha ≤
            blockSensitivityAt (iterateFin f m) (fun _ ↦ false) ∧
          ((B : ℝ) / (A : ℝ) ^ 2) ^ m ≤
            blockSensitivity (iterateFin f m) / (sensitivity (iterateFin f m) : ℝ) ^ 2) ∧
        (fun m : ℕ ↦ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)) tends to infinity.
Proof
  Let alpha : ℝ = Real.log B / Real.log A
  We have (1 : ℝ) < A
    := natural_one_lt ‹1 < A›
  We have (A : ℝ) ^ 2 < B
    := by rw [← natural_cast_power]; exact (natural_cast_lt (A^2) B).mpr ‹A ^ 2 < B›
  We have (1 : ℝ) < B
    := by nlinarith
  We have 0 < B
    := by omega
  We have (0 : ℝ) < B
    := natural_positive this
  By log_exponent_gt_two, 2 < alpha, and call this exponent
    := log_exponent_gt_two ‹(1 : ℝ) < A› ‹(A : ℝ)^2 < B›
  By rpow_log_exponent, (A : ℝ) ^ alpha = B
    := rpow_log_exponent ‹(1 : ℝ) < A› ‹(0 : ℝ) < B›
  We claim that ∀ m : ℕ,
      sensitivity (iterateFin f m) ≤ (A : ℝ)^m ∧
      (B : ℝ)^m ≤ blockSensitivityAt (iterateFin f m) (fun _ ↦ false)
    Let m ∈ ℕ
    By Arta.Almanac.Naturals.power_le_base, sensitivity f ^ m ≤ A ^ m
      := Arta.Almanac.Naturals.power_le_base (n := m) ‹sensitivity f ≤ A›
    By sensitivity_iterateFin_le, sensitivity (iterateFin f m) ≤ sensitivity f ^ m
                                                                 := sensitivity_iterateFin_le f m
                                                               ≤ A ^ m
                                                                 := ‹sensitivity f ^ m ≤ A ^ m›
    We have sensitivity (iterateFin f m) ≤ (A : ℝ)^m
      := by rw [← natural_cast_power]; exact (natural_cast_le _ _).mpr this
    By Arta.Almanac.Naturals.power_le_base, B ^ m ≤ blockSensitivityAt f (fun _ ↦ false) ^ m
      := Arta.Almanac.Naturals.power_le_base (n := m) ‹B ≤ blockSensitivityAt f (fun _ ↦ false)›
    By blockSensitivityAt_iterateFin_zero, B ^ m ≤ blockSensitivityAt f (fun _ ↦ false) ^ m
                                                   := ‹B ^ m ≤ blockSensitivityAt f (fun _ ↦ false) ^ m›
                                                 ≤ blockSensitivityAt (iterateFin f m) (fun _ ↦ false)
                                                   := blockSensitivityAt_iterateFin_zero (f := f) ‹f (fun _ ↦ false) = false› m
    We have B^m ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)
      := by rw [← natural_cast_power]; exact (natural_cast_le _ _).mpr this
    Then sensitivity (iterateFin f m) ≤ (A : ℝ)^m ∧
        (B : ℝ)^m ≤ blockSensitivityAt (iterateFin f m) (fun _ ↦ false), as desired
      := ⟨‹sensitivity (iterateFin f m) ≤ (A : ℝ)^m›, this⟩
  We have ∀ m : ℕ,
      sensitivity (iterateFin f m) ≤ (A : ℝ)^m ∧
      (B : ℝ)^m ≤ blockSensitivityAt (iterateFin f m) (fun _ ↦ false), and call this bounds
    := this
  We claim that ∀ m : ℕ, 0 < n ^ m ∧ iterateFin f m (fun _ ↦ false) = false ∧
      (∃ x y, iterateFin f m x ≠ iterateFin f m y) ∧
      (sensitivity (iterateFin f m) : ℝ) ^ alpha ≤
        blockSensitivityAt (iterateFin f m) (fun _ ↦ false) ∧
      ((B : ℝ) / (A : ℝ)^2)^m ≤
        blockSensitivity (iterateFin f m) / (sensitivity (iterateFin f m) : ℝ)^2, and call this separation
    Let m ∈ ℕ
    We have 0 < n ^ m
      := Arta.Almanac.Naturals.power_positive (n := m) ‹0 < n›
    By iterateFin_zero, iterateFin f m (fun _ ↦ false) = false
      := iterateFin_zero (f := f) ‹f (fun _ ↦ false) = false› m
    We have 0 < blockSensitivityAt f (fun _ ↦ false)
      := by omega
    By iterateFin_nonconstant, ∃ x y, iterateFin f m x ≠ iterateFin f m y
      := iterateFin_nonconstant (f := f) ‹f (fun _ ↦ false) = false› this m
    By sensitivity_pos_of_nonconstant, 0 < sensitivity (iterateFin f m)
      := sensitivity_pos_of_nonconstant (f := iterateFin f m) this
    We have (0 : ℝ) < sensitivity (iterateFin f m)
      := natural_positive this
    By bounds, sensitivity (iterateFin f m) ≤ (A : ℝ)^m
      := (bounds m).1
    By real_power_monotone,
        (sensitivity (iterateFin f m))^alpha ≤ ((A : ℝ)^m)^alpha
      := real_power_monotone (by positivity) this (by linarith)
    By real_power_natural_commute, (A^m)^alpha = (B : ℝ)^m
      := by rw [real_power_natural_commute (x := A) (m := m) (a := alpha) (by positivity), ‹(A : ℝ)^alpha=B›]
    By bounds, (sensitivity (iterateFin f m))^alpha ≤
        (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)
      := by linarith [(bounds m).2]
    By bounds, B^m ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)
      := (bounds m).2
    By ratio_of_bounds,
        (B : ℝ)^m / ((A : ℝ)^m)^2 ≤
          (blockSensitivity (iterateFin f m) : ℝ) / (sensitivity (iterateFin f m))^2
      := ratio_of_bounds (f := iterateFin f m) (s := A^m) (b := B^m)
        ‹(0 : ℝ) < sensitivity (iterateFin f m)› ‹(sensitivity (iterateFin f m) : ℝ) ≤ A^m›
        this (by positivity)
    We have ((B : ℝ) / (A : ℝ)^2)^m = (B : ℝ)^m / ((A : ℝ)^m)^2
      := by rw [divide_power (y := A^2) B m (by positivity), ← power_iterate, ← power_iterate, show 2⋅m=m⋅2 from by omega]
    Hence ((B : ℝ) / (A : ℝ)^2)^m ≤
        (blockSensitivity (iterateFin f m) : ℝ) / (sensitivity (iterateFin f m))^2
      := by rw [this]; assumption
    Hence 0 < n^m ∧ iterateFin f m (fun _ ↦ false) = false ∧
        (∃ x y, iterateFin f m x ≠ iterateFin f m y) ∧
        (sensitivity (iterateFin f m))^alpha ≤
          (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ) ∧
        ((B : ℝ) / (A : ℝ)^2)^m ≤
          blockSensitivity (iterateFin f m) / (sensitivity (iterateFin f m))^2, as desired
      := ⟨‹0 < n^m›, ‹iterateFin f m (fun _ ↦ false)=false›,
        ‹∃ x y, iterateFin f m x ≠ iterateFin f m y›,
        ‹(sensitivity (iterateFin f m))^alpha ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)›, this⟩
  We claim that ∀ m : ℕ, B^m ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)
    Let m ∈ ℕ
    By bounds, B^m ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ), as desired
      := (bounds m).2
  By powers_diverge, (fun m : ℕ ↦ (B : ℝ)^m) tends to infinity
    := powers_diverge ‹(1 : ℝ) < B›
  By diverges_by_lower_bound, (fun m : ℕ ↦ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)) tends to infinity
    := diverges_by_lower_bound ‹∀ m : ℕ, B^m ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)› this
  By exponent and separation, the desired result holds
    := ⟨‹2 < alpha›, ‹∀ m : ℕ, 0 < n ^ m ∧ iterateFin f m (fun _ ↦ false) = false ∧ (∃ x y, iterateFin f m x ≠ iterateFin f m y) ∧ (sensitivity (iterateFin f m)) ^ alpha ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ) ∧ ((B : ℝ) / A^2)^m ≤ (blockSensitivity (iterateFin f m) : ℝ) / (sensitivity (iterateFin f m) : ℝ)^2›, this⟩

Lemma fixed_power_separation
  ∃ alpha : ℝ, 2 < alpha ∧
        ∃ n : ℕ → ℕ, ∃ F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool,
          (∀ m : ℕ, 1 ≤ m → 0 < n m ∧ F m (fun _ ↦ false) = false ∧
            (∃ x y, F m x ≠ F m y) ∧
            (sensitivity (F m)) ^ alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
            ((128 : ℝ) / 121) ^ m ≤ blockSensitivity (F m) / (sensitivity (F m) : ℝ) ^ 2) ∧
          (fun m : ℕ ↦ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ)) tends to infinity.
Proof
  Let M : ℕ = 9 ^ 10
  We have 9 ^ (9 + 1) ≤ M
    := Nat.le_refl _
  Choose f : (Fin (constructionDimension 9 M (Nat.ceil (Real.sqrt M))) → Bool) → Bool such that
      0 < constructionDimension 9 M (Nat.ceil (Real.sqrt M)) ∧
      f (fun _ ↦ false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ 2 ⋅ (9 + 2) ⋅ M ^ (9 + 1) ∧
      M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9 ≤ blockSensitivityAt f (fun _ ↦ false), and call this seed
    := constructed_seed (d := 9) (M := M) (by norm_num) ‹9 ^ (9 + 1) ≤ M›
  Let A : ℕ = 22 ⋅ M ^ 10
  Let B : ℕ = M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9
  We have 0 < M, and call this positiveM
    := by unfold M; positivity
  By depth_nine_seed_gap and positiveM, 1 < A ∧ A ^ 2 < B, and call this gap
    := depth_nine_seed_gap (M := M) positiveM
  By gap, 0 < B
    := Nat.lt_of_le_of_lt (by positivity) gap.2
  By seed, 0 < blockSensitivityAt f (fun _ ↦ false), and call this positiveBlockSensitivity
    := Nat.lt_of_lt_of_le ‹0 < B› seed.2.2.2.2
  By natural_positive and positiveM, (0 : ℝ) < M
    := natural_positive positiveM
  By depth_nine_seed_ratio and this,
      (128 : ℝ) / 121 ≤ M^2 ⋅ (2⋅(M : ℝ)^2+1)^9 / (22⋅M^10)^2
    := depth_nine_seed_ratio (M := M) this
  We have (128 : ℝ) / 121 ≤ (B : ℝ) / A^2, and call this seedRatio
    := by simp only [A, B, natural_cast_product, natural_cast_power, natural_cast_sum, natural_cast_one]; exact this
  Let alpha : ℝ = Real.log B / Real.log A
  Let N : ℕ → ℕ = fun m ↦ Fintype.card (Fin (constructionDimension 9 M (Nat.ceil (Real.sqrt M)))) ^ m
  Let F : ∀ m : ℕ, (Fin (N m) → Bool) → Bool = fun m ↦ iterateFin f m
  By amplified_seed, seed and gap, 2 < alpha ∧
      (∀ m : ℕ, 0 < (constructionDimension 9 M (Nat.ceil (Real.sqrt M)))^m ∧
        iterateFin f m (fun _ ↦ false) = false ∧ (∃ x y, iterateFin f m x ≠ iterateFin f m y) ∧
        (sensitivity (iterateFin f m))^alpha ≤ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ) ∧
        ((B : ℝ) / (A : ℝ)^2)^m ≤ blockSensitivity (iterateFin f m) / (sensitivity (iterateFin f m) : ℝ)^2) ∧
      (fun m : ℕ ↦ (blockSensitivityAt (iterateFin f m) (fun _ ↦ false) : ℝ)) tends to infinity,
      and call this amplification
    := amplified_seed (f := f) (A := A) (B := B) seed.1 seed.2.1
      seed.2.2.2.1 seed.2.2.2.2 gap.1 gap.2
  We claim that ∀ m : ℕ, 1 ≤ m →
      0 < N m ∧
      F m (fun _ ↦ false) = false ∧ (∃ x y, F m x ≠ F m y) ∧
      (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
      ((128 : ℝ) / 121)^m ≤ blockSensitivity (F m) / (sensitivity (F m) : ℝ)^2
    Let m ∈ ℕ
    Suppose 1 ≤ m
    By iterateFin_nonconstant, seed and positiveBlockSensitivity,
        ∃ x y, iterateFin f m x ≠ iterateFin f m y
      := iterateFin_nonconstant (f := f) seed.2.1 positiveBlockSensitivity m
    By seedRatio and power_le_power, ((128 : ℝ) / 121)^m ≤ ((B : ℝ) / A^2)^m
      := power_le_power (n := m) (by norm_num) seedRatio
    By amplification, ((128 : ℝ) / 121)^m ≤
        (blockSensitivity (iterateFin f m) : ℝ) / (sensitivity (iterateFin f m))^2
      := by linarith [(amplification.2.1 m).2.2.2.2]
    By amplification and Arta.Almanac.FiniteSets.card_fin, 0 < N m
      := by unfold N; rw [Arta.Almanac.FiniteSets.card_fin]; exact (amplification.2.1 m).1
    Hence 0 < N m ∧ F m (fun _ ↦ false) = false ∧
        (∃ x y, F m x ≠ F m y) ∧
        (sensitivity (F m))^alpha ≤ (blockSensitivityAt (F m) (fun _ ↦ false) : ℝ) ∧
        ((128 : ℝ) / 121)^m ≤ blockSensitivity (F m) / (sensitivity (F m) : ℝ)^2, as desired
      := ⟨this, (amplification.2.1 m).2.1,
        ‹∃ x y, iterateFin f m x ≠ iterateFin f m y›, (amplification.2.1 m).2.2.2.1,
        ‹((128 : ℝ) / 121)^m ≤ (blockSensitivity (iterateFin f m) : ℝ) / (sensitivity (iterateFin f m))^2›⟩
  By amplification, the desired result holds
    := ⟨alpha, amplification.1, N, F, this, amplification.2.2⟩

end Corpus.OpenAIMath.F132Main
