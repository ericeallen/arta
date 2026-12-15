-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader

import Corpus.OpenAIMath.F132Support.ComparisonSequences
import ArtaReader.Almanac.Reals

namespace OAI

arta_book

namespace Paper320

open Arta.Almanac.Reals

Lemma geometric_error_le
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ≤ L.
Proof
  By power_monotone, (3 : ℝ) ^ (n + 1) ≤ 3 ^ (d + 1)
    := power_monotone (by norm_num) (by omega)
  By multiply_le_left, ε ⋅ 3 ^ (n + 1) ≤ ε ⋅ 3 ^ (d + 1)
    := multiply_le_left this ‹0 ≤ ε›
  Hence ε ⋅ 3 ^ (n + 1) ≤ 2
    := by linarith
  By multiply_le_right, ε ⋅ 3 ^ (n + 1) ⋅ L ≤ 2 ⋅ L
    := multiply_le_right this ‹0 ≤ L›
  By power_successor, (3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3
    := power_successor 3 n
  We have ε ⋅ (3 ^ n ⋅ 3) ⋅ L ≤ 2 ⋅ L
    := by rw [← ‹(3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3›]; exact ‹ε ⋅ 3 ^ (n + 1) ⋅ L ≤ 2 ⋅ L›
  Hence (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ≤ L, as desired
    := by nlinarith [multiply_nonnegative ‹0 ≤ ε› ‹0 ≤ L›]

Lemma coupled_profiles_bound
  Let d ∈ ℕ.
  Let u, v : ℕ → ℝ.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Suppose u 0 ≤ L.
  Suppose v 0 ≤ 0.
  Suppose ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n.
  Suppose ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n.
  Then ∀ n ≤ d, u n ≤ 2 ⋅ L ∧ v n ≤ ε ⋅ L ⋅ (3 ^ n - 1).
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  Let n ≤ d
  By profiles_le_comparison, u n ≤ U ε L n ∧ v n ≤ V ε L n
    := profiles_le_comparison (d := d) (u := u) (v := v) (ε := ε) (L := L) ‹0 ≤ ε› ‹u 0 ≤ L› ‹v 0 ≤ 0› ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n› n ‹n ≤ d›
  By comparison_bounds, U ε L n ≤ 2 ⋅ L ∧ V ε L n ≤ ε ⋅ L ⋅ (3 ^ n - 1)
    := comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› n ‹n ≤ d›
  Hence u n ≤ 2 ⋅ L
    := by linarith [‹u n ≤ U ε L n ∧ v n ≤ V ε L n›.1, ‹U ε L n ≤ 2 ⋅ L ∧ V ε L n ≤ ε ⋅ L ⋅ (3 ^ n - 1)›.1]
  Hence v n ≤ ε ⋅ L ⋅ (3 ^ n - 1)
    := by linarith [‹u n ≤ U ε L n ∧ v n ≤ V ε L n›.2, ‹U ε L n ≤ 2 ⋅ L ∧ V ε L n ≤ ε ⋅ L ⋅ (3 ^ n - 1)›.2]
  Then u n ≤ 2 ⋅ L ∧ v n ≤ ε ⋅ L ⋅ (3 ^ n - 1), as desired
    := ⟨‹u n ≤ 2 ⋅ L›, this⟩

end Paper320

end OAI

namespace Corpus.OpenAIMath.F132

open scoped OAI

open Arta.Almanac.Reals OAI.Paper320

arta_book



Lemma epsilon_choice
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤
        2 / Real.sqrt M ∧
      2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1).
Proof
  By power_monotone, (9 : ℝ) ^ 2 ≤ 9 ^ (d + 1)
    := power_monotone (by norm_num) (by omega)
  We have ((9 ^ (d + 1) : ℕ) : ℝ) ≤ M
    := (natural_cast_le _ _).mpr ‹9 ^ (d + 1) ≤ M›
  We have ((9 ^ (d + 1) : ℕ) : ℝ) = (9 : ℝ) ^ (d + 1)
    := by rw [natural_cast_power]; norm_num
  Hence (9 : ℝ) ^ (d + 1) ≤ M
    := by linarith
  Hence (81 : ℝ) ≤ M
    := by nlinarith only [‹(9 : ℝ) ^ 2 ≤ 9 ^ (d + 1)›, ‹(9 : ℝ) ^ (d + 1) ≤ M›]
  Hence (0 : ℝ) < M
    := by linarith only [‹(81 : ℝ) ≤ M›]
  We have (0 : ℝ) ≤ M
    := by linarith
  By sqrt_positive, 0 < Real.sqrt M
    := sqrt_positive ‹(0 : ℝ) < M›
  By sqrt_nonnegative, 0 ≤ Real.sqrt M
    := sqrt_nonnegative ‹(0 : ℝ) ≤ M›
  We have (9 : ℝ) ^ 2 ≤ M
    := by nlinarith only [‹(81 : ℝ) ≤ M›]
  By le_sqrt_iff, 9 ≤ Real.sqrt M
    := (le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 9) ‹(0 : ℝ) ≤ M›).mpr this
  By ceiling_lt_add_one, Nat.ceil (Real.sqrt M) < Real.sqrt M + 1
    := ceiling_lt_add_one ‹0 ≤ Real.sqrt M›
  Hence Nat.ceil (Real.sqrt M) ≤ 2 ⋅ Real.sqrt M
    := by linarith
  We have 16 ≤ 2 ⋅ Real.sqrt M
    := by linarith
  By maximum_le and natural_cast_maximum,
      max (Nat.ceil (Real.sqrt M)) 16 ≤ 2 ⋅ Real.sqrt M
    := by rw [natural_cast_maximum]; exact (maximum_le _ _ _).mpr ⟨‹Nat.ceil (Real.sqrt M) ≤ 2 ⋅ Real.sqrt M›, this⟩
  By sqrt_square, Real.sqrt M ^ 2 = M
    := sqrt_square ‹(0 : ℝ) ≤ M›
  By multiply_le_right, ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) ⋅ Real.sqrt M ≤
      2 ⋅ Real.sqrt M ⋅ Real.sqrt M
    := multiply_le_right ‹max (Nat.ceil (Real.sqrt M)) 16 ≤ 2 ⋅ Real.sqrt M› ‹0 ≤ Real.sqrt M›
  By divide_le_divide,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤ 2 / Real.sqrt M
    := (divide_le_divide _ _ ‹(0 : ℝ) < M› ‹0 < Real.sqrt M›).mpr (by nlinarith [this])
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By power_iterate, ((3 : ℝ) ^ (d + 1)) ^ 2 = 9 ^ (d + 1)
    := by rw [← power_iterate, show (d + 1) ⋅ 2 = 2 ⋅ (d + 1) by omega, power_iterate]; norm_num
  By le_sqrt_iff, 3 ^ (d + 1) ≤ Real.sqrt M
    := (le_sqrt_iff (by linarith) ‹(0 : ℝ) ≤ M›).mpr (by rw [‹((3 : ℝ) ^ (d + 1)) ^ 2 = 9 ^ (d + 1)›]; exact ‹(9 : ℝ) ^ (d + 1) ≤ M›)
  By divide_antitone_denominator, 2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1)
    := divide_antitone_denominator (by norm_num) ‹(0 : ℝ) < 3 ^ (d + 1)› this
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤ 2 / Real.sqrt M ∧
      2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1), as desired
    := ⟨‹max (Nat.ceil (Real.sqrt M)) 16 / M ≤ 2 / Real.sqrt M›, this⟩

Lemma geometric_error_le
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ≤ L.
Proof
  By OAI.Paper320.geometric_error_le,
      (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ≤ L, as desired
    := OAI.Paper320.geometric_error_le (d := d) (n := n) (ε := ε) (L := L) ‹n ≤ d› ‹0 ≤ ε› ‹0 ≤ L› ‹ε ⋅ 3 ^ (d + 1) ≤ 2›

Lemma strengthened_profile_bound
  Let d ∈ ℕ.
  Let u, v : ℕ → ℝ.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Suppose u 0 ≤ L.
  Suppose v 0 ≤ 0.
  Suppose ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n.
  Suppose ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n.
  Then ∀ n ≤ d, u n ≤ L + (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ∧
        v n ≤ ε ⋅ L ⋅ (3 ^ n - 1).
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  Let n ≤ d
  By profiles_le_comparison, u n ≤ U ε L n ∧ v n ≤ V ε L n
    := profiles_le_comparison (d := d) (u := u) (v := v) (ε := ε) (L := L) ‹0 ≤ ε› ‹u 0 ≤ L› ‹v 0 ≤ 0› ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n› n ‹n ≤ d›
  By comparisonU_refined,
      U ε L n ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := comparisonU_refined (d := d) (n := n) (ε := ε) (L := L) ‹n ≤ d› ‹0 ≤ ε› ‹0 ≤ L› ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By comparison_bounds, V ε L n ≤ ε ⋅ L ⋅ (3 ^ n - 1)
    := (comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› n ‹n ≤ d›).2
  We have 0 ≤ ε ⋅ L ⋅ n
    := by positivity
  Hence u n ≤ L + (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1)
    := by nlinarith [‹u n ≤ U ε L n ∧ v n ≤ V ε L n›.1]
  Hence v n ≤ ε ⋅ L ⋅ (3 ^ n - 1)
    := by linarith [‹u n ≤ U ε L n ∧ v n ≤ V ε L n›.2]
  Then u n ≤ L + (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ∧ v n ≤ ε ⋅ L ⋅ (3 ^ n - 1), as desired
    := ⟨‹u n ≤ L + (3 / 2) ⋅ ε ⋅ L ⋅ (3 ^ n - 1)›, this⟩

Lemma quantitative_normalized_profile_bound
  Let d ∈ ℕ.
  Let u, v : ℕ → ℝ.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ≤ 2 / 3 ^ (d + 1).
  Suppose u 0 ≤ L.
  Suppose v 0 ≤ 0.
  Suppose ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n.
  Suppose ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n.
  Then ∀ n ≤ d, u n ≤ 2 ⋅ L ∧ v n ≤ ε ⋅ L ⋅ (3 ^ n - 1).
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ⋅ 3 ^ (d + 1) ≤ 2
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mp ‹ε ≤ 2 / 3 ^ (d + 1)›
  By coupled_profiles_bound, ∀ n ≤ d, u n ≤ 2 ⋅ L ∧ v n ≤ ε ⋅ L ⋅ (3 ^ n - 1), as desired
    := coupled_profiles_bound (d := d) (u := u) (v := v) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› this ‹u 0 ≤ L› ‹v 0 ≤ 0› ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n›

end Corpus.OpenAIMath.F132
