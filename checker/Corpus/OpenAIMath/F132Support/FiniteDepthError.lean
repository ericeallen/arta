-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader

import Corpus.OpenAIMath.F132Support.ComparisonSequences

namespace OAI

arta_book

namespace Paper320

open Arta.Almanac.Reals

Lemma three_pow_linear_lower
  Let n ∈ ℕ.
  Then 2 ⋅ n + 1 ≤ (3 : ℝ) ^ n.
Proof
  By bernoulli, 1 + n ⋅ 2 ≤ (1 + 2 : ℝ) ^ n
    := bernoulli (x := 2) n (by norm_num)
  We have (1 + 2 : ℝ) = 3
    := by norm_num
  Hence 2 ⋅ n + 1 ≤ (3 : ℝ) ^ n, as desired
    := by rw [← ‹(1 + 2 : ℝ) = 3›]; linarith

Lemma finite_depth_error_fraction
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε ∈ ℝ.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) ≤
        (3 ^ (n + 1) - 3 - 2 ⋅ n) / 3 ^ (d + 1) ∧
        (3 ^ (n + 1) - 3 - 2 ⋅ (n : ℝ)) / 3 ^ (d + 1) < 1.
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By three_pow_linear_lower, 2 ⋅ n + 1 ≤ (3 : ℝ) ^ n
    := three_pow_linear_lower n
  Hence 0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ n - 1) - n
    := by nlinarith [natural_nonnegative n]
  By power_successor, (3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3
    := power_successor 3 n
  Then ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
       ≤ (2 / 3 ^ (d + 1)) ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
         := multiply_le_right ‹ε ≤ 2 / 3 ^ (d + 1)› ‹0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ n - 1) - n›
       = (3 ^ (n + 1) - 3 - 2 ⋅ n) / 3 ^ (d + 1)
         := by rw [‹(3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3›]; ring
  By power_monotone, (3 : ℝ) ^ (n + 1) ≤ 3 ^ (d + 1)
    := power_monotone (by norm_num) (by omega)
  Then (3 ^ (n + 1) - 3 - 2 ⋅ (n : ℝ)) / 3 ^ (d + 1) < 1
    := by rw [div_lt_one _ ‹(0 : ℝ) < 3 ^ (d + 1)›]; linarith [natural_nonnegative n]
  Then ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) ≤ (3 ^ (n + 1) - 3 - 2 ⋅ n) / 3 ^ (d + 1) ∧
      (3 ^ (n + 1) - 3 - 2 ⋅ (n : ℝ)) / 3 ^ (d + 1) < 1, as desired
    := ⟨‹ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) ≤ (3 ^ (n + 1) - 3 - 2 ⋅ n) / 3 ^ (d + 1)›, this⟩

Lemma comparisonV_step_bound
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then V ε L (n + 1) ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ∧
        2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1) = ε ⋅ L ⋅ (3 ^ (n + 1) - 1).
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By comparison_bounds, U ε L n ≤ 2 ⋅ L ∧ V ε L n ≤ ε ⋅ L ⋅ (3 ^ n - 1)
    := comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› n ‹n ≤ d›
  By multiply_le_left, ε ⋅ U ε L n ≤ ε ⋅ (2 ⋅ L)
    := multiply_le_left this.1 ‹0 ≤ ε›
  By comparisonV_succ,
      V ε L (n + 1) ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1)
    := by rw [comparisonV_succ]; nlinarith
  By power_successor,
      2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1) = ε ⋅ L ⋅ (3 ^ (n + 1) - 1)
    := by rw [power_successor]; ring
  Then V ε L (n + 1) ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1) ∧
      2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1) = ε ⋅ L ⋅ (3 ^ (n + 1) - 1), as desired
    := ⟨‹V ε L (n + 1) ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ n - 1)›, this⟩

end Paper320

end OAI
