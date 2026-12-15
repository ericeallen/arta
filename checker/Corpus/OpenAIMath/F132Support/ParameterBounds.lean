-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.ScalarBounds
import ArtaReader

namespace OAI

arta_book


namespace Paper320

open Arta.Almanac.Reals

Lemma parameter_ge_eighty_one
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then 81 ≤ M.
Proof
  We have 9^2 ≤ 9^(d+1)
    := Arta.Almanac.Naturals.power_monotone (by norm_num) (by omega)
  Then 81 ≤ M, as desired
    := by omega

Lemma ceil_sqrt_max_le_two_sqrt
  Let M ∈ ℕ.
  Suppose 81 ≤ M.
  Then max (Nat.ceil (Real.sqrt M)) 16 ≤ 2 ⋅ Real.sqrt M.
Proof
  We have (81 : ℝ) ≤ M
    := (natural_cast_le 81 M).mpr ‹81 ≤ M›
  We have 0 ≤ (M : ℝ)
    := natural_nonnegative M
  We have 9 ≤ Real.sqrt M
    := (le_sqrt_iff (by norm_num) this).mpr (by linarith)
  We have Nat.ceil (Real.sqrt M) < Real.sqrt M + 1
    := ceiling_lt_add_one (by positivity)
  We have Nat.ceil (Real.sqrt M) ≤ 2⋅Real.sqrt M
    := by linarith
  We have 16 ≤ 2⋅Real.sqrt M
    := by linarith
  Then max (Nat.ceil (Real.sqrt M)) 16 ≤ 2 ⋅ Real.sqrt M, as desired
    := by
      rw [natural_cast_maximum]
      exact (maximum_le _ _ _).mpr ⟨‹Nat.ceil (Real.sqrt M) ≤ 2⋅Real.sqrt M›,
        ‹16 ≤ 2⋅Real.sqrt M›⟩

Lemma parameter_sqrt_lower
  Let d, M ∈ ℕ.
  Suppose 9 ^ (d + 1) ≤ M.
  Then 3 ^ (d + 1) ≤ Real.sqrt M.
Proof
  We have ((9^(d+1) : ℕ) : ℝ) ≤ M
    := (natural_cast_le _ _).mpr ‹9^(d+1) ≤ M›
  We have ((9 : ℕ) : ℝ) = 9
    := by norm_num
  Because ((9^(d+1) : ℕ) : ℝ) ≤ M, (9 : ℝ)^(d+1) ≤ M
    := by
      simp only [natural_cast_power, this] at *
      assumption
  We have ((3 : ℝ) ^ (d + 1)) ^ 2 = 9 ^ (d + 1)
    := by rw [← power_iterate, show (d+1)⋅2=2⋅(d+1) from by omega, power_iterate]; norm_num
  Then 3 ^ (d + 1) ≤ Real.sqrt M, as desired
    := (le_sqrt_iff (by positivity) (by positivity)).mpr (by linarith)

Lemma parameter_epsilon_budget
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
Proof
  By Corpus.OpenAIMath.F132.epsilon_choice,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤
        2 / Real.sqrt M ∧
      2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1)
    := Corpus.OpenAIMath.F132.epsilon_choice ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  Hence ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤ 2 / (3 : ℝ) ^ (d + 1)
    := by linarith [this.1, this.2]
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2, as desired
    := (le_divide_iff _ _ (by positivity)).mp this

Lemma parameter_epsilon_le
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤ 2 / 3 ^ (d + 1).
Proof
  By parameter_epsilon_budget,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2
    := parameter_epsilon_budget ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤ 2 / 3 ^ (d + 1), as desired
    := (le_divide_iff _ _ (by positivity)).mpr this

Lemma parameter_epsilon_sqrt
  Let d, M ∈ ℕ.
  Suppose 1 ≤ d.
  Suppose 9 ^ (d + 1) ≤ M.
  Then ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤
        2 / Real.sqrt M ∧
        2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1).
Proof
  By Corpus.OpenAIMath.F132.epsilon_choice,
      ((max (Nat.ceil (Real.sqrt M)) 16 : ℕ) : ℝ) / M ≤
        2 / Real.sqrt M ∧
      2 / Real.sqrt M ≤ 2 / 3 ^ (d + 1), as desired
    := Corpus.OpenAIMath.F132.epsilon_choice ‹1 ≤ d› ‹9 ^ (d + 1) ≤ M›

end Paper320

end OAI
