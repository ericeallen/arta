-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.ProfileArithmetic
import Corpus.OpenAIMath.F132Support.ComparisonSequences

import ArtaReader

namespace OAI

arta_book

noncomputable section

namespace Paper320

open Arta.Almanac.Reals

Lemma quantitative_profile_bounds
  Let d, L, M, r ∈ ℕ.
  Suppose 0 < M.
  Suppose ((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2.
  Let S, J : ℕ → Bool → ℕ.
  Suppose S 0 false ≤ L.
  Suppose S 0 true ≤ L ⋅ M.
  Suppose J 0 false = 0.
  Suppose J 0 true = 0.
  Suppose ∀ n < d, S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true.
  Suppose ∀ n < d, S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true.
  Suppose ∀ n < d, J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true.
  Suppose ∀ n < d, J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true.
  Then ∀ n ≤ d, S n false ≤ 2 ⋅ L ⋅ M ^ n ∧ S n true ≤ 2 ⋅ L ⋅ M ^ (n + 1).
Proof
  Let ε : ℝ = ((max r 16 : ℕ) : ℝ) / M
  Let u : ℕ → ℝ = fun n ↦ normalizedMax M n (S n false) (S n true)
  Let v : ℕ → ℝ = fun n ↦ normalizedMax M n (J n false) (J n true)
  By natural_positive, (0 : ℝ) < M
    := natural_positive ‹0 < M›
  By divide_nonnegative, 0 ≤ ε
    := divide_nonnegative (by positivity) ‹(0 : ℝ) < M›
  By natural_cast_maximum and le_maximum_left, (r : ℝ) ≤ max r 16
    := by rw [natural_cast_maximum]; exact le_maximum_left _ _
  By natural_cast_maximum and le_maximum_right, (16 : ℝ) ≤ max r 16
    := by rw [natural_cast_maximum]; exact le_maximum_right _ _
  By divide_monotone_numerator, (r : ℝ) / M ≤ ε
    := divide_monotone_numerator ‹(r : ℝ) ≤ max r 16› (by linarith)
  By divide_monotone_numerator, (16 : ℝ) / M ≤ ε
    := divide_monotone_numerator ‹(16 : ℝ) ≤ max r 16› (by linarith)
  We have (S 0 false : ℝ) ≤ L
    := (natural_cast_le _ _).mpr ‹S 0 false ≤ L›
  We have (S 0 true : ℝ) ≤ (L : ℝ) ⋅ M
    := by rw [← natural_cast_product]; exact (natural_cast_le _ _).mpr ‹S 0 true ≤ L ⋅ M›
  We have S 0 false ≤ (L : ℝ) ⋅ M ^ 0
    := by nlinarith
  We have L ⋅ M ^ (0 + 1) = (L : ℝ) ⋅ M
    := by ring
  We have S 0 true ≤ L ⋅ (M : ℝ) ^ (0 + 1)
    := by linarith
  By normalizedMax_le, u 0 ≤ L
    := normalizedMax_le (M := M) (s₀ := (S 0 false)) (s₁ := (S 0 true)) (u := L) (n := 0) ‹(0 : ℝ) < M› ‹(S 0 false : ℝ) ≤ L ⋅ M ^ 0› ‹S 0 true ≤ L ⋅ (M : ℝ) ^ (0 + 1)›
  We have (J 0 false : ℝ) = 0
    := by rw [‹J 0 false = 0›, natural_cast_zero]
  We have (J 0 true : ℝ) = 0
    := by rw [‹J 0 true = 0›, natural_cast_zero]
  We have J 0 false ≤ (0 : ℝ) ⋅ M ^ 0
    := by nlinarith
  We have J 0 true ≤ (0 : ℝ) ⋅ M ^ (0 + 1)
    := by nlinarith
  By normalizedMax_le, v 0 ≤ 0
    := normalizedMax_le (M := M) (s₀ := (J 0 false)) (s₁ := (J 0 true)) (u := 0) (n := 0) ‹(0 : ℝ) < M› ‹(J 0 false : ℝ) ≤ 0 ⋅ M ^ 0› this
  We claim that ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n ∧ v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n
    Let n < d
    We have (S (n + 1) false : ℝ) ≤ ((16 ⋅ S n false + S n true + 3 ⋅ J n true : ℕ) : ℝ)
      := by rw [natural_cast_le]; exact ‹∀ n < d, S (n + 1) false ≤ 16 ⋅ S n false + S n true + 3 ⋅ J n true› n ‹n < d›
    We have ((16 ⋅ S n false + S n true + 3 ⋅ J n true : ℕ) : ℝ) = 16 ⋅ (S n false : ℝ) + S n true + 3 ⋅ J n true
      := by simp only [natural_cast_sum, natural_cast_product]; norm_num
    Hence (S (n + 1) false : ℝ) ≤ 16 ⋅ (S n false : ℝ) + S n true + 3 ⋅ J n true
      := by linarith
    We have S (n + 1) true ≤ (M : ℝ) ^ 2 ⋅ S n false + r ⋅ S n true
      := by rw [← natural_cast_power, ← natural_cast_product, ← natural_cast_product, ← natural_cast_sum, natural_cast_le]; exact ‹∀ n < d, S (n + 1) true ≤ M ^ 2 ⋅ S n false + r ⋅ S n true› n ‹n < d›
    We have (J (n + 1) false : ℝ) ≤ ((16 ⋅ S n false + 3 ⋅ J n true : ℕ) : ℝ)
      := by rw [natural_cast_le]; exact ‹∀ n < d, J (n + 1) false ≤ 16 ⋅ S n false + 3 ⋅ J n true› n ‹n < d›
    We have ((16 ⋅ S n false + 3 ⋅ J n true : ℕ) : ℝ) = 16 ⋅ (S n false : ℝ) + 3 ⋅ J n true
      := by simp only [natural_cast_sum, natural_cast_product]; norm_num
    Hence (J (n + 1) false : ℝ) ≤ 16 ⋅ (S n false : ℝ) + 3 ⋅ J n true
      := by linarith
    We have J (n + 1) true ≤ (M : ℝ) ^ 2 ⋅ J n false + r ⋅ S n true
      := by rw [← natural_cast_power, ← natural_cast_product, ← natural_cast_product, ← natural_cast_sum, natural_cast_le]; exact ‹∀ n < d, J (n + 1) true ≤ M ^ 2 ⋅ J n false + r ⋅ S n true› n ‹n < d›
    By normalized_profiles_step,
        u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n ∧ v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n, as desired
      := normalized_profiles_step (M := M) (r := r) (ε := ε) (n := n) ‹(0 : ℝ) < M› (by positivity) ‹r / M ≤ ε› ‹16 / M ≤ ε› (s₀ := (S n false)) (s₁ := (S n true)) (j₀ := (J n false)) (j₁ := (J n true)) (s₀' := (S (n + 1) false)) (s₁' := (S (n + 1) true)) (j₀' := (J (n + 1) false)) (j₁' := (J (n + 1) true)) (by positivity) (by positivity) ‹S (n + 1) false ≤ 16 ⋅ (S n false : ℝ) + S n true + 3 ⋅ J n true› ‹S (n + 1) true ≤ (M : ℝ) ^ 2 ⋅ S n false + r ⋅ S n true› ‹(J (n + 1) false : ℝ) ≤ 16 ⋅ S n false + 3 ⋅ J n true› ‹J (n + 1) true ≤ (M : ℝ) ^ 2 ⋅ J n false + r ⋅ S n true›
  We have ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n ∧ v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n, and call this recurrences
    := this
  We claim that ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n
    Let n < d
    By recurrences, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n, as desired
      := (recurrences n ‹n < d›).1
  We claim that ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n
    Let n < d
    By recurrences, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n, as desired
      := (recurrences n ‹n < d›).2
  By profiles_le_comparison, ∀ n ≤ d, u n ≤ U ε L n ∧ v n ≤ V ε L n
    := profiles_le_comparison (d := d) (u := u) (v := v) (ε := ε) (L := L) ‹0 ≤ ε› ‹u 0 ≤ L› ‹v 0 ≤ 0› ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n›
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹((max r 16 : ℕ) : ℝ) / M ⋅ 3 ^ (d + 1) ≤ 2›
  Let n ≤ d
  Because ∀ n ≤ d, u n ≤ U ε L n ∧ v n ≤ V ε L n, u n ≤ U ε L n
    := (‹∀ n ≤ d, u n ≤ U ε L n ∧ v n ≤ V ε L n› n ‹n ≤ d›).1
  By comparison_bounds, U ε L n ≤ 2 ⋅ L
    := (comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› (by positivity) ‹ε ≤ 2 / 3 ^ (d + 1)› n ‹n ≤ d›).1
  Hence u n ≤ 2 ⋅ L
    := by linarith
  By le_normalizedMax_zero, S n false ≤ u n ⋅ M ^ n
    := le_normalizedMax_zero (M := M) (s₀ := (S n false)) (s₁ := (S n true)) (n := n) ‹(0 : ℝ) < M›
  By multiply_le_right, u n ⋅ M ^ n ≤ 2 ⋅ L ⋅ M ^ n
    := multiply_le_right ‹u n ≤ 2 ⋅ L› (by positivity)
  Hence (S n false : ℝ) ≤ 2 ⋅ (L : ℝ) ⋅ M ^ n
    := by linarith
  By le_normalizedMax_one, S n true ≤ u n ⋅ M ^ (n + 1)
    := le_normalizedMax_one (M := M) (s₀ := (S n false)) (s₁ := (S n true)) (n := n) ‹(0 : ℝ) < M›
  By multiply_le_right, u n ⋅ M ^ (n + 1) ≤ 2 ⋅ L ⋅ M ^ (n + 1)
    := multiply_le_right ‹u n ≤ 2 ⋅ L› (by positivity)
  Hence (S n true : ℝ) ≤ 2 ⋅ (L : ℝ) ⋅ M ^ (n + 1)
    := by linarith
  We have ((2 ⋅ L ⋅ M ^ n : ℕ) : ℝ) = 2 ⋅ (L : ℝ) ⋅ M ^ n
    := by simp only [natural_cast_product, natural_cast_power]; norm_num
  Hence (S n false : ℝ) ≤ ((2 ⋅ L ⋅ M ^ n : ℕ) : ℝ)
    := by linarith only [‹S n false ≤ 2 ⋅ L ⋅ (M : ℝ) ^ n›, ‹((2 ⋅ L ⋅ M ^ n : ℕ) : ℝ) = 2 ⋅ L ⋅ M ^ n›]
  By natural_cast_le, S n false ≤ 2 ⋅ L ⋅ M ^ n
    := (natural_cast_le _ _).mp this
  We have ((2 ⋅ L ⋅ M ^ (n + 1) : ℕ) : ℝ) = 2 ⋅ (L : ℝ) ⋅ M ^ (n + 1)
    := by simp only [natural_cast_product, natural_cast_power]; norm_num
  Hence (S n true : ℝ) ≤ ((2 ⋅ L ⋅ M ^ (n + 1) : ℕ) : ℝ)
    := by linarith only [‹S n true ≤ 2 ⋅ L ⋅ (M : ℝ) ^ (n + 1)›, ‹((2 ⋅ L ⋅ M ^ (n + 1) : ℕ) : ℝ) = 2 ⋅ L ⋅ M ^ (n + 1)›]
  By natural_cast_le, S n true ≤ 2 ⋅ L ⋅ M ^ (n + 1)
    := (natural_cast_le _ _).mp this
  Then S n false ≤ 2 ⋅ L ⋅ M ^ n ∧ S n true ≤ 2 ⋅ L ⋅ M ^ (n + 1), as desired
    := ⟨‹S n false ≤ 2 ⋅ L ⋅ M ^ n›, this⟩

end Paper320

end

end OAI
