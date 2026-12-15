-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Basic

import ArtaReader.Almanac.Limits
import ArtaReader
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

open Arta.Almanac.Sets

arta_book


noncomputable section
open Filter
open scoped Topology

namespace Paper320

open Arta.Almanac.Reals Arta.Almanac.Limits

@[junk_condition]
Lemma sensitivity_power_nonzero
  Let I be a set.
  Let f : (I → Bool) → Bool and q ∈ ℕ.
  Suppose Fintype I.
  Suppose ∃ x y, f x ≠ f y.
  Then (sensitivity f : ℝ)^q ≠ 0.
Proof
  By sensitivity_pos_of_nonconstant, 0 < sensitivity f
    := sensitivity_pos_of_nonconstant (f := f) ‹∃ x y, f x ≠ f y›
  We have (0 : ℝ) < sensitivity f
    := natural_positive this
  By power_positive, 0 < (sensitivity f : ℝ)^q
    := power_positive (n := q) this
  By positive_nonzero, (sensitivity f : ℝ)^q ≠ 0, as desired
    := positive_nonzero this

Lemma seed_ratio_identity
  Let d ∈ ℕ.
  Let L, M, k ∈ ℝ.
  Suppose L ≠ 0.
  Suppose M ≠ 0.
  Then (M ^ 2 ⋅ k ^ d) / (2 ⋅ L ⋅ M ^ (d + 1)) ^ 2 =
        (k / M ^ 2) ^ d / (4 ⋅ L ^ 2).
Proof
  We have (M ^ 2) ^ d = (M ^ d) ^ 2
    := by rw [← power_iterate, ← power_iterate, show 2⋅d=d⋅2 from by omega]
  Then (M ^ 2 ⋅ k ^ d) / (2 ⋅ L ⋅ M ^ (d + 1)) ^ 2 =
      (k / M ^ 2) ^ d / (4 ⋅ L ^ 2), as desired
    := by
      rw [divide_power (y := M^2) k d (by positivity), this, power_successor,
        divide_divide (b := (M^d)^2) (c := 4⋅L^2) _ (by positivity) (by positivity)]
      exact (divide_equal _ _ (by positivity) (by positivity)).mpr (by ring)

Lemma seed_ratio_lower
  Let d ∈ ℕ.
  Let M ∈ ℝ.
  Suppose 0 < M.
  Then (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
        (M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d) /
          (2 ⋅ (d + 2) ⋅ M ^ (d + 1)) ^ 2.
Proof
  We have (M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d) / (2 ⋅ ((d : ℝ) + 2) ⋅ M ^ (d + 1)) ^ 2 =
      ((2 ⋅ M ^ 2 + 1) / M ^ 2) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2)
    := seed_ratio_identity (d := d) (L := d+2) (M := M) (k := 2⋅M^2+1) (by positivity) (by positivity)
  We have 0 < M ^ 2
    := power_positive (n := 2) ‹0 < M›
  We have 2 ≤ (2 ⋅ M ^ 2 + 1) / M ^ 2
    := (le_divide_iff _ _ this).mpr (by linarith)
  Hence 2 ^ d ≤ ((2 ⋅ M ^ 2 + 1) / M ^ 2) ^ d
    := power_le_power (n := d) (by norm_num) this
  Because (M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d) / (2 ⋅ ((d : ℝ) + 2) ⋅ M ^ (d + 1)) ^ 2 = ((2 ⋅ M ^ 2 + 1) / M ^ 2) ^ d / (4 ⋅
      ((d : ℝ) + 2) ^ 2), (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
      (M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d) / (2 ⋅ ((d : ℝ) + 2) ⋅ M ^ (d + 1)) ^ 2, as desired
    := by rw [‹(M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d) / (2 ⋅ ((d : ℝ) + 2) ⋅ M ^ (d + 1)) ^ 2 = ((2 ⋅ M ^ 2 + 1) / M ^ 2) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2)›]; exact divide_monotone_numerator this (by positivity)

Lemma ratio_of_bounds
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool.
  Let s, b ∈ ℝ.
  Suppose 0 < (sensitivity f : ℝ).
  Suppose (sensitivity f : ℝ) ≤ s.
  Suppose b ≤ (blockSensitivityAt f (fun _ ↦ false) : ℝ).
  Suppose 0 ≤ b.
  Then b / s ^ 2 ≤ (blockSensitivity f : ℝ) / (sensitivity f : ℝ) ^ 2.
Proof
  We have 0 < s
    := by linarith
  We have 0 < (sensitivity f : ℝ) ^ 2
    := power_positive (n := 2) ‹0 < (sensitivity f : ℝ)›
  We have (sensitivity f) ^ 2 ≤ s ^ 2
    := power_le_power (n := 2) (by positivity) ‹(sensitivity f : ℝ) ≤ s›
  By divide_nonnegative, 0 ≤ b / s ^ 2
    := divide_nonnegative ‹0 ≤ b› (by positivity)
  We have b / s ^ 2 ⋅ (sensitivity f) ^ 2 ≤ b / s ^ 2 ⋅ s ^ 2
    := multiply_le_left ‹(sensitivity f : ℝ) ^ 2 ≤ s ^ 2› this
  We have b / s ^ 2 ⋅ s ^ 2 = b
    := divide_multiply_cancel b (by positivity)
  We have (blockSensitivityAt f (fun _ ↦ false) : ℝ) ≤ blockSensitivity f
    := by rw [natural_cast_le]; exact blockSensitivityAt_le_blockSensitivity f (fun _ ↦ false)
  Then b / s ^ 2 ≤ (blockSensitivity f : ℝ) / (sensitivity f : ℝ) ^ 2, as desired
    := (le_divide_iff _ _ ‹(0 : ℝ) < (sensitivity f : ℝ) ^ 2›).mpr (by linarith)

Lemma quantitative_ratio_of_bounds
  Let I be a set.
  Suppose Fintype I.
  Let f : (I → Bool) → Bool.
  Let d, M ∈ ℕ.
  Suppose 0 < M.
  Suppose ∃ x y, f x ≠ f y.
  Suppose sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1).
  Suppose M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false).
  Then (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
        (blockSensitivity f : ℝ) / (sensitivity f : ℝ) ^ 2.
Proof
  By sensitivity_pos_of_nonconstant, 0 < sensitivity f
    := sensitivity_pos_of_nonconstant (f := f) ‹∃ x y, f x ≠ f y›
  We have (0 : ℝ) < sensitivity f
    := natural_positive this
  We have (sensitivity f : ℝ) ≤ ((2 ⋅ (d+2) ⋅ M^(d+1) : ℕ) : ℝ)
    := (natural_cast_le _ _).mpr ‹sensitivity f ≤ 2 ⋅ (d + 2) ⋅ M ^ (d + 1)›
  We have (sensitivity f : ℝ) ≤ 2 ⋅ ((d : ℝ)+2) ⋅ M^(d+1)
    := by simp only [natural_cast_product, natural_cast_power, natural_cast_sum] at this; exact this
  We have ((M^2 ⋅ (2⋅M^2+1)^d : ℕ) : ℝ) ≤ (blockSensitivityAt f (fun _ ↦ false) : ℝ)
    := (natural_cast_le _ _).mpr ‹M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d ≤ blockSensitivityAt f (fun _ ↦ false)›
  We have M^2 ⋅ (2⋅(M : ℝ)^2+1)^d ≤ blockSensitivityAt f (fun _ ↦ false)
    := by simp only [natural_cast_product, natural_cast_power, natural_cast_sum, natural_cast_one] at this; exact this
  We have (M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ d : ℝ) / (2 ⋅ ((d : ℝ) + 2) ⋅ (M : ℝ) ^ (d + 1)) ^ 2 ≤
      blockSensitivity f / (sensitivity f : ℝ) ^ 2
    := ratio_of_bounds (f := f) (s := 2 ⋅ (d+2) ⋅ (M : ℝ)^(d+1)) (b := M^2 ⋅ (2⋅(M : ℝ)^2+1)^d)
      ‹(0 : ℝ) < sensitivity f› ‹(sensitivity f : ℝ) ≤ 2 ⋅ ((d : ℝ)+2) ⋅ (M : ℝ)^(d+1)› this (by positivity)
  By natural_positive, (0 : ℝ) < M
    := natural_positive ‹0 < M›
  By seed_ratio_lower, (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2) ≤
      (blockSensitivity f : ℝ) / (sensitivity f) ^ 2, as desired
    := by linarith [seed_ratio_lower (d := d) this]

Lemma depth_nine_ratio
  (2 : ℝ) ^ 9 / (4 ⋅ ((9 : ℝ) + 2) ^ 2) = 128 / 121.
Proof
  Because (2 : ℝ) ^ 9 = 512 ∧ 4 ⋅ ((9 : ℝ) + 2) ^ 2 = 484,
      (2 : ℝ) ^ 9 / (4 ⋅ ((9 : ℝ) + 2) ^ 2) = 128 / 121, as desired
    := by
      rw [‹(2 : ℝ) ^ 9 = 512 ∧ 4 ⋅ ((9 : ℝ) + 2) ^ 2 = 484›.1,
        ‹(2 : ℝ) ^ 9 = 512 ∧ 4 ⋅ ((9 : ℝ) + 2) ^ 2 = 484›.2]
      norm_num

Lemma depth_nine_ratio_gt_one
  (1 : ℝ) < 128 / 121.
Proof
  Because (121 : ℝ) < 128 ∧ (0 : ℝ) < 121,
      (1 : ℝ) < 128 / 121, as desired using lt_divide_iff
    := (lt_divide_iff 1 128 ‹(121 : ℝ) < 128 ∧ (0 : ℝ) < 121›.2).mpr
      (by rw [one_multiply]; exact ‹(121 : ℝ) < 128 ∧ (0 : ℝ) < 121›.1)

Lemma depth_nine_seed_ratio
  Let M ∈ ℝ.
  Suppose 0 < M.
  Then (128 : ℝ) / 121 ≤ M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9 / (22 ⋅ M ^ 10) ^ 2.
Proof
  By seed_ratio_lower, (2 : ℝ) ^ 9 / (4 ⋅ ((9 : ℝ) + 2) ^ 2) ≤
      M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9 / (2 ⋅ ((9 : ℝ) + 2) ⋅ M ^ (9 + 1)) ^ 2
    := seed_ratio_lower (d := 9) ‹0 < M›
  Then (128 : ℝ) / 121 ≤ M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9 / (22 ⋅ M ^ 10) ^ 2, as desired
    := by rw [depth_nine_ratio, show 2 ⋅ ((9 : ℝ)+2) = 22 from by norm_num] at this; exact this

Lemma depth_nine_seed_gap
  Let M ∈ ℕ.
  Suppose 0 < M.
  Then 1 < 22 ⋅ M ^ 10 ∧ (22 ⋅ M ^ 10) ^ 2 < M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9.
Proof
  By Arta.Almanac.Naturals.power_positive, 0 < M ^ 10
    := Arta.Almanac.Naturals.power_positive (n := 10) ‹0 < M›
  We have 1 < 22 ⋅ M ^ 10
    := by omega
  By Arta.Almanac.Naturals.power_positive, 0 < M ^ 20
    := Arta.Almanac.Naturals.power_positive (n := 20) ‹0 < M›
  We have (22 ⋅ M ^ 10) ^ 2 = 484 ⋅ M ^ 20
    := by ring
  We have 484 ⋅ M ^ 20 < 512 ⋅ M ^ 20
    := by omega
  We have 512 ⋅ M ^ 20 = M ^ 2 ⋅ (2 ⋅ M ^ 2) ^ 9
    := by ring
  Because ((22 ⋅ M ^ 10) ^ 2 = 484 ⋅ M ^ 20) ∧ (484 ⋅ M ^ 20 < 512 ⋅ M ^ 20) ∧ (512 ⋅ M ^ 20 = M ^ 2 ⋅ (2 ⋅ M ^ 2) ^ 9),
      (22 ⋅ M^10)^2 < M^2 ⋅ (2⋅M^2)^9
    := by rw [(‹((22 ⋅ M ^ 10) ^ 2 = 484 ⋅ M ^ 20) ∧ (484 ⋅ M ^ 20 < 512 ⋅ M ^ 20) ∧ (512 ⋅ M ^ 20 = M ^ 2 ⋅ (2 ⋅ M ^ 2) ^ 9)›).1, ← (‹((22 ⋅ M ^ 10) ^ 2 = 484 ⋅ M ^ 20) ∧ (484 ⋅ M ^ 20 < 512 ⋅ M ^ 20) ∧ (512 ⋅ M ^ 20 = M ^ 2 ⋅ (2 ⋅ M ^ 2) ^ 9)›).2.2]; exact (‹((22 ⋅ M ^ 10) ^ 2 = 484 ⋅ M ^ 20) ∧ (484 ⋅ M ^ 20 < 512 ⋅ M ^ 20) ∧ (512 ⋅ M ^ 20 = M ^ 2 ⋅ (2 ⋅ M ^ 2) ^ 9)›).2.1
  We have (2 ⋅ M ^ 2) ^ 9 ≤ (2 ⋅ M ^ 2 + 1) ^ 9
    := Arta.Almanac.Naturals.power_le_base (n := 9) (by omega)
  We have M^2 ⋅ (2⋅M^2)^9 ≤ M^2 ⋅ (2⋅M^2+1)^9
    := Nat.mul_le_mul_left (M^2) this
  Then 1 < 22 ⋅ M ^ 10 ∧ (22 ⋅ M ^ 10) ^ 2 < M ^ 2 ⋅ (2 ⋅ M ^ 2 + 1) ^ 9, as desired
    := ⟨‹1 < 22⋅M^10›, Nat.lt_of_lt_of_le ‹(22⋅M^10)^2 < M^2⋅(2⋅M^2)^9› this⟩

Lemma quantitative_ratio_tendsto
  (fun d : ℕ ↦ (2 : ℝ) ^ d / (4 ⋅ ((d : ℝ) + 2) ^ 2)) tends to infinity.
Proof
  By polynomial_over_exponential, (fun d : ℕ ↦ d^2 / (2 : ℝ)^d) converges to 0
    := polynomial_over_exponential (a := 2) 2 (by norm_num)
  By shift_limit, (fun d : ℕ ↦ ((d+2 : ℕ) : ℝ)^2 / (2 : ℝ)^(d+2)) converges to 0
    := shift_limit 2 this
  By multiply_limit, (fun d : ℕ ↦ 16 ⋅ (((d+2 : ℕ) : ℝ)^2 / (2 : ℝ)^(d+2))) converges to 0
    := by rw [show (0 : ℝ) = 16⋅0 from by ring]; exact multiply_limit 16 this
  We claim that (fun d : ℕ ↦ 16 ⋅ (((d+2 : ℕ) : ℝ)^2 / (2 : ℝ)^(d+2))) =
      (fun d : ℕ ↦ 4 ⋅ (d+2)^2 / (2 : ℝ)^d)
    By extensionality, it suffices to show that ∀ d : ℕ,
        16 ⋅ (((d+2 : ℕ) : ℝ)^2 / 2^(d+2)) = 4 ⋅ (d+2)^2 / (2 : ℝ)^d
    Let d ∈ ℕ
    Then 16 ⋅ (((d+2 : ℕ) : ℝ)^2 / 2^(d+2)) = 4 ⋅ (d+2)^2 / (2 : ℝ)^d, as desired
      := by rw [natural_cast_sum, power_sum]; ring
  We have (fun d : ℕ ↦ 4 ⋅ (d+2)^2 / (2 : ℝ)^d) converges to 0
    := by rw [← this]; assumption
  We claim that ∀ d : ℕ, 0 < 4 ⋅ (d+2)^2 / (2 : ℝ)^d
    Let d ∈ ℕ
    We have (0 : ℝ) ≤ d
      := natural_nonnegative d
    By positive_sum, 0 < (d : ℝ)+2
      := positive_sum this (by norm_num)
    By power_positive, 0 < ((d : ℝ)+2)^2
      := power_positive (n := 2) this
    By multiply_positive, 0 < 4⋅((d : ℝ)+2)^2
      := multiply_positive (by norm_num) this
    By power_positive, (0 : ℝ) < 2^d
      := power_positive (n := d) (by norm_num)
    By divide_positive, 0 < 4 ⋅ (d+2)^2 / (2 : ℝ)^d, as desired
      := divide_positive ‹0 < 4⋅((d : ℝ)+2)^2› this
  By reciprocal_diverges, (fun d : ℕ ↦ 1 / (4 ⋅ (d+2)^2 / (2 : ℝ)^d)) tends to infinity
    := reciprocal_diverges ‹(fun d : ℕ ↦ 4 ⋅ (d+2)^2 / (2 : ℝ)^d) converges to 0› this
  We claim that (fun d : ℕ ↦ 1 / (4 ⋅ (d+2)^2 / (2 : ℝ)^d)) =
      (fun d : ℕ ↦ (2 : ℝ)^d / (4 ⋅ (d+2)^2))
    By extensionality, it suffices to show that ∀ d : ℕ,
        1 / (4 ⋅ (d+2)^2 / (2 : ℝ)^d) = (2 : ℝ)^d / (4 ⋅ (d+2)^2)
    Let d ∈ ℕ
    We have (0 : ℝ) ≤ d
      := natural_nonnegative d
    By positive_sum, 0 < (d : ℝ)+2
      := positive_sum this (by norm_num)
    By power_positive, 0 < ((d : ℝ)+2)^2
      := power_positive (n := 2) this
    By multiply_positive, 0 < 4⋅((d : ℝ)+2)^2
      := multiply_positive (by norm_num) this
    By power_positive, (0 : ℝ) < 2^d
      := power_positive (n := d) (by norm_num)
    By positive_nonzero, 4⋅((d : ℝ)+2)^2 ≠ 0
      := positive_nonzero ‹0 < 4⋅((d : ℝ)+2)^2›
    By positive_nonzero, (2 : ℝ)^d ≠ 0
      := positive_nonzero ‹(0 : ℝ) < 2^d›
    By reciprocal_ratio, 1 / (4 ⋅ (d+2)^2 / (2 : ℝ)^d) = (2 : ℝ)^d / (4 ⋅ (d+2)^2), as desired
      := reciprocal_ratio ‹4⋅((d : ℝ)+2)^2 ≠ 0› this
  Then (fun d : ℕ ↦ (2 : ℝ)^d / (4 ⋅ ((d : ℝ)+2)^2)) tends to infinity, as desired
    := by rw [← this]; assumption

end Paper320

end

end OAI
