-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

open Arta.Almanac.Reals Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets
open scoped BigOperators


namespace Corpus.LinearAlgebraAndSequences.ComparisonSequences

export Arta.Almanac.Reals (bernoulli)

arta_book

Throughout, let d ∈ ℕ and ε, L ∈ ℝ, and suppose 0 ≤ ε, 0 ≤ L, and ε ≤ 2 / 3 ^ (d + 1).

Definition comparison_sequences
  Define U and V by
    U 0 = L and V 0 = 0,
    U (ℓ + 1) = (1 + ε) ⋅ U ℓ + 3 ⋅ V ℓ and V (ℓ + 1) = ε ⋅ U ℓ + 3 ⋅ V ℓ.

Lemma comparison_bounds
  For all ℓ ≤ d, U ℓ ≤ 2 ⋅ L ∧ V ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1).
Proof
  Let ℓ ∈ ℕ
  We use strong induction on ℓ
  Suppose ℓ ≤ d
  We have U 0 ≤ 2 ⋅ L
    := by rw [U.eq_1]; nlinarith
  We have V 0 ≤ ε ⋅ L ⋅ (3 ^ 0 - 1)
    := by rw [V.eq_1]; nlinarith
  If ℓ = 0, then U ℓ ≤ 2 ⋅ L ∧ V ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1)
    := by rw [‹ℓ = 0›]; exact ⟨‹U 0 ≤ 2 ⋅ L›, ‹V 0 ≤ ε ⋅ L ⋅ (3 ^ 0 - 1)›⟩
  Now suppose ℓ ≥ 1, and the desired result holds for all smaller values of ℓ
    := by inspection
    We have ℓ - 1 + 1 = ℓ
      := by omega
    By the induction hypothesis, U (ℓ - 1) ≤ 2 ⋅ L ∧ V (ℓ - 1) ≤ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)
      := ih (ℓ - 1) (by omega) (by omega)
    We have (3 : ℝ) ^ ℓ = 3 ^ (ℓ - 1) ⋅ 3
      := by rw [← power_successor 3 (ℓ - 1), ‹ℓ - 1 + 1 = ℓ›]
    Then V ℓ = ε ⋅ U (ℓ - 1) + 3 ⋅ V (ℓ - 1)
               := by rw [← ‹ℓ - 1 + 1 = ℓ›] at ⊢; exact V.eq_2 ε L (ℓ - 1)
             ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)
               := by nlinarith [multiply_le_left ‹U (ℓ - 1) ≤ 2 ⋅ L ∧ V (ℓ - 1) ≤ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)›.1 ‹0 ≤ ε›]
             = ε ⋅ L ⋅ (3 ^ ℓ - 1)
               := by rw [‹(3 : ℝ) ^ ℓ = 3 ^ (ℓ - 1) ⋅ 3›]; ring
    We claim that ∀ j ∈ range ℓ, ε ⋅ U j + 3 ⋅ V j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)
      Let j ∈ range ℓ
      We have j < ℓ
        := (member_range ℓ j).mp ‹j ∈ range ℓ›
      By the induction hypothesis, U j ≤ 2 ⋅ L ∧ V j ≤ ε ⋅ L ⋅ (3 ^ j - 1)
        := ih j this (by omega)
      Hence ε ⋅ U j + 3 ⋅ V j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)
        := by nlinarith [multiply_le_left this.1 ‹0 ≤ ε›]
    We have ∀ j ∈ range ℓ, ε ⋅ U j + 3 ⋅ V j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)
      := this
    We claim that ∀ j ∈ range ℓ, U (j + 1) - U j = ε ⋅ U j + 3 ⋅ V j
      Let j ∈ range ℓ
      By the definition of U, U (j + 1) - U j = ε ⋅ U j + 3 ⋅ V j
        := by rw [U.eq_2]; ring
    By telescoping, U ℓ = L + ∑ j ∈ range ℓ, (U (j + 1) - U j)
                         := telescoping U ℓ
                        = L + ∑ j ∈ range ℓ, (ε ⋅ U j + 3 ⋅ V j)
                         := by rw [sum_equal this]
                        ≤ L + ∑ j ∈ range ℓ, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1))
                         := by linarith [sum_monotone ‹∀ j ∈ range ℓ, ε ⋅ U j + 3 ⋅ V j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)›]
                        = L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ range ℓ, (3 ^ j - 1)
                         := by rw [sum_add_distrib, sum_constant, ← mul_sum]; simp only [card_range]; ring
                        = L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)
                         := by rw [sum_subtract, geometric_sum (r := 3) ℓ (by norm_num), sum_constant, card_range]; ring
    By bernoulli, 1 + 2 ⋅ (ℓ : ℝ) ≤ 3 ^ ℓ
      := by rw [← show (1 + 2 : ℝ) = 3 from by norm_num]; nlinarith [Arta.Almanac.Reals.bernoulli (x := 2) ℓ (by norm_num)]
    Hence 0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ ℓ - 1) - ℓ
      := by linarith
    Since ℓ ≤ d, (3 : ℝ) ^ (ℓ + 1) ≤ 3 ^ (d + 1)
      := power_monotone (by norm_num) (by omega)
    We have (3 : ℝ) ^ (ℓ + 1) = 3 ^ ℓ ⋅ 3
      := power_successor 3 ℓ
    We have (0 : ℝ) < 3 ^ (d + 1)
      := by positivity
    Then ε ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ) ≤ (2 / 3 ^ (d + 1)) ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)
                                           := multiply_le_right ‹ε ≤ 2 / 3 ^ (d + 1)› ‹0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ ℓ - 1) - ℓ›
                                         = (3 ^ (ℓ + 1) - 3 - 2 ⋅ ℓ) / 3 ^ (d + 1)
                                           := by rw [‹(3 : ℝ) ^ (ℓ + 1) = 3 ^ ℓ ⋅ 3›]; ring
                                         < 1
                                           := (Arta.Almanac.Reals.div_lt_one _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr (by linarith)
    Hence U ℓ ≤ 2 ⋅ L
      := by nlinarith [this, ‹0 ≤ L›]
    Thus U ℓ ≤ 2 ⋅ L ∧ V ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1), as desired
      := ⟨this, ‹V ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1)›⟩

Throughout, let u, v : ℕ → ℝ, and suppose u 0 ≤ L, v 0 ≤ 0, and
  (for all ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ).

Lemma profiles_le_comparison
  For all ℓ ≤ d, u ℓ ≤ U ℓ ∧ v ℓ ≤ V ℓ.
Proof
  Let ℓ ∈ ℕ
  We use induction on ℓ
  Case zero
    Suppose 0 ≤ d
    Then u 0 ≤ U 0 ∧ v 0 ≤ V 0, as desired
      := ⟨‹u 0 ≤ L›, ‹v 0 ≤ 0›⟩
  Case succ ℓ
    Suppose ℓ + 1 ≤ d
    By the induction hypothesis, u ℓ ≤ U ℓ ∧ v ℓ ≤ V ℓ
      := ‹ℓ ≤ d → u ℓ ≤ U ℓ ∧ v ℓ ≤ V ℓ› (by omega)
    We have ℓ < d
      := by omega
    Then u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ
                     := (‹∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ› ℓ this).1
                   ≤ (1 + ε) ⋅ U ℓ + 3 ⋅ V ℓ
                     := by nlinarith [multiply_le_left ‹u ℓ ≤ U ℓ ∧ v ℓ ≤ V ℓ›.1 ‹0 ≤ ε›]
                   = U (ℓ + 1)
                     := by rw [U.eq_2]
    Then v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ
                           := (‹∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ› ℓ ‹ℓ < d›).2
                   ≤ ε ⋅ U ℓ + 3 ⋅ V ℓ
                           := by nlinarith [multiply_le_left ‹u ℓ ≤ U ℓ ∧ v ℓ ≤ V ℓ›.1 ‹0 ≤ ε›]
                   = V (ℓ + 1)
                           := by rw [V.eq_2]
    Thus u (ℓ + 1) ≤ U (ℓ + 1) ∧ v (ℓ + 1) ≤ V (ℓ + 1), as desired
      := ⟨‹u (ℓ + 1) ≤ U (ℓ + 1)›, this⟩

Corollary profiles_bounded
  Suppose 0 ≤ ε, ε ≤ 2 / 3 ^ (d + 1), v 0 ≤ 0, and
    for all ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ.
  Then for all ℓ ≤ d, u ℓ ≤ 2 ⋅ L.
Proof
  Let ℓ ≤ d
  By profiles_le_comparison, u ℓ ≤ U ℓ
    := (profiles_le_comparison (d := d) (ε := ε) (L := L) (u := u) (v := v)
        ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› ‹u 0 ≤ L› ‹v 0 ≤ 0›
        ‹∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ› ℓ ‹ℓ ≤ d›).1
  By comparison_bounds, U ℓ ≤ 2 ⋅ L
    := (comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› ℓ ‹ℓ ≤ d›).1
  Hence u ℓ ≤ 2 ⋅ L, as desired
    := by linarith

end Corpus.LinearAlgebraAndSequences.ComparisonSequences
