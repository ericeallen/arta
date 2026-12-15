-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.FiniteSums
import ArtaReader
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

arta_book

noncomputable section
open scoped BigOperators

namespace Paper320

open Arta.Almanac.Reals Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets

section

Throughout, let ε, L ∈ ℝ.

Definition comparison_sequences
  Define U and V by
    U 0 = L and V 0 = 0,
    U (ℓ + 1) = (1 + ε) ⋅ U ℓ + 3 ⋅ V ℓ and V (ℓ + 1) = ε ⋅ U ℓ + 3 ⋅ V ℓ.


end

Lemma comparisonU_zero
  Let ε, L ∈ ℝ.
  Then U ε L 0 = L.
Proof
  By the definition of U, U ε L 0 = L, as desired
    := rfl

Lemma comparisonV_zero
  Let ε, L ∈ ℝ.
  Then V ε L 0 = 0.
Proof
  By the definition of V, V ε L 0 = 0, as desired
    := rfl

Lemma comparisonU_succ
  Let ε, L ∈ ℝ.
  Let n ∈ ℕ.
  Then U ε L (n + 1) = (1 + ε) ⋅ U ε L n + 3 ⋅ V ε L n.
Proof
  By the definition of U, U ε L (n + 1) = (1 + ε) ⋅ U ε L n + 3 ⋅ V ε L n, as desired
    := U.eq_2 ε L n

Lemma comparisonV_succ
  Let ε, L ∈ ℝ.
  Let n ∈ ℕ.
  Then V ε L (n + 1) = ε ⋅ U ε L n + 3 ⋅ V ε L n.
Proof
  By the definition of V, V ε L (n + 1) = ε ⋅ U ε L n + 3 ⋅ V ε L n, as desired
    := V.eq_2 ε L n

Lemma comparison_nonneg
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Let n ∈ ℕ.
  Then 0 ≤ U ε L n ∧ 0 ≤ V ε L n.
Proof
  We use induction on n
  Case zero
    We have 0 ≤ U ε L 0
      := ‹0 ≤ L›
    By comparisonV_zero, V ε L 0 = 0
      := comparisonV_zero ε L
    Hence 0 ≤ V ε L 0
      := by linarith
    Then 0 ≤ U ε L 0 ∧ 0 ≤ V ε L 0, as desired
      := ⟨‹0 ≤ U ε L 0›, this⟩
  Case succ n
    By the induction hypothesis, 0 ≤ U ε L n ∧ 0 ≤ V ε L n
      := ‹0 ≤ U ε L n ∧ 0 ≤ V ε L n›
    By multiply_nonnegative, 0 ≤ ε ⋅ U ε L n
      := multiply_nonnegative ‹0 ≤ ε› this.1
    By comparisonU_succ, U ε L (n + 1) = (1 + ε) ⋅ U ε L n + 3 ⋅ V ε L n
      := comparisonU_succ ε L n
    Hence 0 ≤ U ε L (n + 1)
      := by nlinarith
    By comparisonV_succ, V ε L (n + 1) = ε ⋅ U ε L n + 3 ⋅ V ε L n
      := comparisonV_succ ε L n
    Hence 0 ≤ V ε L (n + 1)
      := by nlinarith
    Then 0 ≤ U ε L (n + 1) ∧ 0 ≤ V ε L (n + 1), as desired
      := ⟨‹0 ≤ U ε L (n + 1)›, this⟩

Lemma profiles_le_comparison
  Let d ∈ ℕ.
  Let u, v : ℕ → ℝ.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose u 0 ≤ L.
  Suppose v 0 ≤ 0.
  Suppose ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n.
  Suppose ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n.
  Then ∀ n ≤ d, u n ≤ U ε L n ∧ v n ≤ V ε L n.
Proof
  Let n ∈ ℕ
  We use induction on n
  Case zero
    Suppose 0 ≤ d
    Then u 0 ≤ U ε L 0 ∧ v 0 ≤ V ε L 0, as desired
      := ⟨‹u 0 ≤ L›, ‹v 0 ≤ 0›⟩
  Case succ n
    Suppose n + 1 ≤ d
    By the induction hypothesis, u n ≤ U ε L n ∧ v n ≤ V ε L n
      := ‹n ≤ d → u n ≤ U ε L n ∧ v n ≤ V ε L n› (by omega)
    By multiply_le_left, ε ⋅ u n ≤ ε ⋅ U ε L n
      := multiply_le_left this.1 ‹0 ≤ ε›
    We have n < d
      := by omega
    Then u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n
                     := ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› n this
                   ≤ (1 + ε) ⋅ U ε L n + 3 ⋅ V ε L n
                     := by nlinarith
                   = U ε L (n + 1)
                     := (comparisonU_succ ε L n).symm
    Then v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n
                     := ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n› n ‹n < d›
                   ≤ ε ⋅ U ε L n + 3 ⋅ V ε L n
                     := by nlinarith
                   = V ε L (n + 1)
                     := (comparisonV_succ ε L n).symm
    Thus u (n + 1) ≤ U ε L (n + 1) ∧ v (n + 1) ≤ V ε L (n + 1), as desired
      := ⟨‹u (n + 1) ≤ U ε L (n + 1)›, this⟩

Lemma comparisonU_sum
  Let ε, L ∈ ℝ.
  Let n ∈ ℕ.
  Then U ε L n = L + ∑ j ∈ Finset.range n,
        (ε ⋅ U ε L j + 3 ⋅ V ε L j).
Proof
  We claim that ∀ j ∈ Finset.range n, U ε L (j + 1) - U ε L j = ε ⋅ U ε L j + 3 ⋅ V ε L j
    Let j ∈ Finset.range n
    By comparisonU_succ, U ε L (j + 1) - U ε L j = ε ⋅ U ε L j + 3 ⋅ V ε L j, as desired
      := by rw [comparisonU_succ]; ring
  By telescoping, U ε L n = L + ∑ j ∈ Finset.range n, (U ε L (j + 1) - U ε L j)
    := telescoping (U ε L) n
  By sum_equal, U ε L n = L + ∑ j ∈ Finset.range n, (ε ⋅ U ε L j + 3 ⋅ V ε L j), as desired
    := by rw [this, sum_equal ‹∀ j ∈ Finset.range n, U ε L (j + 1) - U ε L j = ε ⋅ U ε L j + 3 ⋅ V ε L j›]

Lemma geometric_sum_sub_one
  Let n ∈ ℕ.
  Then (∑ j ∈ Finset.range n, ((3 : ℝ) ^ j - 1)) = (3 ^ n - 1) / 2 - n.
Proof
  By geometric_sum, (∑ j ∈ Finset.range n, (3 : ℝ) ^ j) = (3 ^ n - 1) / (3 - 1)
    := geometric_sum (r := 3) n (by norm_num)
  By sum_subtract and sum_constant,
      (∑ j ∈ Finset.range n, ((3 : ℝ) ^ j - 1)) = (3 ^ n - 1) / 2 - n, as desired
    := by rw [sum_subtract, this, sum_constant, card_range]; ring

Lemma comparison_increment_sum_expand
  Let ε, L ∈ ℝ.
  Let n ∈ ℕ.
  Then L + ∑ j ∈ Finset.range n, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)) =
      L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1).
Proof
  By sum_add_distrib, sum_constant and mul_sum,
      L + ∑ j ∈ Finset.range n, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)) =
        L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1), as desired
    := by rw [sum_add_distrib, sum_constant, ← mul_sum, card_range]; ring

Lemma refined_error_lt_one
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) < 1.
Proof
  By bernoulli, 1 + n ⋅ 2 ≤ (1 + 2 : ℝ) ^ n
    := bernoulli (x := 2) n (by norm_num)
  We have (1 + 2 : ℝ) = 3
    := by norm_num
  Then 1 + 2 ⋅ (n : ℝ) ≤ 3 ^ n
    := by rw [← ‹(1 + 2 : ℝ) = 3›]; nlinarith
  Hence 0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ n - 1) - n
    := by nlinarith [natural_nonnegative n]
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By power_monotone, (3 : ℝ) ^ (n + 1) ≤ 3 ^ (d + 1)
    := power_monotone (by norm_num) (by omega)
  By power_successor, (3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3
    := power_successor 3 n
  Then ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
       ≤ (2 / 3 ^ (d + 1)) ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
         := multiply_le_right ‹ε ≤ 2 / 3 ^ (d + 1)› ‹0 ≤ (3 / 2 : ℝ) ⋅ (3 ^ n - 1) - n›
       = (3 ^ (n + 1) - 3 - 2 ⋅ n) / 3 ^ (d + 1)
         := by rw [‹(3 : ℝ) ^ (n + 1) = 3 ^ n ⋅ 3›]; ring
       < 1, as desired
         := by rw [div_lt_one _ ‹(0 : ℝ) < 3 ^ (d + 1)›]; linarith [natural_nonnegative n]

section

Throughout, let d ∈ ℕ and ε, L ∈ ℝ, and suppose 0 ≤ ε, 0 ≤ L, and ε ≤ 2 / 3 ^ (d + 1).

Lemma comparison_bounds
  For all ℓ ≤ d, U ε L ℓ ≤ 2 ⋅ L ∧ V ε L ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1).
Proof
  Let ℓ ∈ ℕ
  We use strong induction on ℓ
  Suppose ℓ ≤ d
  We have U ε L 0 ≤ 2 ⋅ L
    := by rw [comparisonU_zero]; linarith
  By comparisonV_zero, V ε L 0 = 0
    := comparisonV_zero ε L
  We have ε ⋅ L ⋅ (3 ^ 0 - 1) = 0
    := by ring
  We have V ε L 0 ≤ 0
    := by linarith
  Hence V ε L 0 ≤ ε ⋅ L ⋅ (3 ^ 0 - 1)
    := by rw [‹ε ⋅ L ⋅ (3 ^ 0 - 1) = 0›]; exact this
  If ℓ = 0, then U ε L ℓ ≤ 2 ⋅ L ∧ V ε L ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1)
    := by rw [‹ℓ = 0›]; exact ⟨‹U ε L 0 ≤ 2 ⋅ L›, ‹V ε L 0 ≤ ε ⋅ L ⋅ (3 ^ 0 - 1)›⟩
  Now suppose ℓ ≥ 1, and the desired result holds for all smaller values of ℓ
    := by inspection
    We have ℓ - 1 + 1 = ℓ
      := by omega
    By the induction hypothesis, U ε L (ℓ - 1) ≤ 2 ⋅ L ∧ V ε L (ℓ - 1) ≤ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)
      := ih (ℓ - 1) (by omega) (by omega)
    By multiply_le_left, ε ⋅ U ε L (ℓ - 1) ≤ ε ⋅ (2 ⋅ L)
      := multiply_le_left this.1 ‹0 ≤ ε›
    By power_successor, (3 : ℝ) ^ ℓ = 3 ^ (ℓ - 1) ⋅ 3
      := by rw [← ‹ℓ - 1 + 1 = ℓ›]; exact power_successor 3 (ℓ - 1)
    Then V ε L ℓ = ε ⋅ U ε L (ℓ - 1) + 3 ⋅ V ε L (ℓ - 1)
                   := by rw [← ‹ℓ - 1 + 1 = ℓ›]; exact comparisonV_succ ε L (ℓ - 1)
                 ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ (ℓ - 1) - 1)
                   := by nlinarith
                 = ε ⋅ L ⋅ (3 ^ ℓ - 1)
                   := by rw [‹(3 : ℝ) ^ ℓ = 3 ^ (ℓ - 1) ⋅ 3›]; ring
    We claim that ∀ j ∈ Finset.range ℓ, ε ⋅ U ε L j + 3 ⋅ V ε L j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)
      Let j ∈ Finset.range ℓ
      By member_range, j < ℓ
        := (member_range ℓ j).mp ‹j ∈ Finset.range ℓ›
      By the induction hypothesis, U ε L j ≤ 2 ⋅ L ∧ V ε L j ≤ ε ⋅ L ⋅ (3 ^ j - 1)
        := ih j this (by omega)
      By multiply_le_left, ε ⋅ U ε L j ≤ ε ⋅ (2 ⋅ L)
        := multiply_le_left this.1 ‹0 ≤ ε›
      Hence ε ⋅ U ε L j + 3 ⋅ V ε L j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1), as desired
        := by nlinarith
    By comparisonU_sum, U ε L ℓ = L + ∑ j ∈ Finset.range ℓ, (ε ⋅ U ε L j + 3 ⋅ V ε L j)
      := comparisonU_sum ε L ℓ
    By sum_monotone, U ε L ℓ ≤ L + ∑ j ∈ Finset.range ℓ, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1))
      := by linarith [sum_monotone ‹∀ j ∈ Finset.range ℓ, ε ⋅ U ε L j + 3 ⋅ V ε L j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)›]
    By comparison_increment_sum_expand,
        L + ∑ j ∈ Finset.range ℓ, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)) =
          L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1)
      := comparison_increment_sum_expand ε L ℓ
    Hence U ε L ℓ ≤ L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1)
      := by linarith only [‹U ε L ℓ ≤ L + ∑ j ∈ Finset.range ℓ, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1))›, ‹L + ∑ j ∈ Finset.range ℓ, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)) = L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1)›]
    By geometric_sum_sub_one,
        L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1) =
          L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)
      := by rw [geometric_sum_sub_one]; ring
    Hence U ε L ℓ ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)
      := by linarith only [‹U ε L ℓ ≤ L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1)›, ‹L + 2 ⋅ ε ⋅ L ⋅ ℓ + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range ℓ, (3 ^ j - 1) = L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)›]
    By power_positive, (0 : ℝ) < 3 ^ (d + 1)
      := power_positive (n := d + 1) (by norm_num)
    By le_divide_iff, ε ⋅ 3 ^ (d + 1) ≤ 2
      := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mp ‹ε ≤ 2 / 3 ^ (d + 1)›
    By refined_error_lt_one, ε ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ) < 1
      := refined_error_lt_one (d := d) (n := ℓ) (ε := ε) ‹ℓ ≤ d› ‹0 ≤ ε› this
    We have 0 ≤ 1 - ε ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)
      := by linarith
    By multiply_nonnegative, 0 ≤ L ⋅ (1 - ε ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ))
      := multiply_nonnegative ‹0 ≤ L› this
    Hence U ε L ℓ ≤ 2 ⋅ L
      := by nlinarith only [‹U ε L ℓ ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ)›, ‹0 ≤ L ⋅ (1 - ε ⋅ ((3 / 2) ⋅ (3 ^ ℓ - 1) - ℓ))›]
    Thus U ε L ℓ ≤ 2 ⋅ L ∧ V ε L ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1), as desired
      := ⟨this, ‹V ε L ℓ ≤ ε ⋅ L ⋅ (3 ^ ℓ - 1)›⟩

end

Lemma comparisonU_sum_bound
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then U ε L n ≤ L + 2 ⋅ ε ⋅ L ⋅ n +
        3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1).
Proof
  By power_positive, (0 : ℝ) < 3 ^ (d + 1)
    := power_positive (n := d + 1) (by norm_num)
  By le_divide_iff, ε ≤ 2 / 3 ^ (d + 1)
    := (le_divide_iff _ _ ‹(0 : ℝ) < 3 ^ (d + 1)›).mpr ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  We claim that ∀ j ∈ Finset.range n, ε ⋅ U ε L j + 3 ⋅ V ε L j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)
    Let j ∈ Finset.range n
    By member_range, j < n
      := (member_range n j).mp ‹j ∈ Finset.range n›
    By comparison_bounds, U ε L j ≤ 2 ⋅ L ∧ V ε L j ≤ ε ⋅ L ⋅ (3 ^ j - 1)
      := comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› j (by omega)
    By multiply_le_left, ε ⋅ U ε L j ≤ ε ⋅ (2 ⋅ L)
      := multiply_le_left this.1 ‹0 ≤ ε›
    Hence ε ⋅ U ε L j + 3 ⋅ V ε L j ≤ 2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1), as desired
      := by nlinarith
  By comparisonU_sum and sum_monotone,
      U ε L n ≤ L + ∑ j ∈ Finset.range n, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1))
    := by rw [comparisonU_sum]; linarith [sum_monotone this]
  By comparison_increment_sum_expand,
      L + ∑ j ∈ Finset.range n, (2 ⋅ ε ⋅ L + 3 ⋅ ε ⋅ L ⋅ (3 ^ j - 1)) =
        L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1)
    := comparison_increment_sum_expand ε L n
  Hence U ε L n ≤ L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1), as desired
    := by linarith

Lemma comparisonU_refined
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 ≤ L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then U ε L n ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n).
Proof
  By comparisonU_sum_bound,
      U ε L n ≤ L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1)
    := comparisonU_sum_bound (d := d) (n := n) (ε := ε) (L := L) ‹n ≤ d› ‹0 ≤ ε› ‹0 ≤ L› ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By geometric_sum_sub_one,
      L + 2 ⋅ ε ⋅ L ⋅ n + 3 ⋅ ε ⋅ L ⋅ ∑ j ∈ Finset.range n, (3 ^ j - 1) =
        L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := by rw [geometric_sum_sub_one]; ring
  Hence U ε L n ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n), as desired
    := by linarith

Lemma comparisonU_lt_two
  Let d, n ∈ ℕ.
  Suppose n ≤ d.
  Let ε, L ∈ ℝ.
  Suppose 0 ≤ ε.
  Suppose 0 < L.
  Suppose ε ⋅ 3 ^ (d + 1) ≤ 2.
  Then U ε L n < 2 ⋅ L.
Proof
  By comparisonU_refined,
      U ε L n ≤ L + ε ⋅ L ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := comparisonU_refined (d := d) (n := n) (ε := ε) (L := L) ‹n ≤ d› ‹0 ≤ ε› (by linarith) ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  By refined_error_lt_one, ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n) < 1
    := refined_error_lt_one (d := d) (n := n) (ε := ε) ‹n ≤ d› ‹0 ≤ ε› ‹ε ⋅ 3 ^ (d + 1) ≤ 2›
  We have 0 < 1 - ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n)
    := by linarith
  By multiply_positive, 0 < L ⋅ (1 - ε ⋅ ((3 / 2) ⋅ (3 ^ n - 1) - n))
    := multiply_positive ‹0 < L› this
  Hence U ε L n < 2 ⋅ L, as desired
    := by nlinarith

section

Throughout, let d ∈ ℕ and ε, L ∈ ℝ, and suppose 0 ≤ ε, 0 ≤ L, and ε ≤ 2 / 3 ^ (d + 1).
Throughout, let u, v : ℕ → ℝ, and suppose u 0 ≤ L.

Corollary profiles_bounded
  Suppose 0 ≤ ε, ε ≤ 2 / 3 ^ (d + 1), v 0 ≤ 0, and
    for all ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ.
  Then for all ℓ ≤ d, u ℓ ≤ 2 ⋅ L.
Proof
  Let ℓ ≤ d
  We claim that ∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n
    Let n < d
    Because ∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ,
        u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n, as desired
      := (‹∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ› n ‹n < d›).1
  We claim that ∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n
    Let n < d
    Because ∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ,
        v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n, as desired
      := (‹∀ ℓ < d, u (ℓ + 1) ≤ (1 + ε) ⋅ u ℓ + 3 ⋅ v ℓ ∧ v (ℓ + 1) ≤ ε ⋅ u ℓ + 3 ⋅ v ℓ› n ‹n < d›).2
  By profiles_le_comparison, u ℓ ≤ U ε L ℓ
    := (profiles_le_comparison (d := d) (u := u) (v := v) (ε := ε) (L := L) ‹0 ≤ ε› ‹u 0 ≤ L› ‹v 0 ≤ 0› ‹∀ n < d, u (n + 1) ≤ (1 + ε) ⋅ u n + 3 ⋅ v n› ‹∀ n < d, v (n + 1) ≤ ε ⋅ u n + 3 ⋅ v n› ℓ ‹ℓ ≤ d›).1
  By comparison_bounds, U ε L ℓ ≤ 2 ⋅ L
    := (comparison_bounds (d := d) (ε := ε) (L := L) ‹0 ≤ ε› ‹0 ≤ L› ‹ε ≤ 2 / 3 ^ (d + 1)› ℓ ‹ℓ ≤ d›).1
  Hence u ℓ ≤ 2 ⋅ L, as desired
    := by linarith

end

end Paper320

end

end OAI
