-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.LabelingBounds

import ArtaReader
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.ElementaryFunctions
import ArtaReader.Almanac.IntegerArithmetic

namespace OAI

arta_book


namespace Paper320

Lemma labeling_union_bound_numerator
  Let M, r ∈ ℕ.
  Suppose 3 ≤ M.
  Suppose M ≤ r^2.
  Then (2⋅M^2+1)^16 ⋅ M^20 ≤ 3^16 ⋅ r^104.
Proof
  Note 2⋅M^2+1 ≤ 3⋅M^2
    := by nlinarith [‹3 ≤ M›]
  Because 2⋅M^2+1 ≤ 3⋅M^2, (2⋅M^2+1)^16 ≤ (3⋅M^2)^16
    := Arta.Almanac.Naturals.power_le_base (a := 2⋅M^2+1) (b := 3⋅M^2) (n := 16) ‹2⋅M^2+1 ≤ 3⋅M^2›
  Hence (2⋅M^2+1)^16 ⋅ M^20 ≤ (3⋅M^2)^16 ⋅ M^20
                              := Nat.mul_le_mul_right _ this
                            = 3^16 ⋅ M^52
                              := by rw [Arta.Almanac.Naturals.power_product, ← Arta.Almanac.Naturals.power_mul, Nat.mul_assoc, ← Arta.Almanac.Naturals.power_add]
  Note M^52 ≤ (r^2)^52
              := Arta.Almanac.Naturals.power_le_base (a := M) (b := r^2) (n := 52) (by omega)
            = r^104
              := (Arta.Almanac.Naturals.power_mul r 2 52).symm
  Hence (2⋅M^2+1)^16 ⋅ M^20 ≤ 3^16 ⋅ r^104, as desired
    := by omega

Lemma labeling_union_bound_constant
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Then 3^16 < M^20.
Proof
  Note 3^16 ≤ M^16
    := Arta.Almanac.Naturals.power_le_base (a := 3) (b := M) (n := 16) ‹3 ≤ M›
  Note M^16 < M^20
    := Arta.Almanac.Naturals.power_lt_exponent (a := M) (m := 16) (n := 20) (by omega) (by omega)
  Hence 3^16 < M^20, as desired
    := by omega

Lemma labeling_power_bound
  Let M, r ∈ ℕ.
  Suppose 3 ≤ M.
  Suppose M ≤ r^2.
  Then (2⋅M^2+1)^16 < r^104.
Proof
  Note 0 < r
    := by nlinarith [‹3 ≤ M›, ‹M ≤ r^2›]
  By labeling_union_bound_numerator, (2⋅M^2+1)^16 ⋅ M^20 ≤ 3^16 ⋅ r^104
    := labeling_union_bound_numerator (M := M) (r := r) ‹3 ≤ M› ‹M ≤ r^2›
  By labeling_union_bound_constant, 3^16 < M^20
    := labeling_union_bound_constant (M := M) ‹3 ≤ M›
  Note 0 < r^104
    := Arta.Almanac.Naturals.power_positive (a := r) (n := 104) ‹0 < r›
  Hence (2⋅M^2+1)^16 < r^104, as desired
    := by nlinarith

-- Reduction of the real power with exponent 104 exceeds the default depth.
set_option maxRecDepth 2048 in
Lemma labeling_union_bound_real
  Let M, r ∈ ℕ.
  Suppose 3 ≤ M.
  Suppose M ≤ r^2.
  Then (((2⋅M^2+1)^16 : ℕ) : ℝ) / r^104 ≤ 3^16 / (M : ℝ)^20 ∧
        3^16 / (M : ℝ)^20 < 1.
Proof
  Note 0 < M
    := by omega
  Note (0 : ℝ) < M
    := Arta.Almanac.Reals.natural_positive (n := M) this
  Note 0 < r
    := by nlinarith [‹M ≤ r^2›, ‹3 ≤ M›]
  Note (0 : ℝ) < r
    := Arta.Almanac.Reals.natural_positive (n := r) this
  Note 0 < (r : ℝ)^104
    := Arta.Almanac.Reals.power_positive (x := r) (n := 104) this
  Note 0 < (M : ℝ)^20
    := Arta.Almanac.Reals.power_positive (x := M) (n := 20) ‹(0 : ℝ) < M›
  By labeling_union_bound_numerator, (((2⋅M^2+1)^16 ⋅ M^20 : ℕ) : ℝ) ≤ ((3^16 ⋅ r^104 : ℕ) : ℝ)
    := by rw [Arta.Almanac.Reals.natural_cast_le]; exact labeling_union_bound_numerator (M := M) (r := r) ‹3 ≤ M› ‹M ≤ r^2›
  Hence (((2⋅M^2+1)^16 : ℕ) : ℝ) ⋅ (M : ℝ)^20 ≤ 3^16 ⋅ (r : ℝ)^104
    := by simp only [Arta.Almanac.Reals.natural_cast_product, Arta.Almanac.Reals.natural_cast_power, Arta.Almanac.Reals.natural_cast_three] at this ⊢; exact this
  Note (((2⋅M^2+1)^16 : ℕ) : ℝ) / (r : ℝ)^104 ≤ 3^16 / (M : ℝ)^20
    := (Arta.Almanac.Reals.divide_le_divide (a := (((2⋅M^2+1)^16 : ℕ) : ℝ)) (b := r^104) (c := 3^16) (d := M^20) ‹0 < (r : ℝ)^104›
      ‹(0 : ℝ) < M^20›).mpr this
  By labeling_union_bound_constant, ((3^16 : ℕ) : ℝ) < ((M^20 : ℕ) : ℝ)
    := by rw [Arta.Almanac.Reals.natural_cast_lt]; exact labeling_union_bound_constant (M := M) ‹3 ≤ M›
  Hence (3 : ℝ)^16 < (M : ℝ)^20
    := by simp only [Arta.Almanac.Reals.natural_cast_power, Arta.Almanac.Reals.natural_cast_three] at this ⊢; exact this
  Note 3^16 / (M : ℝ)^20 < 1
    := (Arta.Almanac.Reals.div_lt_one (a := 3^16) (b := M^20)
      ‹(0 : ℝ) < M^20›).mpr this
  Hence (((2⋅M^2+1)^16 : ℕ) : ℝ) / r^104 ≤ 3^16 / (M : ℝ)^20 ∧ 3^16 / (M : ℝ)^20 < 1, as desired
    := ⟨‹(((2⋅M^2+1)^16 : ℕ) : ℝ) / (r : ℝ)^104 ≤ 3^16 / (M : ℝ)^20›, this⟩

Lemma labeling_sqrt_expression
  Let M ∈ ℕ.
  Suppose 0 < M.
  Then (3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20.
Proof
  Note (0 : ℝ) < M
    := Arta.Almanac.Reals.natural_positive (n := M) ‹0 < M›
  By Arta.Almanac.Reals.square_root_squared, (Real.sqrt M)^2 = M
    := Arta.Almanac.Reals.square_root_squared (by linarith)
  Hence (Real.sqrt M)^104 = M^52
    := by rw [show 104 = 2⋅52 from rfl, Arta.Almanac.Reals.power_iterate, this]
  Hence (3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20, as desired
    := by
      rw [this, Arta.Almanac.Reals.divide_equal (a := (3⋅M^2)^16) (b := M^52) (c := 3^16) (d := M^20)
          (by positivity) (by positivity),
        Arta.Almanac.Reals.power_multiply, ← Arta.Almanac.Reals.power_iterate]
      ring

Lemma labeling_source_estimate
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Then (((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤
          (3⋅M^2)^16 / (Real.sqrt M)^104 ∧
        (3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20 ∧
        3^16 / (M : ℝ)^20 < 1.
Proof
  Note 0 < M
    := by omega
  By le_ceil_sqrt_sq, M ≤ (Nat.ceil (Real.sqrt M))^2
    := le_ceil_sqrt_sq M
  By labeling_union_bound_real, (((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤ 3^16 / (M : ℝ)^20 ∧ 3^16 / (M : ℝ)^20 < 1
    := labeling_union_bound_real (M := M) (r := Nat.ceil (Real.sqrt M)) ‹3 ≤ M› this
  By labeling_sqrt_expression, (3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20
    := labeling_sqrt_expression (M := M) ‹0 < M›
  Note (((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤ (3⋅M^2)^16 / (Real.sqrt M)^104
    := by
      rw [‹(3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20›]
      exact ‹(((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤
        3^16 / (M : ℝ)^20 ∧ 3^16 / (M : ℝ)^20 < 1›.1
  Hence
      (((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤
        (3⋅M^2)^16 / (Real.sqrt M)^104 ∧
      (3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20 ∧
      3^16 / (M : ℝ)^20 < 1, as desired
    := ⟨this, ‹(3⋅M^2)^16 / (Real.sqrt M)^104 = 3^16 / (M : ℝ)^20›,
      ‹(((2⋅M^2+1)^16 : ℕ) : ℝ) / (Nat.ceil (Real.sqrt M))^104 ≤
        3^16 / (M : ℝ)^20 ∧ 3^16 / (M : ℝ)^20 < 1›.2⟩

end Paper320

end OAI
