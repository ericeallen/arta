import ArtaReader.Almanac.Calculus

-- `big_operators.lean` declares a sum with two bounds, and there Lean reads this sum in two ways. Here it has
-- only Mathlib's reading, with `n ≤ t` as a comparison inside the range. That reading has no meaning, so the
-- file is read without a check.
namespace RangeReadByMathlib

arta_book

Throughout, let t ∈ ℝ
Throughout, let h : ℕ → ℝ

Theorem twoBounds
  ∑ 1 ≤ n ≤ t, h n = ∑ 1 ≤ n ≤ t, h n
Proof
  Then the desired result follows
    := rfl

end RangeReadByMathlib
