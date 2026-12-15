-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.ElementaryFunctions

import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

namespace OAI

arta_book


namespace Paper320

Lemma le_ceil_sqrt_sq
  Let M ∈ ℕ.
  Then M ≤ (Nat.ceil (Real.sqrt M))^2.
Proof
  Note Real.sqrt M ≤ Nat.ceil (Real.sqrt M)
    := Arta.Almanac.Reals.natural_ceiling _
  Note 0 ≤ Real.sqrt M
    := Arta.Almanac.Reals.square_root_nonnegative (by positivity)
  By Arta.Almanac.Reals.square_root_squared, (Real.sqrt M)^2 = M
    := Arta.Almanac.Reals.square_root_squared (by positivity)
  Hence (M : ℝ) ≤ (Nat.ceil (Real.sqrt M) : ℝ)^2
    := by nlinarith
  Hence M ≤ (Nat.ceil (Real.sqrt M))^2, as desired
    := (Arta.Almanac.Reals.natural_cast_le M ((Nat.ceil (Real.sqrt M))^2)).mp
      (by rw [Arta.Almanac.Reals.natural_cast_power]; exact this)

Lemma labeling_space_large
  Let M ∈ ℕ.
  Suppose 3 ≤ M.
  Then 120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1).
Proof
  Note 19 ≤ 2⋅M^2+1
    := by nlinarith [‹3 ≤ M›]
  Hence 120 ≤ (2⋅M^2+1)⋅(2⋅M^2+1), as desired
    := by nlinarith

end Paper320

end OAI
