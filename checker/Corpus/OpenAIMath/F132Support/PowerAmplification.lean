-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import Corpus.OpenAIMath.F132Support.Iterates

import ArtaReader
import ArtaReader.Almanac.ElementaryFunctions

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

open Arta.Almanac.ElementaryFunctions Arta.Almanac.Reals

Lemma log_exponent_gt_two
  Let A, B ∈ ℝ.
  Suppose 1 < A.
  Suppose A ^ 2 < B.
  Then 2 < Real.log B / Real.log A.
Proof
  We have 0 < A
    := by linarith [‹1 < A›]
  We have 0 < A ^ 2
    := by positivity
  We have 0 < B
    := by linarith [‹0 < A ^ 2›, ‹A ^ 2 < B›]
  By logarithm_positive, 0 < Real.log A
    := logarithm_positive ‹1 < A›
  By logarithm_square, 2 ⋅ Real.log A = Real.log (A ^ 2)
    := (logarithm_square ‹0 < A›).symm
  By logarithm_strict_mono, Real.log (A ^ 2) < Real.log B
    := logarithm_strict_mono ‹0 < A ^ 2› ‹0 < B› ‹A ^ 2 < B›
  Hence 2 ⋅ Real.log A < Real.log B
    := by rw [‹2 ⋅ Real.log A = Real.log (A ^ 2)›]; exact this
  Then 2 < Real.log B / Real.log A, as desired
    := (lt_divide_iff 2 (Real.log B) ‹0 < Real.log A›).mpr this

Lemma rpow_log_exponent
  Let A, B ∈ ℝ.
  Suppose 1 < A.
  Suppose 0 < B.
  Then A ^ (Real.log B / Real.log A) = B.
Proof
  We have 0 < A
    := by linarith [‹1 < A›]
  By logarithm_positive, 0 < Real.log A
    := logarithm_positive ‹1 < A›
  Hence Real.log A ≠ 0
    := positive_nonzero this
  Hence (Real.log B / Real.log A) ⋅ Real.log A = Real.log B
    := divide_multiply_cancel (Real.log B) this
  By real_power_logarithm, A ^ (Real.log B / Real.log A) = B, as desired
    := real_power_logarithm ‹0 < A› ‹0 < B› this

end Paper320

end

end OAI
