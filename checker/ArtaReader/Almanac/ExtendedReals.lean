import ArtaReader.Almanac.Reals
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
-- extended nonnegative sums, including the value infinity.
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace Arta.Almanac.ExtendedReals

arta_chunk

open scoped ENNReal

-- Extended nonnegative reals are shared foundation data, including infinity.
Definition finite
  Let x ∈ ℝ≥0∞.
  x is finite iff x ≠ ⊤.

Theorem of_real_nonnegative
  Let x ∈ ℝ.
  Then 0 ≤ ENNReal.ofReal x.
Proof
  Then 0 ≤ ENNReal.ofReal x, as desired
    := bot_le

Theorem real_of_real
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then (ENNReal.ofReal x).toReal = x.
Proof
  Because 0 ≤ x, (ENNReal.ofReal x).toReal = x, as desired
    := ENNReal.toReal_ofReal (‹0 ≤ x›)

Theorem of_real_to_real
  Let x ∈ ℝ≥0∞.
  Suppose x is finite.
  Then ENNReal.ofReal x.toReal = x.
Proof
  Because x is finite, ENNReal.ofReal x.toReal = x, as desired
    := ENNReal.ofReal_toReal (‹x is finite›)

Theorem to_real_add
  Let x, y ∈ ℝ≥0∞.
  Suppose x is finite.
  Suppose y is finite.
  Then (x + y).toReal = x.toReal + y.toReal.
Proof
  Because x is finite, (x + y).toReal = x.toReal + y.toReal, since y is finite
    := ENNReal.toReal_add (‹x is finite›) (‹y is finite›)



variable {I : Type*}

@[junk_condition]
Theorem sum_exists
  Let f : I → ℝ≥0∞.
  Then Summable f.
Proof
  Then Summable f, as desired
    := CompleteLattice.summable



@[junk_ok "measure-theoretic convention 0·∞ = 0"]
Theorem of_real_zero_multiply
  Let x ∈ ℝ≥0∞.
  Then ENNReal.ofReal 0 ⋅ x = 0.
Proof
  By the definition of ENNReal.ofReal, ENNReal.ofReal 0 ⋅ x
      = 0 ⋅ x
        := by simp only [ENNReal.ofReal, Real.toNNReal_zero, ENNReal.coe_zero]
      = 0, as desired
        := zero_mul x

end Arta.Almanac.ExtendedReals
