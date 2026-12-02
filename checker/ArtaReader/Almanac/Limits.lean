import ArtaReader.Theories.MathlibTactics
import ArtaReader.Almanac.Reals
import Mathlib.Analysis.SpecificLimits.Normed

open Filter

namespace Arta.Almanac.Limits

open Arta.Almanac.Sets

arta_chunk

attribute [local phrase "X is a topological space"] TopologicalSpace

section Sequences

variable {X : Type*}
Throughout, suppose X is a topological space.

Definition converges
  Let u : ℕ → X and L ∈ X.
  u converges to L iff Filter.Tendsto u Filter.atTop (nhds L).

Definition tends_along
  Let I be a set.
  Let f : I → X and L ∈ X and l : Filter I.
  f tends to L along l iff Filter.Tendsto f l (nhds L).

Theorem constant_converges
  Let L ∈ X.
  Then (fun _ : ℕ ↦ L) converges to L.
Proof
  Then (fun _ : ℕ ↦ L) converges to L, as desired
    := tendsto_const_nhds

end Sequences

Definition tends_to_infinity
  Let u : ℕ → ℝ.
  u tends to infinity iff Filter.Tendsto u Filter.atTop Filter.atTop.

Definition eventually
  Let p : ℕ → Prop.
  p holds eventually iff Filter.Eventually p Filter.atTop.

Theorem eventually_of_forall
  Let p : ℕ → Prop.
  Suppose ∀ n, p n.
  Then p holds eventually.
Proof
  Because ∀ n, p n, p holds eventually, as desired
    := Filter.Eventually.of_forall (‹∀ n, p n›)

Theorem converges_add
  Let u, v : ℕ → ℝ and a, b ∈ ℝ.
  Suppose u converges to a.
  Suppose v converges to b.
  Then (fun n ↦ u n + v n) converges to (a + b).
Proof
  Because u converges to a, (fun n ↦ u n + v n) converges to (a + b), since v converges to b
    := (‹u converges to a›).add (‹v converges to b›)

Theorem converges_mul
  Let u, v : ℕ → ℝ and a, b ∈ ℝ.
  Suppose u converges to a.
  Suppose v converges to b.
  Then (fun n ↦ u n ⋅ v n) converges to (a ⋅ b).
Proof
  Because u converges to a, (fun n ↦ u n ⋅ v n) converges to (a ⋅ b), since v converges to b
    := (‹u converges to a›).mul (‹v converges to b›)

Theorem converges_div
  Let u, v : ℕ → ℝ and a, b ∈ ℝ.
  Suppose u converges to a.
  Suppose v converges to b.
  Suppose b ≠ 0.
  Suppose ∀ n, v n ≠ 0.
  Then (fun n ↦ u n / v n) converges to (a / b).
Proof
  Because (v converges to b) ∧ b ≠ 0,
      (fun n ↦ u n / v n) converges to (a / b), since u converges to a
    := (‹u converges to a›).div (‹(v converges to b) ∧ b ≠ 0›).1 (‹(v converges to b) ∧ b ≠ 0›).2

Theorem naturals_tend_to_infinity
  (fun n : ℕ ↦ n) tends to infinity.
Proof
  Then (fun n : ℕ ↦ n) tends to infinity, as desired
    := tendsto_natCast_atTop_atTop

Theorem limit_unique
  Let u : ℕ → ℝ and a, b ∈ ℝ.
  Suppose u converges to a.
  Suppose u converges to b.
  Then a = b.
Proof
  Because u converges to a, a = b, since u converges to b
    := tendsto_nhds_unique (‹u converges to a›) (‹u converges to b›)

/-- “u has sum s” means unconditional summation, which over ℝ is absolute summation. -/
Definition has_sum
  Let u : ℕ → ℝ and s ∈ ℝ.
  u has sum s iff HasSum u s.

/-- “u is summable” means unconditionally summable, equivalently absolutely summable over ℝ. -/
Definition summable
  Let u : ℕ → ℝ.
  u is summable iff Summable u.

Theorem sum_exists
  Let u : ℕ → ℝ and s ∈ ℝ.
  Suppose u has sum s.
  Then u is summable.
Proof
  Because u has sum s, u is summable, as desired
    := (‹u has sum s›).summable

Theorem series_partial_sums
  Let u : ℕ → ℝ and s ∈ ℝ.
  Suppose u has sum s.
  Then (fun n ↦ ∑ k ∈ Finset.range n, u k) converges to s.
Proof
  Because u has sum s, (fun n ↦ ∑ k ∈ Finset.range n, u k) converges to s, as desired
    := (‹u has sum s›).tendsto_sum_nat

Theorem series_sum
  Let u : ℕ → ℝ.
  Suppose u is summable.
  Then u has sum (∑' n, u n).
Proof
  Because u is summable, u has sum (∑' n, u n), as desired
    := (‹u is summable›).hasSum

Theorem geometric_series
  Let r ∈ ℝ.
  Suppose |r| < 1.
  Suppose 1 - r ≠ 0.
  Then (fun n : ℕ ↦ r ^ n) has sum (1 / (1 - r)).
Proof
  Because |r| < 1, (fun n : ℕ ↦ r ^ n) has sum (1 / (1 - r)), as desired
    := by rw [one_div]; exact hasSum_geometric_of_abs_lt_one (‹|r| < 1›)



Theorem polynomial_over_exponential
  Let k ∈ ℕ and a ∈ ℝ.
  Suppose 1 < a.
  Then (fun n : ℕ ↦ n^k / a^n) converges to 0.
Proof
  Then (fun n : ℕ ↦ n^k / a^n) converges to 0, as desired
    := tendsto_pow_const_div_const_pow_of_one_lt k ‹1 < a›

Theorem shift_limit
  Let u : ℕ → ℝ and a ∈ ℝ and c ∈ ℕ.
  Suppose u converges to a.
  Then (fun n : ℕ ↦ u (n+c)) converges to a.
Proof
  Then (fun n : ℕ ↦ u (n+c)) converges to a, as desired
    := (tendsto_add_atTop_iff_nat c).mpr ‹u converges to a›

Theorem multiply_limit
  Let u : ℕ → ℝ and a, c ∈ ℝ.
  Suppose u converges to a.
  Then (fun n ↦ c ⋅ u n) converges to (c⋅a).
Proof
  Then (fun n ↦ c ⋅ u n) converges to (c⋅a), as desired
    := (‹u converges to a›).const_mul c

@[junk_condition]
Theorem positive_sequence_nonzero
  Let u : ℕ → ℝ.
  Suppose ∀ n, 0 < u n.
  Let n ∈ ℕ.
  Then u n ≠ 0.
Proof
  We have 0 < u n
    := ‹∀ n, 0 < u n› n
  Then u n ≠ 0, as desired
    := ne_of_gt this

Theorem reciprocal_diverges
  Let u : ℕ → ℝ.
  Suppose u converges to 0.
  Suppose ∀ n, 0 < u n.
  Then (fun n ↦ 1 / u n) tends to infinity.
Proof
  We have (u converges to 0) ∧ (∀ᶠ n in atTop, u n ∈ Set.Ioi 0)
    := ⟨‹u converges to 0›, Filter.Eventually.of_forall ‹∀ n, 0 < u n›⟩
  We have Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0))
    := tendsto_nhdsWithin_iff.mpr this
  Then (fun n ↦ 1 / u n) tends to infinity, as desired
    := by simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp this

Theorem diverges_by_lower_bound
  Let u, v : ℕ → ℝ.
  Suppose ∀ n, u n ≤ v n.
  Suppose u tends to infinity.
  Then v tends to infinity.
Proof
  Then v tends to infinity, as desired
    := tendsto_atTop_mono ‹∀ n, u n ≤ v n› ‹u tends to infinity›

Theorem powers_diverge
  Let a ∈ ℝ.
  Suppose 1 < a.
  Then (fun n : ℕ ↦ a^n) tends to infinity.
Proof
  Then (fun n : ℕ ↦ a^n) tends to infinity, as desired
    := tendsto_pow_atTop_atTop_of_one_lt ‹1 < a›

Theorem divergence_exceeds_after
  Let u : ℕ → ℝ and C ∈ ℝ and N ∈ ℕ.
  Suppose u tends to infinity.
  Then ∃ n ≥ N, C < u n.
Proof
  Note that ∀ᶠ n in atTop, C < u n
    := (‹u tends to infinity›).eventually_gt_atTop C
  Then ∃ n ≥ N, C < u n, as desired
    := ((eventually_ge_atTop N).and this).exists


-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Analysis.Normed.Field.Basic"
  classes in Mathlib.Analysis.Normed.Field.Basic
arta_plumbing "the classes of Mathlib.Analysis.Normed.Group.Defs"
  classes in Mathlib.Analysis.Normed.Group.Defs
arta_plumbing "the classes of Mathlib.Analysis.Normed.Ring.Basic"
  classes in Mathlib.Analysis.Normed.Ring.Basic
arta_plumbing "Prop-valued instances"
  NormMulClass.toNoZeroDivisors, NormedDivisionRing.toNormMulClass
-- END scope plumbing

end Arta.Almanac.Limits
