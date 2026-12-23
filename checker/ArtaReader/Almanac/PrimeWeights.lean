import ArtaReader.Almanac.DirichletZeros
import ArtaReader.Almanac.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Probability.Moments.IntegrableExpMul

/-! The quadratic character and the von Mangoldt function in the weighted prime sum.
The notation follows grh-lean at 72fead10, New/Reduction/Zeros/PrimeError.lean.
Adapted from the readable edition, copyright 2026 Anthropic, PBC. -/

namespace Arta.Almanac.PrimeWeights

arta_chunk

open ArithmeticFunction ArithmeticFunction.vonMangoldt New

theorem totient_at_least_one (q : ℕ) [NeZero q] : (1 : ℝ) ≤ q.totient := by
  exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q))

@[junk_condition] theorem totient_cast_nonzero {K : Type*} [AddMonoidWithOne K] [CharZero K]
    (q : ℕ) [NeZero q] : (q.totient : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.2 (NeZero.pos q)).ne'

@[junk_condition] theorem cast_nonzero_of_positive_index {K : Type*} [AddMonoidWithOne K] [CharZero K]
    {n : ℕ} (hn : 0 < n) : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'

@[junk_condition] theorem cast_positive_of_nonzero_index {n : ℕ} (hn : n ≠ 0) : (0 : ℝ) < n :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)

open MeasureTheory ProbabilityTheory in
@[junk_condition] theorem laplace_moment_integrable {s : ℂ} (k : ℕ) (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ)^k * Complex.exp (-s*t)) (volume.restrict (Set.Ioi 0)) := by
  have hi : (-s).re ∈ interior (integrableExpSet id (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    interior_maximal (fun u hu ↦ integrableOn_exp_mul_Ioi hu 0) isOpen_Iio (neg_neg_of_pos hs)
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hi k

@[junk_condition] theorem complex_power_nonzero {s : ℂ} (k : ℕ) (hs : 0 < s.re) : s^k ≠ 0 :=
  pow_ne_zero _ (Complex.ne_zero_of_re_pos hs)

/-- The level of a quadratic twist is nonzero since one factor is a positive
modulus and the other a prime. -/
scoped instance twist_level_nonzero {q d : ℕ} [NeZero q] [h : Fact d.Prime] : NeZero (q * d) :=
  ⟨Nat.mul_ne_zero (NeZero.ne q) h.out.ne_zero⟩

scoped notation:50 d:51 " is " "prime" => Fact (Nat.Prime d)
scoped notation "χₖ(" n ", " d ")" => (chiK d n : ℝ)
scoped notation "Λₖ(" n ", " d ", " q ")" => lambdaKResidueClass d q n
scoped notation "Λ₁(" n ", " q ")" => residueClass (1 : ZMod q) n

scoped notation "𝓔(" t ", " d ", " q ")" => countError d q t
scoped notation "S(" r ", " y ", " d ", " q ")" => lambdaKSum d q r y
scoped notation "G(" s ", " d ", " q ")" => logDerivMean d q s
scoped notation "Lₑ(" χ ")" => entireL χ
scoped notation "T(" χ ", " d ")" => quadTwist χ d
scoped notation "𝟙₁" => (1 : DirichletCharacter ℂ 1)
scoped notation "Z₁" => riemannZeta₁
scoped notation "c(" d ", " q ")" => Complex.re (logDerivMean d q 1)
scoped notation "A(" s ", " d ", " q ")" => LSeries (fun n : ℕ ↦ (lambdaKResidueClass d q n : ℂ)) s
scoped notation "D(" χ ", " s ")" => logDeriv (entireL χ) s
scoped notation "N(" q ")" => (Fintype.card (DirichletCharacter ℂ q) : ℝ)
scoped notation "ord(" χ ", " ρ ")" => (analyticOrderNatAt (entireL χ) ρ : ℂ)
scoped notation "μ(" ρ ", " d ", " q ")" =>
  (∑ ψ : DirichletCharacter ℂ q, (ord(T(ψ, d), ρ) - ord(ψ, ρ))) / Nat.totient q
scoped notation "res(" ρ ", " d ", " q ")" =>
  junk_ok "The residue formula assigns zero at 0 and 1 by Lean's division convention. IsPolar tests only Re ρ > 0, and the pole at 1 is removable."
    ((∑ ψ : DirichletCharacter ℂ q, (ord(ψ, ρ) - ord(T(ψ, d), ρ))) / Nat.totient q / (ρ * (1 - ρ)))

/-- The defining equation of the prime remainder, which a text cites as "the definition of
primeRemainder". -/
theorem _root_.New.primeRemainder_def (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (x : ℝ) :
    New.primeRemainder d q x = S(0, x, d, q) - S(1, x, d, q) - Real.log x / q.totient - c(d, q) := rfl

/-- The defining equation of the Chowla–Selberg constant, which a text cites as "the definition of
chowlaSelbergConst". -/
theorem _root_.New.chowlaSelbergConst_def (d : ℕ) [Fact d.Prime] :
    New.chowlaSelbergConst d = Real.eulerMascheroniConstant - (logDeriv (Lₑ(T(𝟙₁, d))) 1).re := rfl

/-- The quadratic character takes the three Legendre-symbol values, also after casting to ℝ. -/
theorem quadratic_values (d n : ℕ) [Fact d.Prime] :
    χₖ(n, d) = 0 ∨ χₖ(n, d) = 1 ∨ χₖ(n, d) = -1 := by
  rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h
  · exact Or.inl (by simp [chiK, h])
  · exact Or.inr (Or.inl (by simp [chiK, h]))
  · exact Or.inr (Or.inr (by simp [chiK, h]))

/-- Subtracting one of the three character values from one gives a number between zero and two. -/
theorem complement_range {a : ℝ} (h : a = 0 ∨ a = 1 ∨ a = -1) : 1 - a ∈ Set.Icc (0 : ℝ) 2 := by
  rcases h with rfl | rfl | rfl <;> constructor <;> norm_num

theorem restricted_nonneg (q n : ℕ) : 0 ≤ Λ₁(n, q) := residueClass_nonneg _ n

theorem restricted_le (q n : ℕ) : Λ₁(n, q) ≤ vonMangoldt n := residueClass_le _ n

/-- Multiplying nonnegative factors preserves their upper bounds. -/
theorem weighted_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : c ∈ Set.Icc (0 : ℝ) 2) :
    a * c ≤ 2 * b := by
  rw [mul_comm 2]
  exact mul_le_mul hab hc.2 hc.1 (ha.trans hab)

/-- At zero the von Mangoldt function vanishes. Else use Λ(n) ≤ log n ≤ n. -/
theorem mangoldt_le_nat (n : ℕ) : vonMangoldt n ≤ n := by
  cases n with
  | zero => simp
  | succ n => exact vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))

theorem double_mono {a b : ℝ} (h : a ≤ b) : 2 * a ≤ 2 * b :=
  mul_le_mul_of_nonneg_left h zero_le_two

/-- A product bound can be divided by a factor tending to positive infinity. -/
theorem product_bound_iff {g : ℝ → ℝ} (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (f : ℝ → ℝ) :
    (∀ᶠ y in Filter.atTop, |f y| * g y ≤ 1) ↔ ∀ᶠ y in Filter.atTop, |f y| ≤ 1 / g y := by
  apply Filter.eventually_congr
  filter_upwards [hg.eventually_gt_atTop 0] with y hy
  exact (le_div_iff₀ hy).symm

/-- Specialize the prime number theorem's exponent to one and multiply through by log y. -/
theorem first_log_power (f : ℝ → ℝ) :
    (∀ᶠ y in Filter.atTop, |f y| * Real.log y ≤ 1) ↔
      ∀ᶠ y in Filter.atTop, |f y| ≤ 1 / (Real.log y) ^ (1 : ℕ) := by
  simpa only [pow_one] using product_bound_iff Real.tendsto_log_atTop f

/-- The prime number theorem's estimate at a given exponent B, on the positive tail. -/
theorem power_bound_on_tail {f : ℝ → ℝ} (B : ℕ)
    (h : ∀ n : ℕ, ∀ᶠ y in Filter.atTop, |f y| ≤ 1 / (Real.log y) ^ n) :
    ∀ᶠ y in Filter.atTop, 0 < y → |f y| ≤ 1 / (Real.log y) ^ B :=
  (Arta.Almanac.DirichletZeros.positive_tail_iff _).mpr (h B)

theorem first_log_product {f : ℝ → ℝ}
    (h : ∀ᶠ y in Filter.atTop, 0 < y → |f y| ≤ 1 / (Real.log y) ^ (1 : ℕ)) :
    ∀ᶠ y in Filter.atTop, 0 < y → |f y| * Real.log y ≤ 1 :=
  (Arta.Almanac.DirichletZeros.positive_tail_iff _).mpr
    ((first_log_power f).mpr ((Arta.Almanac.DirichletZeros.positive_tail_iff _).mp h))

theorem log_growth : Filter.Tendsto Real.log Filter.atTop Filter.atTop := Real.tendsto_log_atTop

/-- A bounded product with a growing positive factor squeezes the other factor to zero. -/
theorem squeeze_product {f g : ℝ → ℝ} (hg : Filter.Tendsto g Filter.atTop Filter.atTop)
    (h : ∀ᶠ y in Filter.atTop, 0 < y → |f y| * g y ≤ 1) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  apply squeeze_zero_norm' _ (hg.const_div_atTop (1 : ℝ))
  simpa only [Real.norm_eq_abs] using
    (product_bound_iff hg f).mp ((Arta.Almanac.DirichletZeros.positive_tail_iff _).mp h)

/-- The principal L-function at level one, with the pole removed. -/
theorem regularized_principal_zeta : entireL 𝟙₁ = Z₁ := by
  have heq (s : ℂ) (hs : s ≠ 1) : (s - 1) * riemannZeta s = Z₁ s := by
    rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.2 hs)]
  simpa [entireL, Function.update_eq_iff] using heq

theorem zeta_log_deriv_one : logDeriv Z₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
  simp [logDeriv]

/-- At level one the character average has just its principal term. -/
theorem mean_singleton (d : ℕ) [Fact d.Prime] (hz : entireL 𝟙₁ = Z₁)
    (hγ : logDeriv Z₁ 1 = (Real.eulerMascheroniConstant : ℂ)) :
    c(d, 1) = -1 - Real.eulerMascheroniConstant + (logDeriv (Lₑ(T(𝟙₁, d))) 1).re := by
  simp [logDerivMean, DirichletCharacter.level_one, hz, hγ]
  ring

/-- In the half-plane of absolute convergence, the logarithmic derivative
is the Dirichlet series of the character times the von Mangoldt function. -/
theorem mangoldt_character_series {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * (vonMangoldt n : ℂ)) s (-logDeriv χ.LFunction s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  rw [logDeriv_apply, ← neg_div, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

arta_plumbing "the von Mangoldt function and evaluation of arithmetic functions and characters"
  ArithmeticFunction.vonMangoldt, ArithmeticFunction.instFunLikeNat, MulChar.instFunLike

arta_plumbing "intervals of integers, restricted measures and punctured neighborhoods"
  Finset.Icc, MeasureTheory.Measure.restrict, nhdsWithin, Real.measurableSpace

arta_plumbing "the normed algebra and inner product of complex numbers"
  CommCStarAlgebra.toCStarAlgebra, CommCStarAlgebra.toNonUnitalCommCStarAlgebra,
  NonUnitalCommCStarAlgebra.toNonUnitalCStarAlgebra, instCommCStarAlgebraComplex,
  instInnerProductSpaceRealComplex, RCLike.toInnerProductSpaceReal, instIsDomain

end Arta.Almanac.PrimeWeights
