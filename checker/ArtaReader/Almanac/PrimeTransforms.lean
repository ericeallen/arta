import ArtaReader.Almanac.PrimeWeights
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! Finite sums and logarithmic derivatives for the prime transform of grh-lean
72fead10, New/Reduction/Zeros/PrimeError.lean.
Adapted from the readable edition, copyright 2026 Anthropic, PBC. -/

namespace Arta.Almanac.PrimeTransforms

arta_chunk

open ArithmeticFunction Finset Nat Real New
open Arta.Almanac.PrimeWeights

@[junk_condition] theorem index_nonzero_in_Ioc {a b n : ℕ} (hn : n ∈ Ioc a b) : n ≠ 0 :=
  ((Nat.zero_le a).trans_lt (mem_Ioc.1 hn).1).ne'

@[junk_condition] theorem cast_nonzero_in_Ioc {K : Type*} [AddMonoidWithOne K] [CharZero K]
    {a b n : ℕ} (hn : n ∈ Ioc a b) : (n : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (index_nonzero_in_Ioc hn)

@[junk_condition] theorem cast_positive_in_Ioc {a b n : ℕ} (hn : n ∈ Ioc a b) : (0 : ℝ) < n :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (index_nonzero_in_Ioc hn))

@[junk_condition] theorem cast_nonzero_in_Icc_from_one {K : Type*} [AddMonoidWithOne K] [CharZero K]
    {b n : ℕ} (hn : n ∈ Icc 1 b) : (n : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (mem_Icc.1 hn).1)

theorem subtract_difference {a b c k x : ℝ} (hk : k = b - c) (h : x = a - b + c) : x = a - k := by
  rw [h, hk]; ring

theorem one_lt_of_two_lt {x : ℝ} (h : 2 < x) : 1 < x := one_lt_two.trans h

theorem odd_of_seven_mod_eight {d : ℕ} (h : d % 8 = 7) : d % 2 = 1 := by omega

theorem harmonic_sum_zero : ∑ n ∈ Ioc 0 0, vonMangoldt n / n ≤ 2 * Real.log ((0 : ℕ) : ℝ) := by
  simp

theorem positive_abs_bound {x y : ℝ} (h : 0 ≤ x ∧ x ≤ y) : 0 ≤ x ∧ |x| ≤ y := by
  simpa only [abs_of_nonneg h.1] using h

theorem exp_positive (v : ℝ) : 0 < exp v := exp_pos v

theorem floor_below {y : ℝ} (hy : 0 ≤ y) : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy

theorem floor_below_integer {y : ℝ} {A : ℕ} (h : y ≤ A) : ⌊y⌋₊ ≤ A := Nat.floor_le_of_le h

theorem quotient_floor_bound {N n : ℕ} (hn : n ∈ Ioc 0 N) :
    (N : ℝ) / n ≤ 2 * (N / n : ℕ) := by
  obtain ⟨hn₀, hnN⟩ := mem_Ioc.1 hn
  have h₁ : (1 : ℝ) ≤ (N / n : ℕ) := by exact_mod_cast Nat.div_pos hnN hn₀
  have hlt : (N : ℝ) / n < (N / n : ℕ) + 1 := by
    simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
  linarith

theorem mangoldt_convolution (N : ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n * (N / n : ℕ) = ∑ n ∈ Ioc 0 N, Real.log n := by
  simp only [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta, log_apply]

theorem harmonic_sum_of_convolution {N : ℕ} (hN : N ≠ 0)
    (hf : ∀ n ∈ Ioc 0 N, (N : ℝ) / n ≤ 2 * (N / n : ℕ))
    (hc : ∑ n ∈ Ioc 0 N, vonMangoldt n * (N / n : ℕ) = ∑ n ∈ Ioc 0 N, Real.log n) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * (N / n : ℕ)) := by
        simp only [mul_sum, mul_div_left_comm (N : ℝ)]
        exact sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hf n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, Real.log n := by simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, hc]
    _ ≤ 2 * ∑ _n ∈ Ioc 0 N, Real.log N := by gcongr with n hn <;> simp_all [mem_Ioc]
    _ = N * (2 * Real.log N) := by simp [mul_left_comm]

theorem normalized_term {w y : ℝ} {n : ℕ} (r : ℕ) (hn : n ∈ Icc 1 ⌊y⌋₊) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (hw' : w ≤ 2 * n) : |w / n * n ^ r| ≤ 2 * y ^ r := by
  have hn' : (n : ℝ) ≤ y := (Nat.le_floor_iff hy).1 (mem_Icc.1 hn).2
  have hdiv : w / n ≤ 2 := div_le_of_le_mul₀ n.cast_nonneg zero_le_two hw'
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hw]
  gcongr

theorem normalize_sum {f : ℕ → ℝ} {r : ℕ} {y : ℝ} (hy : 0 < y)
    (h : ∀ n ∈ Icc 1 ⌊y⌋₊, |f n| ≤ 2 * y^r) (hn : (⌊y⌋₊ : ℝ) ≤ y) :
    |(∑ n ∈ Icc 1 ⌊y⌋₊, f n) / y ^ r| ≤ 2 * y := by
  rw [abs_div, abs_of_pos (pow_pos hy _), div_le_iff₀ (pow_pos hy _)]
  calc |∑ n ∈ Icc 1 ⌊y⌋₊, f n| ≤ ∑ _n ∈ Icc 1 ⌊y⌋₊, 2 * y ^ r :=
         (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
       _ = ⌊y⌋₊ * (2 * y ^ r) := by simp
       _ ≤ y * (2 * y ^ r) := mul_le_mul_of_nonneg_right hn (by positivity)
       _ = 2 * y * y^r := by ring

theorem principal_corrected_nonzero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | h₁ := eq_or_ne s 1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h₁]
      exact mul_ne_zero (sub_ne_zero.2 h₁)
        ((1 : DirichletCharacter ℂ N).LFunction_ne_zero_of_one_le_re (.inr h₁) hs)
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hs

@[fun_prop] theorem entire_analytic {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  · exact DirichletCharacter.differentiable_LFunction hχ

theorem mean_analytic {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ}
    (h : ∀ ψ : DirichletCharacter ℂ q, Lₑ(ψ) s ≠ 0 ∧ Lₑ(T(ψ, d)) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  unfold logDerivMean
  fun_prop (disch := first | exact (h _).1 | exact (h _).2) [logDeriv]

theorem analytic_log_at_nonzero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : entireL χ s ≠ 0) : AnalyticAt ℂ (logDeriv (entireL χ)) s :=
  (entire_analytic χ s).deriv.div (entire_analytic χ s) h

theorem mean_of_analytic_differences {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ}
    (ha : ∀ ψ : DirichletCharacter ℂ q, AnalyticAt ℂ (logDeriv (entireL ψ)) s ∧
      AnalyticAt ℂ (logDeriv (entireL (quadTwist ψ d))) s) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  unfold logDerivMean
  exact ((Finset.analyticAt_fun_sum univ fun ψ _ ↦ (ha ψ).2.sub (ha ψ).1).sub analyticAt_const).div_const

theorem bound_sum_differences {ι : Type*} [Fintype ι] {a b : ι → ℂ} {C : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ C) (hb : ∀ i, ‖b i‖ ≤ C) :
    ‖∑ i, (b i - a i)‖ ≤ Fintype.card ι * (2*C) :=
  (norm_sum_le_of_le univ fun i _ ↦ norm_sub_le_of_le (hb i) (ha i)).trans_eq
    (by simp [← two_mul])

theorem normalized_difference_bound {w : ℂ} {q : ℕ} [NeZero q] {C : ℝ} (hw : ‖w‖ ≤ C) :
    ‖(w - 1) / q.totient‖ ≤ C + 1 := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (mod_cast Nat.totient_pos.2 (NeZero.pos q))).trans
    (norm_sub_le_of_le hw norm_one.le)

theorem remainder_measurable (d q : ℕ) [Fact d.Prime] [NeZero q] :
    Measurable fun v : ℝ ↦ primeRemainder d q (exp v) := by
  fun_prop [primeRemainder, lambdaKSum]

section Characters

open DirichletCharacter _root_.Complex ArithmeticFunction.vonMangoldt

arta_plumbing "decidable equality of characters on a finite modulus" FunLike.toDecidableEq

@[junk_condition] theorem shift_nonzero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
  sub_ne_zero.2 (ne_of_apply_ne re hs.ne')

/- The twist and principal-character identities are from Lib/Analytic/EntireLFunction.lean:44–69,
143–161. They use character orthogonality and the logarithmic derivative at Re(s) > 1. -/
private theorem twist_at_integer {q d : ℕ} [Fact d.Prime] (χ : DirichletCharacter ℂ q) (n : ℤ) :
    quadTwist χ d n = χ n * legendreSym d n := by
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (algebraMap ℤ ℂ) n from rfl]
  by_cases h : IsCoprime n (q*d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h, changeLevel_eq_cast_of_dvd' _ _ h]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h, zero_eq_mul, apply_eq_zero_iff, apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h

theorem twist_nonprincipal {q d : ℕ} [Fact d.Prime] (hd : d ≠ 2) (hc : q.Coprime d)
    (χ : DirichletCharacter ℂ q) : quadTwist χ d ≠ 1 := by
  intro hone
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn : n ≡ 1 [MOD q]), (hdn : n ≡ u.val [MOD d])⟩ := chineseRemainder hc 1 u.val
  have hnq : (n : ZMod q) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn
  have hnd : (n : ZMod d) = u := by simpa [← ZMod.natCast_eq_natCast_iff] using hdn
  have hval : quadTwist χ d n = -1 := by
    simpa [hnq, legendreSym, hnd, hu] using twist_at_integer (d := d) χ n
  have hsq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by simp [← MulChar.mul_apply, hone]
  norm_num [hval] at hsq

theorem character_orthogonality (d q : ℕ) [Fact d.Prime] [NeZero q] (n : ℕ) :
    (Λₖ(n, d, q) : ℂ) = (∑ χ : DirichletCharacter ℂ q,
      (χ n - T(χ, d) n) * (vonMangoldt n : ℂ)) / q.totient := by
  have ht (χ : DirichletCharacter ℂ q) : T(χ, d) n = χ n * legendreSym d n :=
    mod_cast twist_at_integer (d := d) χ n
  have hk : chiK d n = legendreSym d n := by simp [chiK, legendreSym]
  simp [lambdaKResidueClass, hk, residueClass_apply, ht, sub_mul, sum_sub_distrib, ← sum_mul, field]

theorem character_pole {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s = (if χ = 1 then 1 else 0) / (s-1) - logDeriv (entireL χ) s := by
  have h₁ : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have hL := χ.LFunction_ne_zero_of_one_le_re (.inr h₁) hs.le
  simp only [entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · simp only [↓reduceIte]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one N h₁,
        LFunctionTrivChar₁, Function.update_of_ne h₁, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 h₁]
    ring
  · simp [hχ]

/-- For each character ψ, the series of ψΛ minus that of its twist. The twist is not principal,
so only ψ itself can contribute a pole. -/
theorem character_difference_series {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ}
    (ht : ∀ ψ : DirichletCharacter ℂ q, T(ψ, d) ≠ 1)
    (hL : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      LSeriesHasSum (fun n : ℕ ↦ χ n * (vonMangoldt n : ℂ)) s (-logDeriv χ.LFunction s))
    (hpole : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      -logDeriv χ.LFunction s = (if χ = 1 then 1 else 0) / (s-1) - logDeriv (entireL χ) s) :
    ∀ ψ : DirichletCharacter ℂ q, LSeriesHasSum (fun n : ℕ ↦ (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ)) s
      ((if ψ = 1 then 1 else 0) / (s-1) + (D(T(ψ, d), s) - D(ψ, s))) := by
  intro ψ
  convert (hL q ψ).sub (hL (q*d) (T(ψ, d))) using 1
  · funext n
    simp [sub_mul]
  · rw [hpole q ψ, hpole (q*d) (T(ψ, d)), ite_eq_right (ht ψ)]
    ring

/-- Summing the character series over ψ: the pole terms add to the single term 1/(s − 1). -/
theorem sum_character_series {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ}
    (h : ∀ ψ : DirichletCharacter ℂ q,
      LSeriesHasSum (fun n : ℕ ↦ (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ)) s
        ((if ψ = 1 then 1 else 0) / (s-1) + (D(T(ψ, d), s) - D(ψ, s)))) :
    LSeriesHasSum (fun n : ℕ ↦ ∑ ψ : DirichletCharacter ℂ q, (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ))
      s (1 / (s-1) + ∑ ψ : DirichletCharacter ℂ q, (D(T(ψ, d), s) - D(ψ, s))) := by
  convert LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h ψ using 1
  · funext n
    simp [Finset.sum_apply]
  · simp [sum_add_distrib, ite_div]

/-- Orthogonality and the summed series give the Dirichlet series of the weights; the rest is the
definition of G and field algebra. -/
theorem mean_of_character_series {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ} (hs : 1 < s.re)
    (hw : ∀ n : ℕ, (Λₖ(n, d, q) : ℂ) = (∑ ψ : DirichletCharacter ℂ q,
      (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ)) / q.totient)
    (hsum : LSeriesHasSum
      (fun n : ℕ ↦ ∑ ψ : DirichletCharacter ℂ q, (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ))
      s (1 / (s-1) + ∑ ψ : DirichletCharacter ℂ q, (D(T(ψ, d), s) - D(ψ, s)))) :
    A(s, d, q) = s / (q.totient * (s-1)) + G(s, d, q) := by
  have hcoeff (n : ℕ) : (Λₖ(n, d, q) : ℂ) = ((q.totient : ℂ)⁻¹ • fun n : ℕ ↦
      ∑ ψ : DirichletCharacter ℂ q, (ψ n - T(ψ, d) n) * (vonMangoldt n : ℂ)) n := by
    rw [hw]
    simp [div_eq_inv_mul]
  have hs₁ := shift_nonzero_of_one_lt_re hs
  rw [LSeries_congr (fun _ ↦ hcoeff _), (hsum.smul (q.totient : ℂ)⁻¹).LSeries_eq, logDerivMean]
  field

end Characters

section PartialSummation

open _root_.Complex Filter MeasureTheory
open scoped Asymptotics

theorem shift_weight_series (w : ℕ → ℝ) (r : ℕ) (s : ℂ) :
    LSeries (fun n ↦ (w n : ℂ)) s =
      LSeries (fun n : ℕ ↦ (w n : ℂ) / n * n^r) (s+r-1) := by
  refine tsum_congr fun n ↦ ?_
  obtain rfl | hn := eq_or_ne n 0 <;> simp [cpow_sub, cpow_add, field, *]

theorem coefficient_growth (d q r : ℕ) [Fact d.Prime]
    (hw : ∀ n, 0 ≤ Λₖ(n, d, q)) (hg : ∀ v : ℝ, |S(r, Real.exp v, d, q)| ≤ 2 * Real.exp v) :
    (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖(Λₖ(k, d, q) : ℂ) / k * k^r‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1+r : ℝ)) := by
  refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hg (Real.log n)
  rw [Real.exp_log hp] at h
  simpa [abs_of_nonneg, hw, lambdaKSum, hn, div_le_iff₀, abs_div, Real.rpow_add, field] using h

theorem integrate_shifted_weights {d q r : ℕ} [Fact d.Prime] {s : ℂ} (hs : 2 < s.re)
    (hg : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖(Λₖ(k, d, q) : ℂ) / k * k^r‖) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1+r : ℝ))) :
    LSeries (fun n : ℕ ↦ (Λₖ(n, d, q) : ℂ) / n * n^r) (s+r-1) =
      (s+r-1) * ∫ v : ℝ in Set.Ioi 0, S(r, Real.exp v, d, q) * Complex.exp ((1-s)*v) := by
  let f (n : ℕ) : ℂ := (Λₖ(n, d, q) : ℂ) / n * n^r
  have hr : 1 + (r : ℝ) < (s+r-1).re := by linarith [show (s+r-1).re = s.re+r-1 by simp]
  have hsub (v : ℝ) :
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, f k) * (Real.exp v : ℂ)^(-(s+r-1+1))) =
        S(r, Real.exp v, d, q) * Complex.exp ((1-s)*v) := by
    simp [f, lambdaKSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  rw [LSeries_eq_mul_integral' f (by positivity) hr hg]
  simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, hsub]

end PartialSummation

section Laplace

open _root_.Complex MeasureTheory

theorem sum_measurable (d q r : ℕ) [Fact d.Prime] :
    Measurable fun v : ℝ ↦ S(r, Real.exp v, d, q) := by fun_prop [lambdaKSum]

@[junk_condition] theorem mean_denominator_nonzero (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    (q.totient : ℂ) * (s - 1) ≠ 0 :=
  mul_ne_zero (totient_cast_nonzero q) (shift_nonzero_of_one_lt_re hs)

@[junk_condition] theorem shift_nonzero {s : ℂ} (hs : 2 < s.re) : s - 1 ≠ 0 :=
  shift_nonzero_of_one_lt_re (by linarith)

@[junk_condition] theorem argument_nonzero {s : ℂ} (hs : 2 < s.re) : s ≠ 0 :=
  ne_zero_of_re_pos (by linarith)

@[junk_condition] theorem shifted_power_nonzero {s : ℂ} (k : ℕ) (hs : 2 < s.re) : (s - 1)^k ≠ 0 :=
  pow_ne_zero k (shift_nonzero hs)

@[junk_condition] theorem shifted_moment_integrable {s : ℂ} (k : ℕ) (hs : 2 < s.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ)^k * Complex.exp ((1-s)*t)) (volume.restrict (Set.Ioi 0)) := by
  simpa only [neg_sub] using laplace_moment_integrable (s := s-1) k (by simp; linarith)

@[junk_condition] theorem argument_shift_nonzero {s : ℂ} (hs : 2 < s.re) : s * (s - 1) ≠ 0 :=
  mul_ne_zero (argument_nonzero hs) (shift_nonzero hs)

@[junk_condition] theorem first_moment_integrable {s : ℂ} (hs : 2 < s.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) * Complex.exp ((1-s)*t)) (volume.restrict (Set.Ioi 0)) := by
  simpa using shifted_moment_integrable 1 hs

@[junk_condition] theorem zeroth_moment_integrable {s : ℂ} (hs : 2 < s.re) :
    Integrable (fun t : ℝ ↦ Complex.exp ((1-s)*t)) (volume.restrict (Set.Ioi 0)) := by
  simpa using shifted_moment_integrable 0 hs

theorem shifted_moment {s : ℂ} (hs : 2 < s.re) (k : ℕ)
    (h : ∀ {z : ℂ}, 0 < z.re → ∀ n : ℕ,
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ)^n * Complex.exp (-z*t)) = (n.factorial : ℂ) / z^(n+1)) :
    (∫ v : ℝ in Set.Ioi 0, (v : ℂ)^k * Complex.exp ((1-s)*v)) = k.factorial / (s-1)^(k+1) := by
  simpa only [neg_sub] using h (z := s-1) (by simp; linarith) k

/-- The moments at k = 1 and k = 0, in the form the transform of the remainder uses. -/
theorem first_moments {s : ℂ}
    (h : ∀ k : ℕ, (∫ v : ℝ in Set.Ioi 0, (v : ℂ)^k * Complex.exp ((1-s)*v)) =
      k.factorial / (s-1)^(k+1)) :
    (∫ v : ℝ in Set.Ioi 0, (v : ℂ) * Complex.exp ((1-s)*v)) = 1 / (s-1)^2 ∧
      (∫ v : ℝ in Set.Ioi 0, Complex.exp ((1-s)*v)) = 1 / (s-1) := by
  have h₁ := h 1
  have h₀ := h 0
  simp only [pow_one, pow_zero, one_mul, Nat.factorial, Nat.cast_one, Nat.succ_eq_add_one,
    zero_add, mul_one] at h₁ h₀
  exact ⟨h₁, h₀⟩

/-- The transform of the remainder is the combination of the transforms of its four terms. The
moments are nonzero, so v and the constant are integrable against the kernel. -/
theorem split_remainder_transform {d q : ℕ} [Fact d.Prime] [NeZero q] {s : ℂ} (hs : 2 < s.re)
    (hR : ∀ x : ℝ, New.primeRemainder d q x =
      S(0, x, d, q) - S(1, x, d, q) - Real.log x / q.totient - c(d, q))
    (hi : ∀ r : ℕ, IntegrableOn (fun v : ℝ ↦ S(r, Real.exp v, d, q) * Complex.exp ((1-s)*v))
      (Set.Ioi 0))
    (hm : (∫ v : ℝ in Set.Ioi 0, (v : ℂ) * Complex.exp ((1-s)*v)) = 1 / (s-1)^2 ∧
      (∫ v : ℝ in Set.Ioi 0, Complex.exp ((1-s)*v)) = 1 / (s-1)) :
    (∫ v : ℝ in Set.Ioi 0, New.primeRemainder d q (Real.exp v) * Complex.exp ((1-s)*v)) =
      (∫ v : ℝ in Set.Ioi 0, S(0, Real.exp v, d, q) * Complex.exp ((1-s)*v)) -
        (∫ v : ℝ in Set.Ioi 0, S(1, Real.exp v, d, q) * Complex.exp ((1-s)*v)) -
        (∫ v : ℝ in Set.Ioi 0, (v : ℂ) * Complex.exp ((1-s)*v)) / q.totient -
        c(d, q) * ∫ v : ℝ in Set.Ioi 0, Complex.exp ((1-s)*v) := by
  have hs₁ := shift_nonzero hs
  have hP₁ : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * Complex.exp ((1-s)*v)) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hm.1, hs₁])
  have hP₀ : IntegrableOn (fun v : ℝ ↦ Complex.exp ((1-s)*v)) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hm.2, hs₁])
  have hF₀ := hi 0
  have hF₁ := hi 1
  have hsplit (v : ℝ) : New.primeRemainder d q (Real.exp v) * Complex.exp ((1-s)*v) =
      S(0, Real.exp v, d, q) * Complex.exp ((1-s)*v) - S(1, Real.exp v, d, q) * Complex.exp ((1-s)*v) -
        (q.totient : ℂ)⁻¹ * ((v : ℂ) * Complex.exp ((1-s)*v)) -
        (c(d, q) : ℂ) * Complex.exp ((1-s)*v) := by
    rw [hR]
    simp [Real.log_exp, field]
  unfold IntegrableOn at hF₀ hF₁ hP₁ hP₀
  simp (disch := fun_prop) only [hsplit, integral_sub, integral_const_mul]
  ring

/-- The transform at r = 0 is the Dirichlet series divided by s − 1. -/
@[elab_without_expected_type]
theorem transform_at_zero {s X : ℂ} {I : ℕ → ℂ} (hs : 2 < s.re)
    (h : ∀ r : ℕ, (s + r - 1) * I r = X) : I 0 = X / (s-1) := by
  rw [← h 0]
  field_simp [shift_nonzero hs]
  simp

/-- The transform at r = 1 is the Dirichlet series divided by s. -/
@[elab_without_expected_type]
theorem transform_at_one {s X : ℂ} {I : ℕ → ℂ} (hs : 2 < s.re)
    (h : ∀ r : ℕ, (s + r - 1) * I r = X) : I 1 = X / s := by
  rw [← h 1]
  field_simp [argument_nonzero hs]
  simp

/-- The term s/(φ(q)(s − 1)) of the two transforms cancels the double pole of v/φ(q). -/
theorem cancel_double_pole (q : ℕ) [NeZero q] {s G : ℂ} (hs : 2 < s.re) :
    (s / (q.totient * (s-1)) + G) / (s-1) - (s / (q.totient * (s-1)) + G) / s -
      1 / (s-1)^2 / q.totient = G / (s * (s-1)) := by
  have := shift_nonzero hs
  have := argument_nonzero hs
  have := totient_cast_nonzero (K := ℂ) q
  field

/-- Substitute the transforms and the moments into the split, then cancel the double pole. -/
theorem combine_transforms {I a b m₁ m₀ X G n c s : ℂ} (hs : 2 < s.re)
    (hI : I = a - b - m₁ / n - c * m₀) (hab : a = X / (s-1) ∧ b = X / s)
    (hm : m₁ = 1 / (s-1)^2 ∧ m₀ = 1 / (s-1))
    (hX : X / (s-1) - X / s - 1 / (s-1)^2 / n = G / (s * (s-1))) :
    I = (G / s - c) / (s-1) := by
  have := shift_nonzero hs
  have := argument_nonzero hs
  rw [hI, hab.1, hab.2, hm.1, hm.2, hX]
  field

end Laplace

section ZeroFree

open _root_.Complex Filter

/-- The quotient used on the zero-free strip. Its value at zero is outside the eventual strip. -/
scoped notation "J(" s ", " d ", " q ")" =>
  junk_ok "For ℓ ≥ 2 the strip has Re s ≥ 1/2. The quotient and its derivative there only use values away from zero."
    (G(s, d, q) / s)

theorem uniform_character_tail {q : ℕ} [NeZero q] {P : DirichletCharacter ℂ q → ℝ → Prop}
    (h : ∀ χ, ∀ᶠ ℓ in atTop, P χ ℓ) : ∀ᶠ ℓ : ℝ in atTop, 0 < ℓ → ∀ χ, P χ ℓ :=
  (Arta.Almanac.DirichletZeros.positive_tail_iff _).mpr (eventually_all.2 h)

theorem character_count_nonneg (q : ℕ) [NeZero q] : 0 ≤ N(q) := Nat.cast_nonneg _

theorem differentiable_quotient {G : ℂ → ℂ} {s : ℂ} (ha : AnalyticAt ℂ G s) (hs : s ≠ 0) :
    DifferentiableAt ℂ (fun z ↦ G z / z) s :=
  ha.differentiableAt.fun_div differentiableAt_id hs

theorem narrower_strip {ℓ : ℝ} {s : ℂ} (hℓ : 2 ≤ ℓ) (hs : 1 - 1 / ℓ^26 ≤ s.re) :
    1 - 1 / ℓ^25 ≤ s.re ∧ 1 / 2 ≤ s.re := by
  have h₁ := one_le_two.trans hℓ
  have hpow : 2 ≤ ℓ^25 := hℓ.trans (le_self_pow₀ h₁ (by simp))
  constructor
  · linarith [one_div_pow_le_one_div_pow_of_le h₁ (show 25 ≤ 26 by norm_num)]
  · linarith [one_div_le_one_div_of_le two_pos hpow,
      one_div_pow_le_one_div_pow_of_le h₁ (show 25 ≤ 26 by norm_num)]

theorem absorb_character_count {N ℓ : ℝ} {s g : ℂ} (hN : 0 ≤ N) (hl : 8*N+2 ≤ ℓ)
    (hs : 1/2 ≤ s.re) (hg : ‖g‖ ≤ N * (2 * (2 * ℓ^25)) + 1) : ‖g / s‖ ≤ ℓ^26 := by
  have h₁ : 1 ≤ ℓ := by linarith
  calc ‖g / s‖ ≤ (N * (2 * (2 * ℓ^25)) + 1) / (1/2) := by
         grw [norm_div, hg, ← re_le_norm s, ← hs]
       _ ≤ (8*N+2) * ℓ^25 := by linarith [one_le_pow₀ h₁ (n := 25)]
       _ ≤ ℓ^26 := by grw [hl, pow_succ' ℓ 25]

theorem common_strip {ι : Type*} {P Q : ι → ℝ → ℂ → Prop} {R : ℝ → ℂ → Prop} {N : ℝ} (hN : 0 ≤ N)
    (hp : ∀ᶠ ℓ : ℝ in atTop, 0 < ℓ → ∀ i s, 1-1/ℓ^25 ≤ re s → ‖s‖ ≤ Real.exp ℓ → P i ℓ s)
    (hq : ∀ᶠ ℓ : ℝ in atTop, 0 < ℓ → ∀ i s, 1-1/ℓ^25 ≤ re s → ‖s‖ ≤ Real.exp ℓ → Q i ℓ s)
    (h : ∀ ℓ s, 8*N+2 ≤ ℓ → 1/2 ≤ re s → (∀ i, P i ℓ s) → (∀ i, Q i ℓ s) → R ℓ s) :
    ∀ᶠ ℓ : ℝ in atTop, 0 < ℓ → ∀ s : ℂ, 1-1/ℓ^26 ≤ re s → ‖s‖ ≤ Real.exp ℓ → R ℓ s := by
  filter_upwards [hp, hq, eventually_ge_atTop (8*N+2)] with ℓ hP hQ hℓ hpos s hs hn
  obtain ⟨hs', hh⟩ := narrower_strip (by linarith : 2 ≤ ℓ) hs
  exact h ℓ s hℓ hh (fun i ↦ hP hpos i s hs' hn) (fun i ↦ hQ hpos i s hs' hn)

end ZeroFree

section Residues

open _root_.Complex Filter _root_.Topology

theorem real_part_at_one : 1 ≤ (1 : ℂ).re := le_rfl

@[fun_prop] theorem entire_meromorphic {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    MeromorphicAt (entireL χ) s := (entire_analytic χ s).meromorphicAt

theorem transform_meromorphic (d q : ℕ) [Fact d.Prime] [NeZero q] (c : ℂ) :
    Meromorphic (fun s : ℂ ↦ (logDerivMean d q s / s - c) / (s-1)) := by
  intro s
  fun_prop [logDerivMean, logDeriv]

theorem complex_one_ne_zero : (1 : ℂ) ≠ 0 := one_ne_zero

theorem numerator_zero {a b : ℂ} (h : b = a) : a / 1 - b = 0 :=
  sub_eq_zero.mpr ((div_one a).trans h.symm)

theorem numerator_analytic {G : ℂ → ℂ} {s c : ℂ} (hG : AnalyticAt ℂ G s) (hs : s ≠ 0) :
    AnalyticAt ℂ (fun z ↦ G z / z - c) s := (hG.div analyticAt_id hs).sub analyticAt_const

theorem limit_of_eq {f : ℂ → ℂ} {l : Filter ℂ} {u v : ℂ}
    (he : u = v) (ht : Tendsto f l (𝓝 u)) : Tendsto f l (𝓝 v) := he ▸ ht

theorem removable_residue {F : ℂ → ℂ} (h : AnalyticAt ℂ F 1) (hz : F 1 = 0) :
    Tendsto (fun z ↦ (z-1) * (F z / (z-1))) (𝓝[≠] 1) (𝓝 0) := by
  have hF : Tendsto F (𝓝[≠] 1) (𝓝 0) := by simpa [hz] using h.continuousAt.continuousWithinAt.tendsto
  exact hF.congr' (eventually_nhdsWithin_of_forall fun z h₁ ↦ (mul_div_cancel₀ (F z) (sub_ne_zero.2 h₁)).symm)

theorem divide_residue {f : ℂ → ℂ} {m κ ρ : ℂ} (h₀ : ρ ≠ 0) (h₁ : ρ ≠ 1)
    (ht : Tendsto (fun z ↦ (z-ρ) * f z) (𝓝[≠] ρ) (𝓝 m)) :
    Tendsto (fun z ↦ (z-ρ) * ((f z / z - κ) / (z - 1))) (𝓝[≠] ρ) (𝓝 (m / ρ / (ρ-1))) := by
  have hi : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((ht.div hi h₀).sub ((hi.sub_const ρ).mul_const κ)).div
    (hi.sub_const 1) (sub_ne_zero.2 h₁))
  simp only [sub_self, zero_mul, sub_zero] at h
  convert h using 2 with z
  change (z-ρ) * ((f z / z - κ) / (z-1)) = (((z-ρ) * f z / z) - (z-ρ) * κ) / (z-1)
  ring

theorem difference_residue {f g : ℂ → ℂ} {v w ρ : ℂ}
    (hf : Tendsto (fun z ↦ (z-ρ) * f z) (𝓝[≠] ρ) (𝓝 v))
    (hg : Tendsto (fun z ↦ (z-ρ) * g z) (𝓝[≠] ρ) (𝓝 w)) :
    Tendsto (fun z ↦ (z-ρ) * (f z - g z)) (𝓝[≠] ρ) (𝓝 (v-w)) := by
  simpa only [mul_sub] using hf.sub hg

theorem average_residues {d q : ℕ} [Fact d.Prime] [NeZero q] {ρ : ℂ}
    (h : ∀ ψ : DirichletCharacter ℂ q, Tendsto (fun z ↦ (z-ρ) *
      (D(T(ψ, d), z) - D(ψ, z))) (𝓝[≠] ρ) (𝓝 (ord(T(ψ, d), ρ) - ord(ψ, ρ)))) :
    Tendsto (fun z ↦ (z-ρ) * G(z, d, q)) (𝓝[≠] ρ) (𝓝 (μ(ρ, d, q))) := by
  have hsub : Tendsto (fun z : ℂ ↦ z-ρ) (𝓝[≠] ρ) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have heq (z : ℂ) : (z-ρ) * G(z, d, q) =
      (∑ ψ : DirichletCharacter ℂ q, (z-ρ) * (D(T(ψ, d), z) - D(ψ, z)) - (z-ρ)) / q.totient := by
    simp [logDerivMean, ← mul_sum, field]
  simpa only [heq, sub_zero] using ((tendsto_finsetSum univ fun ψ _ ↦ h ψ).sub hsub).div_const (q.totient : ℂ)

theorem signed_residue {d q : ℕ} [Fact d.Prime] [NeZero q] {ρ : ℂ} (h₁ : ρ ≠ 1) :
    μ(ρ, d, q) / ρ / (ρ-1) = res(ρ, d, q) := by
  simp only [sum_sub_distrib]
  field [sub_ne_zero.2 h₁, sub_ne_zero.2 h₁.symm]

@[junk_condition] theorem residue_denominator_nonzero {ρ : ℂ} (h₀ : ρ ≠ 0) (h₁ : ρ ≠ 1) :
    ρ * (1-ρ) ≠ 0 := mul_ne_zero h₀ (sub_ne_zero.2 h₁.symm)

theorem continue_real_part {F : ℂ → ℂ} (h : AnalyticOnNhd ℂ F (Complex.ofReal '' Set.Ici 1))
    (hr : ∀ x : ℝ, 2 < x → (F x).im = 0) :
    Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (Set.Ici 1) :=
  h.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
    (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono hr)

theorem analytic_on_real_ray {G : ℂ → ℂ} {c : ℂ} (h : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ G s) :
    AnalyticOnNhd ℂ (fun s ↦ G s / s - c) (Complex.ofReal '' Set.Ici 1) := by
  rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
  exact numerator_analytic (h _ (by simpa)) (ofReal_ne_zero.2 (by positivity))

theorem transform_real_on_ray {E : ℝ → ℝ} {F : ℂ → ℂ}
    (h : ∀ s : ℂ, 2 < s.re →
      (∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1-s)*v)) = F s / (s-1)) :
    ∀ x : ℝ, 2 < x → (F x).im = 0 := by
  intro x hx
  have heq : F x = (∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1-x : ℂ)*v)) * (x-1) := by
    rw [h _ (by simpa), div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x-1).ne')]
  rw [heq]
  norm_cast

theorem real_mean_value {G : ℂ → ℂ}
    (h : Set.EqOn (fun x : ℝ ↦ (G x / x - (G 1).re).im) 0 (Set.Ici 1)) :
    ((G 1).re : ℂ) = G 1 := Complex.ext (ofReal_re _) (by simpa [eq_comm] using h Set.self_mem_Ici)

end Residues

theorem log_variable_bound {v : ℝ} (hv : 0 ≤ v) (q : ℕ) [NeZero q] :
    |v / q.totient| ≤ exp v := by
  rw [abs_of_nonneg (by positivity)]
  linarith [div_le_self hv (mod_cast Nat.totient_pos.2 (NeZero.pos q) : (1 : ℝ) ≤ q.totient),
    add_one_le_exp v]

theorem remainder_triangle (d q : ℕ) [Fact d.Prime] [NeZero q] (v : ℝ) :
    |primeRemainder d q (exp v)| ≤ |S(0, exp v, d, q)| + |S(1, exp v, d, q)| +
      |v / q.totient| + |c(d, q)| := by
  rw [primeRemainder, log_exp]
  grw [abs_sub, abs_sub, abs_sub]

theorem sum_growth_bounds {v r u w l c : ℝ} (hv : 0 ≤ v)
    (hr : |r| ≤ |u| + |w| + |l| + |c|)
    (hu : |u| ≤ 2 * exp v) (hw : |w| ≤ 2 * exp v) (hl : |l| ≤ exp v) :
    |r| ≤ (|c| + 5) * exp v := by
  linarith [le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]

theorem reciprocal_part {z : ℝ} (hz : 0 < z) {n : ℕ} (hn : n ∈ Icc 1 ⌊z⌋₊) :
    (1 / (n : ℝ) - 1/z)⁺ = 1/n - 1/z := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.1 hn).1
  exact posPart_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hp
    ((Nat.le_floor_iff hz.le).1 (mem_Icc.1 hn).2)))

theorem reciprocal_part_zero {z : ℝ} (hz : 0 < z) {n A : ℕ} (hn : n ∈ Ioc ⌊z⌋₊ A) :
    (1 / (n : ℝ) - 1/z)⁺ = 0 :=
  posPart_of_nonpos (sub_nonpos.2 (one_div_le_one_div_of_le hz
    (Nat.lt_of_floor_lt (mem_Ioc.1 hn).1).le))

theorem extend_weight_sum {d q A : ℕ} [Fact d.Prime] [NeZero q] {z : ℝ} (hz : 0 < z)
    (hA : ⌊z⌋₊ ≤ A) (hin : ∀ n ∈ Icc 1 ⌊z⌋₊, (1/(n : ℝ) - 1/z)⁺ = 1/n - 1/z)
    (hout : ∀ n ∈ Ioc ⌊z⌋₊ A, (1/(n : ℝ) - 1/z)⁺ = 0) :
    primeRemainder d q z = (∑ n ∈ Icc 1 A, Λₖ(n, d, q) * (1/n - 1/z)⁺) -
      Real.log z / q.totient - c(d, q) := by
  simp only [primeRemainder, lambdaKSum, sum_div, ← sum_sub_distrib, sub_left_inj]
  refine sum_subset_zero_on_sdiff (Icc_subset_Icc_right hA) (fun n hn ↦ ?_) fun n hn ↦ ?_
  · rw [hout n (by grind), mul_zero]
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.1 hn).1
    rw [hin n hn]
    simp [field, hn₀.ne']

theorem rescale_positive_part {A z : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    (A/n - A/z)⁺ = A * (1/n - 1/z : ℝ)⁺ := by
  simp [posPart_def, mul_max_of_nonneg, hA, mul_sub, div_eq_mul_inv]

theorem scale_summands {w : ℕ → ℝ} {A : ℕ} {z : ℝ} (hz : 0 < z) (hA : z ≤ A)
    (h : ∀ n ∈ Icc 1 A, (A / n - A / z : ℝ)⁺ = A * (1/n - 1/z : ℝ)⁺) :
    (∑ n ∈ Icc 1 A, w n * (1/n - 1/z)⁺) =
      ∑ n ∈ Icc 1 A, w n * (A/n - A/z)⁺ / A := by
  have hA₀ : (A : ℝ) ≠ 0 := (hz.trans_le hA).ne'
  apply sum_congr rfl
  intro n hn
  rw [h n hn]
  field_simp

theorem residue_at_one (d q : ℕ) [Fact d.Prime] [NeZero q] : res(1, d, q) = 0 := by simp

end Arta.Almanac.PrimeTransforms
