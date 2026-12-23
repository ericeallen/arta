import ArtaReader.Almanac.PrimeWeights
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.AbelSummation

/-! Abel summation and integral estimates for the weighted count, as used in
grh-lean 72fead10, New/Reduction/Zeros/PrimeNumberTheorem.lean:39–146.
Adapted from the readable edition, copyright 2026 Anthropic, PBC. -/

namespace Arta.Almanac.PrimeCounting

arta_chunk

open Finset MeasureTheory Real New
open scoped ArithmeticFunction.vonMangoldt
open Arta.Almanac.PrimeWeights

theorem chebyshev_sum (z : ℝ) : ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n = Chebyshev.psi z :=
  (Chebyshev.psi_eq_sum_Icc z).symm

theorem chebyshev_estimate {z : ℝ} (hz : 0 ≤ z) : Chebyshev.psi z ≤ (log 4 + 4) * z :=
  Chebyshev.psi_le_const_mul_self hz

theorem chebyshev_constant {z : ℝ} (hz : 0 ≤ z) : (log 4 + 4) * z ≤ 6 * z :=
  mul_le_mul_of_nonneg_right (by linarith [log_four_eq, log_two_lt_d9]) hz

theorem sum_weight_bound {f g : ℕ → ℝ} (I : Finset ℕ) {x : ℝ}
    (hf : ∀ n, f n ≤ 2 * g n) (hg : ∑ n ∈ I, g n ≤ x) : ∑ n ∈ I, f n ≤ 2 * x := by
  calc ∑ n ∈ I, f n ≤ ∑ n ∈ I, 2 * g n := sum_le_sum fun n _ ↦ hf n
       _ = 2 * ∑ n ∈ I, g n := (mul_sum ..).symm
       _ ≤ _ := by linarith

theorem divide_by_at_least_one {c t : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    0 ≤ t / c ∧ t / c ≤ t := ⟨div_nonneg ht (by linarith), div_le_self ht hc⟩

theorem count_minus_linear {w t c : ℝ} (hw : 0 ≤ w) (hwt : w ≤ 2 * (6*t))
    (hc : 0 ≤ c ∧ c ≤ t) : |w - c| ≤ 13 * t := by
  calc |w-c| ≤ |w| + |c| := abs_sub _ _
       _ ≤ _ := by rw [abs_of_nonneg hw, abs_of_nonneg hc.1]; linarith [hc.2]

theorem sum_nonnegative (I : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    0 ≤ ∑ n ∈ I, f n := sum_nonneg fun n _ ↦ hf n

private theorem square_ne_zero {y z t : ℝ} (hy : 1 ≤ y) (ht : t ∈ Set.Icc y z) : t ^ 2 ≠ 0 := by
  positivity [hy.trans ht.1]

@[junk_condition] theorem square_ne_zero_on_interval {y z t : ℝ}
    (hy : 1 ≤ y) (hyz : y ≤ z) (ht : t ∈ Set.uIcc y z) : t ^ 2 ≠ 0 :=
  square_ne_zero hy (Set.uIcc_of_le hyz ▸ ht)

@[junk_condition] theorem square_ne_zero_from_one {z t : ℝ}
    (hz : 1 ≤ z) (ht : t ∈ Set.uIcc 1 z) : t^2 ≠ 0 :=
  square_ne_zero_on_interval le_rfl hz ht

@[junk_condition] theorem square_ne_zero_above_one {y t : ℝ} (ht : t ∈ Set.Ioc 1 y) :
    t ^ 2 ≠ 0 := by positivity [ht.1]

theorem partial_sum_integrable (f : ℕ → ℝ) {y z : ℝ} (hy : 1 ≤ y) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, f n) (Set.Icc y z) :=
  integrableOn_mul_sum_Icc _ (zero_le_one.trans hy)
    (ContinuousOn.integrableOn_Icc ((continuousOn_id.pow 2).inv₀ (fun _ ht ↦ square_ne_zero hy ht)))

theorem linear_term_integrable {y z : ℝ} (hy : 1 ≤ y) (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t / c / t ^ 2) (Set.Icc y z) :=
  ContinuousOn.integrableOn_Icc ((continuousOn_id.div_const c).div (continuousOn_id.pow 2)
    (fun _ ht ↦ square_ne_zero hy ht))

@[junk_condition] theorem linear_interval_integrable {y : ℝ} (hy : 1 ≤ y) (c : ℝ) :
    IntervalIntegrable (fun t ↦ t/c/t^2) volume 1 y :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hy).2 (linear_term_integrable le_rfl c)

@[junk_condition] theorem count_interval_integrable (w : ℕ → ℝ) {y : ℝ} (hy : 1 ≤ y) :
    IntervalIntegrable (fun t ↦ (∑ n ∈ Icc 0 ⌊t⌋₊, w n) / t^2) volume 1 y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
  simpa only [div_eq_inv_mul] using partial_sum_integrable (z := y) w (le_refl (1 : ℝ))

@[junk_condition] theorem count_integrable_on (w : ℕ → ℝ) {y : ℝ} (hy : 1 ≤ y) :
    Integrable (fun t ↦ (∑ n ∈ Icc 0 ⌊t⌋₊, w n) / t^2) (volume.restrict (Set.Ioc 1 y)) :=
  (count_interval_integrable w hy).1

theorem difference_integrable {y z c : ℝ} (hyz : y ≤ z) {f : ℝ → ℝ}
    (hs : IntegrableOn (fun t : ℝ ↦ (t^2)⁻¹ * f t) (Set.Icc y z))
    (hl : IntegrableOn (fun t : ℝ ↦ t / c / t^2) (Set.Icc y z)) :
    IntervalIntegrable (fun t ↦ (f t - t / c) / t^2) volume y z := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyz]
  exact (hs.sub hl).congr (.of_forall fun t ↦ by simp only [Pi.sub_apply, div_eq_mul_inv]; ring)

theorem weight_zero (d q : ℕ) [Fact d.Prime] : lambdaKResidueClass d q 0 = 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass]

/-- Abel's formula with f(t) = 1/t and a vanishing coefficient at zero. -/
theorem abel_reciprocal (w : ℕ → ℝ) (hw : w 0 = 0) (y : ℝ) :
    ∑ n ∈ Icc 0 ⌊y⌋₊, w n / n = (∑ n ∈ Icc 0 ⌊y⌋₊, w n) / y +
      ∫ t in Set.Ioc 1 y, (∑ n ∈ Icc 0 ⌊t⌋₊, w n) / t^2 := by
  have hn (t : ℝ) (ht : t ∈ Set.Icc 1 y) : t^2 ≠ 0 := square_ne_zero le_rfl ht
  have hi : IntegrableOn (deriv fun t : ℝ ↦ t⁻¹) (Set.Icc 1 y) := by
    rw [deriv_inv']
    exact ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
  simpa only [deriv_inv', neg_mul, integral_neg, sub_neg_eq_add, ← div_eq_inv_mul] using
    sum_mul_eq_sub_integral_mul₀ w hw y (fun t ht ↦ differentiableAt_inv (by positivity [ht.1])) hi

theorem integral_linear_term {y : ℝ} (hy : 1 ≤ y) (c : ℝ) :
    (∫ t in 1..y, t / c / t^2) = log y / c := by
  rw [← div_one y, ← integral_one_div_of_pos one_pos (by linarith), div_one,
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  have h : t ≠ 0 := by rw [Set.uIcc_of_le hy] at ht; linarith [ht.1]
  field_simp

theorem integral_count_difference {y c : ℝ} (hy : 1 ≤ y) (f : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t ↦ (f t - t/c) / t^2) volume 1 y)
    (hl : (∫ t in 1..y, t/c/t^2) = log y/c) :
    (∫ t in 1..y, (f t - t/c) / t^2) = (∫ t in 1..y, f t / t^2) - log y/c := by
  rw [← hl, eq_sub_iff_add_eq, ← intervalIntegral.integral_add hi
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr (linear_term_integrable le_rfl c))]
  simp only [sub_div, sub_add_cancel]

/-- The zero coefficient lets both normalized sums start at zero. -/
theorem normalized_sums (d q : ℕ) [Fact d.Prime] (y : ℝ) :
    lambdaKSum d q 0 y - lambdaKSum d q 1 y =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n / n) -
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n) / y := by
  have hsum (r : ℕ) : lambdaKSum d q r y =
      (∑ n ∈ Icc 0 ⌊y⌋₊, lambdaKResidueClass d q n / n * n^r) / y^r := by
    simp [lambdaKSum, Icc_eq_cons_Ioc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc, weight_zero]
  have hc (n : ℕ) : lambdaKResidueClass d q n / n * n = lambdaKResidueClass d q n :=
    div_mul_cancel_of_imp (by simp +contextual [weight_zero])
  simp only [hsum, pow_zero, mul_one, div_one, pow_one, hc]

theorem integral_difference {y z : ℝ} {f : ℝ → ℝ}
    (hy : IntervalIntegrable f volume 1 y) (hz : IntervalIntegrable f volume 1 z) :
    (∫ t in 1..z, f t) - (∫ t in 1..y, f t) = ∫ t in y..z, f t :=
  intervalIntegral.integral_interval_sub_left hz hy

theorem cancel_constant (u v c : ℝ) : u - c - (v - c) = u - v := by ring

theorem integral_from_one {y : ℝ} (hy : 1 ≤ y) (f : ℝ → ℝ) :
    (∫ t in 1..y, f t) = ∫ t in Set.Ioc 1 y, f t := intervalIntegral.integral_of_le hy

/-- Cancel the endpoint term from Abel summation and subtract the linear contribution. -/
theorem subtract_endpoint {r a b c i j k l m : ℝ} (hr : r = a - l - m)
    (hs : a = b - c) (hb : b = c + i) (hi : j = i) (hk : k = j - l) :
    r = k - m := by
  rw [hr, hs, hb, add_sub_cancel_left, ← hi, hk]

theorem subtract_common_offset {a b u v c w : ℝ}
    (ha : a = u - c) (hb : b = v - c) (hw : u - v = w) : a - b = w := by
  rw [ha, hb, cancel_constant, hw]

theorem one_le_one : (1 : ℝ) ≤ 1 := le_rfl

theorem nonnegative_above_one {t y : ℝ} (hy : 1 ≤ y) (ht : y < t) : 0 ≤ t :=
  zero_le_one.trans (hy.trans ht.le)

theorem abs_bound_of_eq {x y c : ℝ} (he : x = y) (h : |y| ≤ c) : |x| ≤ c := he.symm ▸ h

theorem divided_count_bound {y t w : ℝ} (hy : 1 ≤ y) (ht : y < t) (hw : |w| ≤ 13 * t) :
    |w / t^2| ≤ 13 / y := by
  have ht₀ : 0 < t := by linarith
  have hy₀ : 0 < y := by linarith
  rw [abs_div, abs_of_pos (pow_pos ht₀ _)]
  calc |w| / t^2 ≤ 13*t / t^2 := by gcongr
       _ = 13 / t := by field_simp
       _ ≤ 13 / y := by gcongr

theorem bounded_integral {y z : ℝ} {f : ℝ → ℝ} (hyz : y ≤ z)
    (h : ∀ t ∈ Set.Ioc y z, |f t| ≤ 13/y) : |∫ t in y..z, f t| ≤ 13 * ((z-y)/y) := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in y..z, f t‖ ≤ (13/y) * |z-y| := intervalIntegral.norm_integral_le_of_norm_le_const
         (fun t ht ↦ by simpa only [Real.norm_eq_abs] using h t (Set.uIoc_of_le hyz ▸ ht))
       _ = 13 * ((z-y)/y) := by rw [abs_of_nonneg (sub_nonneg.2 hyz)]; ring

theorem exp_interval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    1 ≤ exp u ∧ exp u ≤ exp v := ⟨one_le_exp hu, exp_le_exp.2 huv⟩

theorem exp_difference_ratio (u v : ℝ) :
    (exp v - exp u) / exp u = exp (v - u) - 1 := by simp [Real.exp_sub, field]

theorem exp_chord {u v : ℝ} (huv : u ≤ v) (hvu : v ≤ u + 1) :
    exp (v - u) - 1 ≤ 2 * (v-u) := by
  have ha : |v-u| = v-u := abs_of_nonneg (sub_nonneg.2 huv)
  linarith [abs_le.1 (abs_exp_sub_one_le (x := v-u) (by linarith))]

theorem replace_factor {a b b' c : ℝ} (he : b = b') (h : a ≤ c * b) : a ≤ c * b' := he ▸ h

theorem double_variation_bound {a b c : ℝ} (ha : a ≤ 13 * b) (hb : b ≤ 2 * c) :
    a ≤ 26 * c := by linarith

end Arta.Almanac.PrimeCounting
