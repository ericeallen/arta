import ArtaReader.Almanac.PrimeWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Estimates for moving the prime cutoff, from grh-lean 72fead10,
New/Reduction/OneSidedBound.lean. Adapted from the readable edition,
copyright 2026 Anthropic, PBC. -/

namespace Arta.Almanac.PrimeEstimates

arta_chunk

open Real Filter Nat Arta.Almanac.DirichletZeros

theorem exponent_choice (r : ℝ) : ∃ n : ℕ, r ≤ n := exists_nat_ge r

theorem coprime_at_one (d : ℕ) : (1 : ℕ).Coprime d := Nat.coprime_one_left d

theorem prime_of_fact (d : ℕ) [h : Fact d.Prime] : d.Prime := h.out

theorem above_one_tail_iff (p : ℝ → Prop) :
    (∀ᶠ y in atTop, 0 < y → 1 < y → p y) ↔ ∀ᶠ y in atTop, p y := by
  constructor
  · intro h
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with y hy h₁
    exact hy (zero_lt_one.trans h₁) h₁
  · intro h
    exact h.mono fun _ hy _ _ ↦ hy

theorem log_bound_above_one {f : ℝ → ℝ} (B : ℕ)
    (h : ∀ n : ℕ, ∀ᶠ y in atTop, |f y| ≤ 1 / (log y) ^ n) :
    ∀ᶠ y in atTop, 0 < y → 1 < y → |f y| ≤ 1 / (log y) ^ B :=
  (above_one_tail_iff _).mpr (h B)

theorem common_threshold {p q : ℝ → Prop}
    (hp : ∀ᶠ y in atTop, 0 < y → 1 < y → p y) (hq : ∀ᶠ y in atTop, 0 < y → 1 < y → q y) :
    ∃ Y, ∀ y ≥ Y, 1 < y → p y ∧ q y :=
  eventually_atTop.1 ((((positive_tail_iff _).mp hp).and ((positive_tail_iff _).mp hq)).mono
    fun _ ⟨h₁, h₂⟩ hy ↦ ⟨h₁ hy, h₂ hy⟩)

@[junk_condition] theorem log_power_ne_zero {y : ℝ} (B : ℕ) (hy : 1 < y) : log y ^ B ≠ 0 :=
  pow_ne_zero _ (log_pos hy).ne'

theorem cutoff_above_one {x : ℕ} {ℓ u : ℝ} (hx : 0 < x) (hℓ : (x : ℝ)^u ≤ ℓ) :
    1 < exp ℓ := one_lt_exp_iff.2 ((rpow_pos_of_pos (Nat.cast_pos.2 hx) u).trans_le hℓ)

theorem positive_integer_at_least_one {x : ℕ} (hx : 0 < x) : (1 : ℝ) ≤ x := by exact_mod_cast hx

theorem positive_tail_map {α : Type*} [LinearOrder α] [Zero α] {p q : α → Prop}
    (h : ∀ᶠ x in atTop, 0 < x → p x) (f : ∀ x, 0 < x → p x → q x) :
    ∀ᶠ x in atTop, 0 < x → q x := h.mono fun x hx hp ↦ f x hp (hx hp)

theorem positive_tail_map₂ {α : Type*} [LinearOrder α] [Zero α] {p q r : α → Prop}
    (hp : ∀ᶠ x in atTop, 0 < x → p x) (hq : ∀ᶠ x in atTop, 0 < x → q x)
    (f : ∀ x, 0 < x → p x → q x → r x) :
    ∀ᶠ x in atTop, 0 < x → r x :=
  (hp.and hq).mono fun x ⟨hleft, hright⟩ hx ↦ f x hx (hleft hx) (hright hx)

theorem floor_passes_threshold (N : ℕ) : ∀ᶠ y : ℝ in atTop, 0 < y → N ≤ ⌊y⌋₊ :=
  (positive_tail_iff _).mpr (tendsto_nat_floor_atTop.eventually_ge_atTop N)

theorem eventually_above_at_floor {p : ℕ → Prop}
    (h : ∀ᶠ x : ℕ in atTop, 0 < x → p x)
    (hf : ∀ N : ℕ, ∀ᶠ y : ℝ in atTop, 0 < y → N ≤ ⌊y⌋₊) :
    ∀ᶠ y : ℝ in atTop, 0 < y → 2 ≤ y → p ⌊y⌋₊ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((positive_tail_iff _).mp h)
  exact (hf N).mono fun _ hy hp _ ↦ hN _ (hy hp)

theorem eventual_power_dominates {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ y : ℝ in atTop, 0 < y → C ≤ y ^ δ :=
  (positive_tail_iff _).mpr ((tendsto_rpow_atTop hδ).eventually_ge_atTop C)

theorem common_upper_bound {u v c d : ℝ} (h : u ≤ c ∧ v ≤ c) (hc : c ≤ d) :
    u ≤ d ∧ v ≤ d := ⟨h.1.trans hc, h.2.trans hc⟩

theorem power_threshold {δ : ℝ} (hδ : 0 < δ) (Y : ℝ) :
    ∀ᶠ x : ℕ in atTop, 0 < x → Y ≤ (x : ℝ) ^ (δ / 12) :=
  (positive_tail_iff _).mpr
    (((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y)

theorem exp_dominates_argument (ℓ : ℝ) : ℓ ≤ exp ℓ := by linarith [add_one_le_exp ℓ]

/-- Every permitted cutoff lies beyond the same threshold. -/
theorem uniform_exp_threshold {δ Y : ℝ}
    (h : ∀ᶠ x : ℕ in atTop, 0 < x → Y ≤ (x : ℝ) ^ (δ / 12))
    (he : ∀ ℓ : ℝ, ℓ ≤ exp ℓ) :
    ∀ᶠ x : ℕ in atTop, 0 < x → ∀ ℓ : ℝ, (x : ℝ) ^ (δ / 12) ≤ ℓ → Y ≤ exp ℓ :=
  h.mono fun _ hx hp ℓ hℓ ↦ ((hx hp).trans hℓ).trans (he ℓ)

/-- The choice of the logarithmic exponent gives a saving of two powers of x. -/
theorem log_power_saving {δ ℓ : ℝ} {B x : ℕ} (hδ : 0 < δ) (hB : 24 / δ ≤ B)
    (hx : 0 < x) (hℓ : (x : ℝ) ^ (δ / 12) ≤ ℓ) :
    1 / log (exp ℓ) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) := by
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := zero_lt_one.trans_le hx₁
  have hpow : (0 : ℝ) < (x : ℝ) ^ (δ / 12) := rpow_pos_of_pos hx₀ _
  rw [log_exp]
  calc
    1 / ℓ ^ B ≤ 1 / ((x : ℝ) ^ (δ / 12)) ^ B :=
      one_div_le_one_div_of_le (pow_pos hpow _) (pow_le_pow_left₀ hpow.le hℓ _)
    _ = (x : ℝ) ^ (-(δ / 12 * B)) := by
      rw [← rpow_mul_natCast hx₀.le, rpow_neg hx₀.le, one_div]
    _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hx₁
      (by linarith [(div_le_iff₀ hδ).1 hB])

/-- Estimate the main term and the two error terms after substituting the scales. -/
theorem combine_scale_bounds {x δ b m phi r u v : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ)
    (hb : 0 < b) (hphi : 0 ≤ phi) (hb' : b ≤ 2 * x ^ δ) (hm : x ^ (1/2 : ℝ) ≤ m)
    (hr : r ≤ phi * b ^ 6 / m + u + b * v) (hu : u ≤ x ^ (-2 : ℝ)) (hv : v ≤ x ^ (-2 : ℝ)) :
    r ≤ (64 * phi + 3) * x ^ (-1 / 2 + 6 * δ) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hmain : (x ^ δ) ^ 6 / x ^ (1/2 : ℝ) = x ^ (-1/2 + 6 * δ) := by
    rw [← rpow_mul_natCast hx₀.le, ← rpow_sub hx₀]
    ring_nf
  have hu' : x ^ (-2 : ℝ) ≤ x ^ (-1/2 + 6 * δ) :=
    rpow_le_rpow_of_exponent_le hx (by linarith)
  have hv' : x ^ δ * x ^ (-2 : ℝ) ≤ x ^ (-1/2 + 6 * δ) := by
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    r ≤ phi * (2 * x ^ δ) ^ 6 / x ^ (1/2 : ℝ) + x ^ (-2 : ℝ) + 2 * x ^ δ * x ^ (-2 : ℝ) := by
      apply hr.trans
      apply add_le_add (add_le_add ?_ hu) ((mul_le_mul_of_nonneg_left hv hb.le).trans
        (mul_le_mul_of_nonneg_right hb' (rpow_nonneg hx₀.le _)))
      gcongr
    _ ≤ (64 * phi + 3) * x ^ (-1/2 + 6 * δ) := by
      rw [mul_pow, ← mul_assoc phi, mul_div_assoc, hmain]
      linarith

theorem positive_lifts {x m : ℕ} (hx : 0 < x) (hm : (x : ℝ) ^ (1/2 : ℝ) ≤ m) : 0 < m := by
  exact_mod_cast (rpow_pos_of_pos (Nat.cast_pos.mpr hx) _).trans_le hm

theorem one_le_of_half_le {y z : ℝ} (hy : 2 ≤ y) (hz : y / 2 ≤ z) : 1 ≤ z := by
  linarith

theorem nonnegative_of_two_le {y : ℝ} (hy : 2 ≤ y) : 0 ≤ y := zero_le_two.trans hy

theorem positive_half_of_two_le {y : ℝ} (hy : 2 ≤ y) : 0 < y / 2 := by linarith

theorem floor_bounds {y : ℝ} (hy : 2 ≤ y) :
    y / 2 ≤ (⌊y⌋₊ : ℝ) ∧ y - ⌊y⌋₊ ≤ 1 :=
  ⟨by linarith [Nat.lt_floor_add_one y], by linarith [Nat.lt_floor_add_one y]⟩

theorem floor_le_self {y : ℝ} (hy : 2 ≤ y) : (⌊y⌋₊ : ℝ) ≤ y :=
  Nat.floor_le (by linarith)

@[junk_condition] theorem floor_positive_above_two {y : ℝ} (hy : 2 ≤ y) : (0 : ℝ) < ⌊y⌋₊ :=
  Nat.cast_pos.2 (Nat.floor_pos.2 (one_le_two.trans hy))

theorem abs_upper_bound {x c : ℝ} (h : |x| ≤ c) : x ≤ c := (le_abs_self x).trans h

theorem negative_floor_ratio {y z t : ℝ} (hy : 0 < y) (hz : y ≤ z) (ht : t ≤ 0) :
    z ^ t ≤ y ^ t := rpow_le_rpow_of_nonpos hy hz ht

theorem power_of_half {y t : ℝ} (hy : 2 ≤ y) : (y / 2) ^ t = y ^ t / 2 ^ t :=
  div_rpow (by linarith) zero_le_two _

theorem floor_variation_factor {y z : ℝ} (hy : 2 ≤ y) (ha : y / 2 ≤ z) (hd : y - z ≤ 1) :
    13 * ((y - z) / z) ≤ 26 / y := by
  calc 13 * ((y-z) / z) ≤ 13 * (1 / (y / 2)) := by gcongr
       _ = 26 / y := by ring

theorem inverse_two_power {y t : ℝ} (ht : -1 ≤ t) :
    y ≥ 0 → y ^ t / 2 ^ t ≤ 2 * y ^ t := by
  intro hy
  calc y ^ t / 2 ^ t ≤ y ^ t / 2 ^ (-1 : ℝ) := by gcongr; norm_num
       _ = 2 * y ^ t := by rw [rpow_neg_one]; ring

theorem even_of_level {q : ℕ} (h : 18480 ∣ q) : 2 ∣ q := by omega

theorem successor_congruence {q d : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    (hd : d ≡ q / 2 - 1 [MOD q]) : d + 1 ≡ q / 2 [MOD q] := by
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q / 2)] using hd.add_right 1

theorem divisibility_at_half {q d : ℕ} (hq : 0 < q) (he : 2 ∣ q)
    (hd : d + 1 ≡ q / 2 [MOD q]) : q ∣ 2 * (d + 1) ∧ ¬q ∣ d + 1 := by
  obtain ⟨k, rfl⟩ := he
  have hh : 2 * k / 2 = k := by omega
  have hz : ((d + 1 : ℕ) : ZMod (2*k)) = k := by
    rw [ZMod.natCast_eq_natCast_iff]
    simpa only [hh] using hd
  constructor
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, hz, ← Nat.cast_mul, ZMod.natCast_self]
  · rw [← ZMod.natCast_eq_zero_iff, hz, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem prime_in_half_class {q d : ℕ} [NeZero q] (hq : 18480 ∣ q)
    (hd : d ≡ q / 2 - 1 [MOD q]) : d % 2 = 1 ∧ q.Coprime d := by
  obtain ⟨k, rfl⟩ := hq
  have hk := NeZero.pos (18480 * k)
  have hc := class_at_half_level (q := k) (d := 18480 * k / 2 - 1) (by omega)
  have h₂ := hd.of_dvd (show 2 ∣ 18480 * k by omega)
  exact ⟨by change d % 2 = _ at h₂; omega, Nat.Coprime.symm (hd.gcd_eq.trans hc.2)⟩

/-- Add the error in moving the cutoff and compare the powers t and −1. -/
theorem transfer_floor_bound {y t C r f : ℝ} (hC : 0 ≤ C) (hy : 2 ≤ y) (ht : -1 ≤ t)
    (hf : f ≤ C * (⌊y⌋₊ : ℝ) ^ t) (hd : r - f ≤ 26 / y)
    (hp : (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t) : r ≤ (2*C + 26) * y ^ t := by
  have hv := rpow_le_rpow_of_exponent_le (one_le_two.trans hy) ht
  rw [rpow_neg_one] at hv
  rw [div_eq_mul_inv] at hd
  linarith [mul_le_mul_of_nonneg_left hp hC]

/-- Absorb the fixed coefficient into the spare power of the cutoff. -/
theorem absorb_constant {y t δ e C r : ℝ} (hy : 1 ≤ y) (he : δ + t ≤ e)
    (hr : r ≤ C * y ^ t) (hC : C ≤ y ^ δ) : r ≤ y ^ e := by
  apply hr.trans
  calc C * y ^ t ≤ y ^ δ * y ^ t := mul_le_mul_of_nonneg_right hC (rpow_nonneg (by linarith) _)
       _ = y ^ (δ + t) := (rpow_add (zero_lt_one.trans_le hy) _ _).symm
       _ ≤ y ^ e := rpow_le_rpow_of_exponent_le hy he

theorem bound_from_floors {R : ℝ → ℝ} {t C : ℝ} (hC : 0 ≤ C) (ht : -1 ≤ t)
    (h : ∀ᶠ y : ℝ in atTop, 0 < y → 2 ≤ y → R ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ)^t)
    (he : ∀ y : ℝ, 2 ≤ y → R y - R ⌊y⌋₊ ≤ 26/y)
    (hp : ∀ y : ℝ, 2 ≤ y → (⌊y⌋₊ : ℝ)^t ≤ 2 * y^t) :
    ∀ᶠ y : ℝ in atTop, 0 < y → R y ≤ (2*C+26) * y^t := by
  filter_upwards [h, eventually_ge_atTop 2] with y hf hy hpos
  exact transfer_floor_bound hC hy ht (hf hpos hy) (he y hy) (hp y hy)

theorem absorb_eventual_constant {R : ℝ → ℝ} {δ e C t : ℝ} (he : δ + t ≤ e)
    (hr : ∀ᶠ y : ℝ in atTop, 0 < y → R y ≤ C * y^t)
    (hc : ∀ᶠ y : ℝ in atTop, 0 < y → C ≤ y^δ) :
    ∀ᶠ y : ℝ in atTop, 0 < y → R y ≤ y^e := by
  filter_upwards [hr, hc, eventually_ge_atTop 1] with y h hy hy₁ hpos
  exact absorb_constant hy₁ he (h hpos) (hy hpos)

theorem exponent_range {δ : ℝ} (h : 0 < δ) (h' : δ < 1 / 100) :
    -1 ≤ -1 / 2 + 6 * δ ∧ -1 / 2 + 6 * δ ≤ 0 := by constructor <;> linarith

theorem exponent_budget {δ ε : ℝ} (h : 7 * δ ≤ ε) :
    δ + (-1 / 2 + 6 * δ) ≤ -1 / 2 + ε := by linarith

theorem nonnegative_coefficient (n : ℕ) : (0 : ℝ) ≤ 64 * n + 3 := by positivity

theorem power_bounds_at_top {f : ℝ → ℝ}
    (h : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ y in atTop, 0 < y → f y ≤ y ^ (-1 / 2 + ε)) :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ y in atTop, f y ≤ y ^ (-1 / 2 + ε) :=
  fun {_} hε ↦ (positive_tail_iff _).mp (h hε)

theorem smaller_exponent {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/100 ∧ 7 * δ ≤ ε := by
  refine ⟨min (1/200) (ε/7), by positivity, ?_, ?_⟩
  · linarith [min_le_left (1/200 : ℝ) (ε/7)]
  · linarith [min_le_right (1/200 : ℝ) (ε/7)]

end Arta.Almanac.PrimeEstimates
