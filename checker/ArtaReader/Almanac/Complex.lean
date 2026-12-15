import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.Identifications
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Arta.Almanac.Complex

open Arta.Almanac.Sets

arta_chunk

open scoped BigOperators

Definition real_number
  Let z ∈ ℂ.
  z is real iff z.im = 0.

Theorem real_part_add
  Let z, w ∈ ℂ.
  Then (z + w).re = z.re + w.re.
Proof
  Then (z + w).re = z.re + w.re, as desired
    := _root_.Complex.add_re z w

open Arta.Almanac.Field

Theorem complex_are_field
  ℂ, with the addition, multiplication, negation, inversion, zero and one, is a field.
Proof
  Then ℂ, with the addition, multiplication, negation, inversion, zero and one, is a field, as desired
    := ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      (fun a ↦ mul_inv_cancel₀ (a := a)), inv_zero, mul_add, exists_pair_ne ℂ⟩



/-- Zero is not a unit in the complex field. -/
theorem zero_not_unit : ¬ IsUnit (0 : ℂ) := not_isUnit_zero



Theorem imaginary_part_add
  Let z, w ∈ ℂ.
  Then (z + w).im = z.im + w.im.
Proof
  Then (z + w).im = z.im + w.im
    := _root_.Complex.add_im z w

Theorem real_part_subtract
  Let z, w ∈ ℂ.
  Then (z - w).re = z.re - w.re.
Proof
  Then (z - w).re = z.re - w.re
    := _root_.Complex.sub_re z w

Theorem imaginary_part_subtract
  Let z, w ∈ ℂ.
  Then (z - w).im = z.im - w.im.
Proof
  Then (z - w).im = z.im - w.im
    := _root_.Complex.sub_im z w

Theorem real_part_multiply
  Let z, w ∈ ℂ.
  Then (z ⋅ w).re = z.re ⋅ w.re - z.im ⋅ w.im.
Proof
  Then (z ⋅ w).re = z.re ⋅ w.re - z.im ⋅ w.im
    := _root_.Complex.mul_re z w

Theorem imaginary_part_multiply
  Let z, w ∈ ℂ.
  Then (z ⋅ w).im = z.re ⋅ w.im + z.im ⋅ w.re.
Proof
  Then (z ⋅ w).im = z.re ⋅ w.im + z.im ⋅ w.re
    := _root_.Complex.mul_im z w

Theorem real_part_real
  Let x ∈ ℝ.
  Then (x : ℂ).re = x.
Proof
  Then (x : ℂ).re = x
    := _root_.Complex.ofReal_re x

Theorem imaginary_part_real
  Let x ∈ ℝ.
  Then (x : ℂ).im = 0.
Proof
  Then (x : ℂ).im = 0
    := _root_.Complex.ofReal_im x

Theorem real_part_i
  _root_.Complex.I.re = 0.
Proof
  Then _root_.Complex.I.re = 0
    := _root_.Complex.I_re

Theorem imaginary_part_i
  _root_.Complex.I.im = 1.
Proof
  Then _root_.Complex.I.im = 1
    := _root_.Complex.I_im

Theorem equal_of_parts
  Let z, w ∈ ℂ.
  Suppose z.re = w.re.
  Suppose z.im = w.im.
  Then z = w.
Proof
  Because z.re = w.re, z = w, since z.im = w.im
    := _root_.Complex.ext (‹z.re = w.re›) (‹z.im = w.im›)

Theorem recompose
  Let z ∈ ℂ.
  Then z.re + z.im ⋅ _root_.Complex.I = z.
Proof
  Then z.re + z.im ⋅ _root_.Complex.I = z
    := _root_.Complex.re_add_im z

Theorem real_cast_add
  Let a, b ∈ ℝ.
  Then ((a + b : ℝ)) = (a : ℂ) + b.
Proof
  Then ((a + b : ℝ)) = (a : ℂ) + b
    := _root_.Complex.ofReal_add a b

Theorem real_cast_subtract
  Let a, b ∈ ℝ.
  Then ((a - b : ℝ)) = (a : ℂ) - b.
Proof
  Then ((a - b : ℝ)) = (a : ℂ) - b
    := _root_.Complex.ofReal_sub a b

Theorem real_cast_multiply
  Let a, b ∈ ℝ.
  Then ((a ⋅ b : ℝ)) = (a : ℂ) ⋅ b.
Proof
  Then ((a ⋅ b : ℝ)) = (a : ℂ) ⋅ b
    := _root_.Complex.ofReal_mul a b

Theorem real_cast_power
  Let a ∈ ℝ and n ∈ ℕ.
  Then ((a ^ n : ℝ)) = (a : ℂ) ^ n.
Proof
  Then ((a ^ n : ℝ)) = (a : ℂ) ^ n
    := _root_.Complex.ofReal_pow a n

Theorem real_cast_injective
  Let a, b ∈ ℝ.
  Suppose a = (b : ℂ).
  Then a = b.
Proof
  Because a = (b : ℂ), a = b
    := _root_.Complex.ofReal_injective (‹a = (b : ℂ)›)

Theorem power_map
  Let f : ℂ → ℂ.
  Suppose f 1 = 1.
  Suppose ∀ a b, f (a ⋅ b) = f a ⋅ f b.
  Let z ∈ ℂ and n ∈ ℕ.
  Then f (z ^ n) = f z ^ n.
Proof
  Because f 1 = 1, f (z ^ n) = f z ^ n, since ∀ a b, f (a ⋅ b) = f a ⋅ f b
    := map_pow (show ℂ →* ℂ from { toFun := f, map_one' := (‹f 1 = 1›), map_mul' := (‹∀ a b, f (a ⋅ b) = f a ⋅ f b›) }) z n

Theorem real_cast_zero
  ((0 : ℝ) : ℂ) = 0.
Proof
  Then ((0 : ℝ) : ℂ) = 0
    := _root_.Complex.ofReal_zero

Theorem real_cast_one
  ((1 : ℝ) : ℂ) = 1.
Proof
  Then ((1 : ℝ) : ℂ) = 1
    := _root_.Complex.ofReal_one

Theorem real_cast_numeral
  Let n ∈ ℕ.
  Suppose n.AtLeastTwo.
  Then ((OfNat.ofNat n : ℝ)) = (OfNat.ofNat n : ℂ).
Proof
  Then ((OfNat.ofNat n : ℝ)) = (OfNat.ofNat n : ℂ)
    := rfl

Theorem cartesian_parts
  Let a, b ∈ ℝ.
  Then (a + b ⋅ _root_.Complex.I).re = a ∧
    (a + b ⋅ _root_.Complex.I).im = b.
Proof
  Then (a + b ⋅ _root_.Complex.I).re = a ∧
      (a + b ⋅ _root_.Complex.I).im = b
    := by simp

Theorem absolute_nonnegative
  Let z ∈ ℂ.
  Then 0 ≤ ‖z‖.
Proof
  Then 0 ≤ ‖z‖
    := norm_nonneg z

Theorem absolute_positive
  Let z ∈ ℂ.
  Suppose z ≠ 0.
  Then 0 < ‖z‖.
Proof
  Because z ≠ 0, 0 < ‖z‖
    := norm_pos_iff.mpr (‹z ≠ 0›)

Theorem absolute_product
  Let z, w ∈ ℂ.
  Then ‖z ⋅ w‖ = ‖z‖ ⋅ ‖w‖.
Proof
  Then ‖z ⋅ w‖ = ‖z‖ ⋅ ‖w‖
    := norm_mul z w

Theorem absolute_power
  Let z ∈ ℂ and n ∈ ℕ.
  Then ‖z ^ n‖ = ‖z‖ ^ n.
Proof
  Then ‖z ^ n‖ = ‖z‖ ^ n
    := norm_pow z n

Theorem absolute_quotient
  Let z, w ∈ ℂ.
  Suppose w ≠ 0.
  Then ‖z / w‖ = ‖z‖ / ‖w‖.
Proof
  Then ‖z / w‖ = ‖z‖ / ‖w‖
    := norm_div z w

Theorem absolute_real
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then ‖(x : ℂ)‖ = x.
Proof
  Because 0 ≤ x, ‖(x : ℂ)‖ = x
    := _root_.Complex.norm_of_nonneg (‹0 ≤ x›)

Theorem absolute_triangle
  Let z, w ∈ ℂ.
  Then ‖z + w‖ ≤ ‖z‖ + ‖w‖.
Proof
  Then ‖z + w‖ ≤ ‖z‖ + ‖w‖
    := norm_add_le z w

Theorem absolute_sum
  Let n ∈ ℕ and f : Fin n → ℂ.
  Then ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖.
Proof
  Then ‖∑ i, f i‖ ≤ ∑ i, ‖f i‖
    := norm_sum_le Finset.univ f

Theorem absolute_reverse_triangle
  Let z, w ∈ ℂ.
  Then ‖z‖ - ‖w‖ ≤ ‖z + w‖.
Proof
  Then ‖z‖ - ‖w‖ ≤ ‖z + w‖
    := by rw [sub_le_iff_le_add]; exact norm_le_add_norm_add z w

Theorem continuous_identity_complex
  Continuous (fun z : ℂ ↦ z).
Proof
  Then Continuous (fun z : ℂ ↦ z)
    := continuous_id

Theorem continuous_constant_complex
  Let c ∈ ℂ.
  Then Continuous (fun _ : ℂ ↦ c).
Proof
  Then Continuous (fun _ : ℂ ↦ c)
    := continuous_const

Theorem continuous_product_complex
  Let f, g : ℂ → ℂ.
  Suppose Continuous f and Continuous g.
  Then Continuous (fun z ↦ f z ⋅ g z).
Proof
  Then Continuous (fun z ↦ f z ⋅ g z)
    := Continuous.mul ‹Continuous f› ‹Continuous g›

Theorem continuous_power_complex
  Let f : ℂ → ℂ and n ∈ ℕ.
  Suppose Continuous f.
  Then Continuous (fun z ↦ f z ^ n).
Proof
  Then Continuous (fun z ↦ f z ^ n)
    := Continuous.pow ‹Continuous f› n

Theorem continuous_sum_complex
  Let n ∈ ℕ and f : Fin n → (ℂ → ℂ).
  Suppose ∀ i, Continuous (f i).
  Then Continuous (fun z ↦ ∑ i, f i z).
Proof
  Because ∀ i, Continuous (f i), Continuous (fun z ↦ ∑ i, f i z)
    := continuous_finsetSum Finset.univ (fun i _ ↦ (‹∀ i, Continuous (f i)›) i)

Theorem continuous_absolute_complex
  Let f : ℂ → ℂ.
  Suppose Continuous f.
  Then Continuous (fun z ↦ ‖f z‖).
Proof
  Then Continuous (fun z ↦ ‖f z‖)
    := Continuous.norm ‹Continuous f›

Theorem closed_disk_minimum
  Let f : ℂ → ℝ and R ∈ ℝ.
  Suppose Continuous f and 0 ≤ R.
  Then ∃ z : ℂ, ‖z‖ ≤ R ∧ ∀ w : ℂ, ‖w‖ ≤ R → f z ≤ f w.
Proof
  We have (Metric.closedBall (0 : ℂ) R) is nonempty
    := ⟨0, Metric.mem_closedBall_self ‹0 ≤ R›⟩
  Choose z ∈ Metric.closedBall (0 : ℂ) R such that
      IsMinOn f (Metric.closedBall 0 R) z
    := (isCompact_closedBall 0 R).exists_isMinOn this ‹Continuous f›.continuousOn
  We have z ∈ Metric.closedBall 0 R
    := this.1
  We have ‖z‖ ≤ R
    := by rw [Metric.mem_closedBall, dist_zero_right] at this; exact this
  We claim that ∀ w : ℂ, ‖w‖ ≤ R → f z ≤ f w
    Let w ∈ ℂ
    Suppose ‖w‖ ≤ R
    We have w ∈ Metric.closedBall 0 R
      := by rw [Metric.mem_closedBall, dist_zero_right]; exact ‹‖w‖ ≤ R›
    Then f z ≤ f w
      := ‹z ∈ Metric.closedBall 0 R ∧ IsMinOn f (Metric.closedBall 0 R) z›.2 this
  Then ∃ z : ℂ, ‖z‖ ≤ R ∧ ∀ w : ℂ, ‖w‖ ≤ R → f z ≤ f w
    := ⟨z, ‹‖z‖ ≤ R›, this⟩

Theorem polar_coordinates
  Let w ∈ ℂ.
  Then ∃ r : ℝ, ∃ θ : ℝ, 0 ≤ r ∧
    r ⋅ ((Real.cos θ) + (Real.sin θ) ⋅ _root_.Complex.I) = w.
Proof
  We consider the cases of w = 0
  Case w = 0
    We have (0 : ℝ) ≤ 0
      := by norm_num
    We have ((0 : ℝ)) ⋅ ((Real.cos 0) + (Real.sin 0) ⋅ _root_.Complex.I) = w
      := by rw [‹w = 0›, real_cast_zero]; ring
    Then ∃ r : ℝ, ∃ θ : ℝ, 0 ≤ r ∧
        r ⋅ ((Real.cos θ) + (Real.sin θ) ⋅ _root_.Complex.I) = w
      := ⟨0, 0, ‹(0 : ℝ) ≤ 0›, this⟩
  Case ¬ w = 0
    We have (‖w‖) ⋅ (_root_.Complex.cos w.arg + _root_.Complex.sin w.arg ⋅ _root_.Complex.I) = w
      := _root_.Complex.norm_mul_cos_add_sin_mul_I w
    We have (‖w‖) ⋅ ((Real.cos w.arg) + (Real.sin w.arg) ⋅ _root_.Complex.I) = w
      := by rw [← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin] at this; exact this
    We have 0 < ‖w‖
      := norm_pos_iff.mpr ‹¬ w = 0›
    We have 0 ≤ ‖w‖
      := this.le
    Then ∃ r : ℝ, ∃ θ : ℝ, 0 ≤ r ∧
        r ⋅ ((Real.cos θ) + (Real.sin θ) ⋅ _root_.Complex.I) = w
      := ⟨‖w‖, w.arg, this,
        ‹(‖w‖) ⋅ ((Real.cos w.arg) + (Real.sin w.arg) ⋅ _root_.Complex.I) = w›⟩

Theorem de_moivre
  Let θ ∈ ℝ and n ∈ ℕ.
  Then ((Real.cos θ) + (Real.sin θ) ⋅ _root_.Complex.I) ^ n =
    (Real.cos (n ⋅ θ)) + (Real.sin (n ⋅ θ)) ⋅ _root_.Complex.I.
Proof
  We have (_root_.Complex.cos θ + _root_.Complex.sin θ ⋅ _root_.Complex.I) ^ n =
      _root_.Complex.cos (n ⋅ θ) + _root_.Complex.sin (n ⋅ θ) ⋅ _root_.Complex.I
    := _root_.Complex.cos_add_sin_mul_I_pow n θ
  Then ((Real.cos θ) + (Real.sin θ) ⋅ _root_.Complex.I) ^ n =
      (Real.cos (n ⋅ θ)) + (Real.sin (n ⋅ θ)) ⋅ _root_.Complex.I
    := by
      simp only [← _root_.Complex.ofReal_natCast, ← _root_.Complex.ofReal_mul,
        ← _root_.Complex.ofReal_cos, ← _root_.Complex.ofReal_sin] at this
      exact this

Theorem real_cast_neg
  Let x ∈ ℝ.
  Then ((-x : ℝ)) = -(x : ℂ).
Proof
  Then ((-x : ℝ)) = -(x : ℂ)
    := _root_.Complex.ofReal_neg x



Theorem square_root
  Let z ∈ ℂ.
  Then ∃ r : ℂ, r ^ 2 = z.
Proof
  We have (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z
    := _root_.Complex.cpow_nat_inv_pow z (n := 2) (by decide)
  Take z ^ ((2 : ℂ)⁻¹)
  Then (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z
    := this

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "Prop-valued instances"
  Complex.instCharZero
arta_plumbing "decision procedures"
  Complex.instDecidableEq
-- END scope plumbing

end Arta.Almanac.Complex
