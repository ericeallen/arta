import ArtaReader.Almanac.Limits
import ArtaReader.Almanac.Complex
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Arta.Almanac.ElementaryFunctions

open Real renaming rpow → exponentiation

arta_chunk

open Arta.Almanac.Limits

export Real (exp log sqrt sin cos)
scoped notation "π" => Real.pi

-- The junk values a source relies on deliberately when it raises zero or a negative number to a
-- real power, or takes the logarithm of zero or of a negative number (`Arta.Junk.Convention`).
register_junk_convention "total real power at a zero base" for "real power" on ℝ at "x0 = 0"
  real_power_of_zero : ∀ y : ℝ, y ≠ 0 → (0 : ℝ) ^ y = 0 := fun _ h => Real.zero_rpow h

register_junk_convention "total real power at a negative base" for "real power" on ℝ at "x0 < 0"
  real_power_of_negative : ∀ x y : ℝ, x < 0 → x ^ y = (-x) ^ y * Real.cos (y * Real.pi) :=
    fun _ _ hx => by
      rw [Real.rpow_def_of_neg hx, Real.rpow_def_of_pos (neg_pos.mpr hx), Real.log_neg_eq_log]

register_junk_convention "total logarithm at zero" for "Real.log" on ℝ at "x0 = 0"
  logarithm_of_zero : Real.log 0 = 0 := Real.log_zero

register_junk_convention "total logarithm at a negative argument" for "Real.log" on ℝ at "x0 < 0"
  logarithm_of_negative : ∀ x : ℝ, x < 0 → Real.log x = Real.log (-x) :=
    fun x _ => (Real.log_neg_eq_log x).symm

Definition positive_real
  Let x ∈ ℝ.
  x is a positive real iff 0 < x.

Definition nonnegative_real
  Let x ∈ ℝ.
  x is a nonnegative real iff 0 ≤ x.

Theorem exponential_positive
  Let x ∈ ℝ.
  Then 0 < exp x.
Proof
  Then 0 < exp x, as desired
    := Real.exp_pos x

Theorem exponential_add
  Let x, y ∈ ℝ.
  Then exp (x + y) = exp x ⋅ exp y.
Proof
  Then exp (x + y) = exp x ⋅ exp y, as desired
    := Real.exp_add x y

Theorem exponential_zero
  exp 0 = 1.
Proof
  Then exp 0 = 1, as desired
    := Real.exp_zero

Theorem logarithm_exponential
  Let x ∈ ℝ.
  Then log (exp x) = x.
Proof
  Then log (exp x) = x, as desired
    := Real.log_exp x

Theorem exponential_logarithm
  Let x ∈ ℝ.
  Suppose 0 < x.
  Then exp (log x) = x.
Proof
  Because 0 < x, exp (log x) = x, as desired
    := Real.exp_log (‹0 < x›)

Theorem logarithm_product
  Let x, y ∈ ℝ.
  Suppose 0 < x.
  Suppose 0 < y.
  Then log (x ⋅ y) = log x + log y.
Proof
  Because 0 < x, log (x ⋅ y) = log x + log y, since 0 < y
    := Real.log_mul (‹0 < x›).ne' (‹0 < y›).ne'

Theorem real_power_add
  Let x, a, b ∈ ℝ.
  Suppose 0 < x.
  Then x ^ (a + b) = x ^ a ⋅ x ^ b.
Proof
  Because 0 < x, x ^ (a + b) = x ^ a ⋅ x ^ b, as desired
    := Real.rpow_add (‹0 < x›) a b

Theorem sine_cosine_squares
  Let x ∈ ℝ.
  Then sin x ^ 2 + cos x ^ 2 = 1.
Proof
  Then sin x ^ 2 + cos x ^ 2 = 1, as desired
    := Real.sin_sq_add_cos_sq x

Theorem sine_zero
  sin 0 = 0.
Proof
  Then sin 0 = 0, as desired
    := Real.sin_zero

Theorem cosine_zero
  cos 0 = 1.
Proof
  Then cos 0 = 1, as desired
    := Real.cos_zero

Theorem pi_positive
  0 < π.
Proof
  Then 0 < π, as desired
    := Real.pi_pos

Theorem complex_exponential_add
  Let z, w ∈ ℂ.
  Then Complex.exp (z + w) = Complex.exp z ⋅ Complex.exp w.
Proof
  Then Complex.exp (z + w) = Complex.exp z ⋅ Complex.exp w, as desired
    := Complex.exp_add z w

Theorem exponential_continuous
  Continuous exp.
Proof
  Then Continuous exp, as desired
    := Real.continuous_exp

Theorem sine_continuous
  Continuous sin.
Proof
  Then Continuous sin, as desired
    := Real.continuous_sin

Theorem cosine_continuous
  Continuous cos.
Proof
  Then Continuous cos, as desired
    := Real.continuous_cos

Theorem exponential_preserves_limit
  Let u : ℕ → ℝ and L ∈ ℝ.
  Suppose u converges to L.
  Then (fun n ↦ exp (u n)) converges to (exp L).
Proof
  Because u converges to L, (fun n ↦ exp (u n)) converges to (exp L), as desired
    := Real.continuous_exp.continuousAt.tendsto.comp (‹u converges to L›)



@[junk_condition]
Theorem logarithm_positive
  Let x ∈ ℝ.
  Suppose 1 < x.
  Then 0 < log x.
Proof
  Because 1 < x, 0 < log x, as desired
    := Real.log_pos (‹1 < x›)

Theorem logarithm_strict_mono
  Let x, y ∈ ℝ.
  Suppose 0 < x.
  Suppose 0 < y.
  Suppose x < y.
  Then log x < log y.
Proof
  Because x < y, log x < log y, since 0 < x
    := Real.log_lt_log (‹0 < x›) (‹x < y›)

Theorem real_power_logarithm
  Let x, y, a ∈ ℝ.
  Suppose 0 < x.
  Suppose 0 < y.
  Suppose a ⋅ log x = log y.
  Then x ^ a = y.
Proof
  Because 0 < x ∧ 0 < y,
      x ^ a = y, since a ⋅ log x = log y
    := (Real.mul_log_eq_log_iff (‹0 < x ∧ 0 < y›).1 (‹0 < x ∧ 0 < y›).2).mp (‹a ⋅ log x = log y›)

Theorem real_power_monotone
  Let x, y, a ∈ ℝ.
  Suppose 0 ≤ x and x ≤ y and 0 ≤ a.
  Then x ^ a ≤ y ^ a.
Proof
  Then x ^ a ≤ y ^ a, as desired
    := Real.rpow_le_rpow ‹0 ≤ x› ‹x ≤ y› ‹0 ≤ a›

Theorem real_power_natural_commute
  Let x, a ∈ ℝ and m ∈ ℕ.
  Suppose 0 < x.
  Then (x ^ m) ^ a = (x ^ a) ^ m.
Proof
  Then (x ^ m) ^ a = (x ^ a) ^ m, as desired
    := by rw [← Real.rpow_natCast_mul (‹0 < x›).le, mul_comm (m : ℝ), Real.rpow_mul_natCast (‹0 < x›).le]

@[junk_condition]
Theorem logarithm_nonzero
  Let x ∈ ℝ.
  Suppose 1 < x.
  Then log x ≠ 0.
Proof
  By logarithm_positive, 0 < log x
    := logarithm_positive ‹1 < x›
  Then log x ≠ 0, as desired
    := ne_of_gt this

@[junk_condition]
Theorem natural_logarithm_positive
  Let n ∈ ℕ.
  Suppose 1 < n.
  Then 0 < log (n).
Proof
  We have (1 : ℝ) < n
    := by rw [← Arta.Almanac.Reals.natural_cast_one]; exact (Arta.Almanac.Reals.natural_cast_lt 1 n).mpr ‹1 < n›
  By logarithm_positive, 0 < log n, as desired
    := logarithm_positive this

@[junk_condition]
Theorem natural_logarithm_nonzero
  Let n ∈ ℕ.
  Suppose 1 < n.
  Then log n ≠ 0.
Proof
  By natural_logarithm_positive, 0 < log n
    := natural_logarithm_positive ‹1 < n›
  Then log n ≠ 0, as desired
    := ne_of_gt this

Theorem logarithm_square
  Let x ∈ ℝ.
  Suppose 0 < x.
  Then log (x ^ 2) = 2 ⋅ log x.
Proof
  Then log (x ^ 2) = 2 ⋅ log x, as desired
    := by rw [Real.log_pow]; norm_num



@[junk_condition]
Theorem exponential_nonzero
  Let x ∈ ℝ.
  Then exp x ≠ 0.
Proof
  Then exp x ≠ 0, as desired
    := Real.exp_ne_zero x



Theorem exponential_injective
  Let x, y ∈ ℝ.
  Then exp x = exp y ↔ x = y.
Proof
  We claim that exp x = exp y → x = y
    Suppose exp x = exp y
    Applying log to both sides of the equation above, we get log (exp x) = log (exp y)
      := by inspection
    By logarithm_exponential, x = y, as desired
      := by rw [logarithm_exponential, logarithm_exponential] at this; exact this
  Hence exp x = exp y ↔ x = y
    := ⟨this, fun h ↦ congrArg exp h⟩

Theorem exponential_eq_one
  Let x ∈ ℝ.
  Then exp x = 1 ↔ x = 0.
Proof
  The desired result follows from exponential_injective and exponential_zero
    := by rw [← exponential_zero]; exact exponential_injective x 0



open Arta.Almanac.Sets

Theorem real_power_product
  Let x, y, q ∈ ℝ.
  Suppose 0 ≤ x.
  Suppose 0 ≤ y.
  Then, under total real power at a zero base, (x ⋅ y) ^ q = x ^ q ⋅ y ^ q.
Proof
  Because 0 ≤ x, (x ⋅ y) ^ q = x ^ q ⋅ y ^ q, since 0 ≤ y
    := Real.mul_rpow (‹0 ≤ x›) (‹0 ≤ y›)

Theorem real_power_negative
  Let x, q ∈ ℝ.
  Suppose 0 < x.
  Then x ^ (-q) = (x ^ q)⁻¹.
Proof
  Because 0 < x, x ^ (-q) = (x ^ q)⁻¹, as desired
    := Real.rpow_neg (‹0 < x›).le q

Theorem real_power_positive
  Let x, q ∈ ℝ.
  Suppose 0 < x.
  Then 0 < x ^ q.
Proof
  Because 0 < x, 0 < x ^ q, as desired
    := Real.rpow_pos_of_pos (‹0 < x›) q

Theorem real_power_multiply
  Let x, p, q ∈ ℝ.
  Suppose 0 < x.
  Then x ^ (p ⋅ q) = (x ^ p) ^ q.
Proof
  Because 0 < x, x ^ (p ⋅ q) = (x ^ p) ^ q, as desired
    := Real.rpow_mul (‹0 < x›).le p q

Theorem real_power_zero
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then x ^ (0 : ℝ) = 1.
Proof
  By the definition of exponentiation, x ^ (0 : ℝ) = ((x : ℂ) ^ (0 : ℂ)).re
    := Real.rpow_def x 0
  We have (x : ℂ) ^ (0 : ℂ) = 1
    := Complex.cpow_zero (x : ℂ)
  Hence x ^ (0 : ℝ) = 1
    := by rw [‹x ^ (0 : ℝ) = ((x : ℂ) ^ (0 : ℂ)).re›, this, Complex.one_re]

Theorem real_power_one
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then x ^ (1 : ℝ) = x.
Proof
  By the definition of exponentiation, x ^ (1 : ℝ) = ((x : ℂ) ^ (1 : ℂ)).re
    := Real.rpow_def x 1
  We have (x : ℂ) ^ (1 : ℂ) = (x : ℂ)
    := Complex.cpow_one (x : ℂ)
  Hence x ^ (1 : ℝ) = x
    := by rw [‹x ^ (1 : ℝ) = ((x : ℂ) ^ (1 : ℂ)).re›, this, Complex.ofReal_re]

Theorem one_real_power
  Let q ∈ ℝ.
  Then (1 : ℝ) ^ q = 1.
Proof
  By the definition of exponentiation, (1 : ℝ) ^ q = ((1 : ℂ) ^ (q : ℂ)).re
    := Real.rpow_def 1 q
  We have (1 : ℂ) ^ (q : ℂ) = 1
    := Complex.one_cpow (q : ℂ)
  Hence (1 : ℝ) ^ q = 1
    := by rw [‹(1 : ℝ) ^ q = ((1 : ℂ) ^ (q : ℂ)).re›, this, Complex.one_re]

attribute [junk_condition] exponential_positive

@[junk_condition]
Theorem positive_value_power_positive
  Let x : {r : ℝ // 0 < r} and q ∈ ℝ.
  Then 0 < (x : ℝ) ^ q.
Proof
  By Arta.Almanac.Reals.positive_value_positive, 0 < (x : ℝ)
    := Arta.Almanac.Reals.positive_value_positive x
  By real_power_positive, 0 < (x : ℝ) ^ q, as desired
    := real_power_positive (x := (x : ℝ)) (q := q) this

@[junk_condition]
Theorem positive_value_power_nonzero
  Let x : {r : ℝ // 0 < r} and q ∈ ℝ.
  Then (x : ℝ) ^ q ≠ 0.
Proof
  The desired result follows from positive_value_power_positive
    := (positive_value_power_positive x q).ne'

@[junk_condition]
Theorem positive_power_list_product
  Let X be a set.
  Let xs : List X and f : X → {r : ℝ // 0 < r} and q : X → ℝ.
  Then 0 < (xs.map fun x ↦ (f x : ℝ) ^ q x).prod.
Proof
  We claim that ∀ y ∈ xs.map (fun x ↦ (f x : ℝ) ^ q x), 0 < y
    Let y ∈ xs.map (fun x ↦ (f x : ℝ) ^ q x)
    Choose x ∈ xs such that (f x) ^ q x = y, and call this preimage using List.mem_map
      := List.mem_map.mp this
    Note that 0 < (f x : ℝ)
      := (f x).property
    Then 0 < (f x : ℝ) ^ q x
      := Real.rpow_pos_of_pos this (q x)
    Hence 0 < y, as desired using preimage
      := by rw [← preimage.2]; exact this
  Then 0 < (xs.map fun x ↦ (f x : ℝ) ^ q x).prod, as desired
    := List.prod_pos this

@[junk_condition]
Theorem positive_power_list_product_nonzero
  Let X be a set.
  Let xs : List X and f : X → {r : ℝ // 0 < r} and q : X → ℝ.
  Then (xs.map fun x ↦ (f x : ℝ) ^ q x).prod ≠ 0.
Proof
  By positive_power_list_product, (xs.map fun x ↦ (f x : ℝ) ^ q x).prod ≠ 0, as desired
    := (positive_power_list_product xs f q).ne'



Theorem exponential_subtract
  Let x, y ∈ ℝ.
  Then exp (x - y) = exp x / exp y.
Proof
  By exponential_nonzero, exp y ≠ 0
    := exponential_nonzero y
  By exponential_add, exp (x - y) = exp x / exp y, as desired
    := by rw [eq_div_iff this, ← exponential_add, sub_add_cancel]

Theorem exponential_multiply
  Let x, y ∈ ℝ.
  Then exp (x ⋅ y) = (exp x) ^ y.
Proof
  By exponential_positive, 0 < exp x
    := exponential_positive x
  We have (exp x) ^ y = exp (log (exp x) ⋅ y)
    := Real.rpow_def_of_pos this y
  By logarithm_exponential, exp (x ⋅ y) = (exp x) ^ y, as desired
    := by rw [this, logarithm_exponential]

Theorem logarithm_one
  Real.log 1 = 0.
Proof
  The desired result follows from logarithm_exponential and exponential_zero
    := by rw [← exponential_zero]; exact logarithm_exponential 0

Theorem logarithm_integer_power
  Let x ∈ ℝ and n ∈ ℤ.
  Suppose 0 < x.
  Then Real.log (x ^ n) = n ⋅ Real.log x.
Proof
  Because 0 < x, x ^ n = exp (log x ⋅ (n : ℝ))
    := by rw [← Real.rpow_intCast, Real.rpow_def_of_pos ‹0 < x›]
  By logarithm_exponential, Real.log (x ^ n) = n ⋅ Real.log x, as desired
    := by rw [this, logarithm_exponential, mul_comm]

Theorem logarithm_natural_power
  Let x ∈ ℝ and n ∈ ℕ.
  Suppose 0 < x.
  Then Real.log (x ^ n) = n ⋅ Real.log x.
Proof
  By logarithm_integer_power, Real.log (x ^ (n : ℤ)) = (n : ℤ) ⋅ Real.log x
    := logarithm_integer_power (x := x) (n := (n : ℤ)) ‹0 < x›
  Hence Real.log (x ^ n) = n ⋅ Real.log x
    := by simp only [zpow_natCast, Int.cast_natCast] at this; exact this

Theorem exponential_natural_multiply
  Let x ∈ ℝ and n ∈ ℕ.
  Then Real.exp (n ⋅ x) = Real.exp x ^ n.
Proof
  By exponential_multiply, Real.exp (x ⋅ (n : ℝ)) = Real.exp x ^ (n : ℝ)
    := exponential_multiply x (n : ℝ)
  Hence Real.exp (n ⋅ x) = Real.exp x ^ n
    := by rw [mul_comm (n : ℝ) x]; simp only [Real.rpow_natCast] at this; exact this

Theorem logarithm_nonzero_product
  Let x, y ∈ ℝ.
  Suppose x ≠ 0.
  Suppose y ≠ 0.
  Then, under total logarithm at a negative argument, Real.log (x ⋅ y) = Real.log x + Real.log y.
Proof
  Because x ≠ 0, Real.log (x ⋅ y) = Real.log x + Real.log y, since y ≠ 0
    := Real.log_mul (‹x ≠ 0›) (‹y ≠ 0›)

Theorem real_power_negative_base
  Let x, q ∈ ℝ.
  Suppose x < 0.
  Then, under total real power at a negative base and total logarithm at a negative argument,
    x ^ q = Real.exp (Real.log x ⋅ q) ⋅ Real.cos (q ⋅ Real.pi).
Proof
  Because x < 0, x ^ q = Real.exp (Real.log x ⋅ q) ⋅ Real.cos (q ⋅ Real.pi), as desired
    := Real.rpow_def_of_neg (‹x < 0›) q

Theorem real_power_positive_base
  Let x, q ∈ ℝ.
  Suppose 0 < x.
  Then x ^ q = Real.exp (Real.log x ⋅ q).
Proof
  Because 0 < x, x ^ q = Real.exp (Real.log x ⋅ q), as desired
    := Real.rpow_def_of_pos (‹0 < x›) q

Theorem zero_real_power
  Let q ∈ ℝ.
  Suppose q ≠ 0.
  Then, under total real power at a zero base, (0 : ℝ) ^ q = 0.
Proof
  Because q ≠ 0, (0 : ℝ) ^ q = 0, as desired
    := Real.zero_rpow (‹q ≠ 0›)



Theorem logarithm_real_power
  Let x, q ∈ ℝ.
  Suppose 0 < x.
  Then Real.log (x ^ q) = q ⋅ Real.log x.
Proof
  Because 0 < x, Real.log (x ^ q) = q ⋅ Real.log x, as desired
    := Real.log_rpow (‹0 < x›) q

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "Prop-valued instances"
  Nat.instStarOrderedRing, StarOrderedRing.toExistsAddOfLE
-- END scope plumbing

end Arta.Almanac.ElementaryFunctions
