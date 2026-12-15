import ArtaReader.Almanac.Naturals
import ArtaReader.Almanac.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Defs

namespace Arta.Almanac.Reals

open Arta.Almanac.Functions

arta_chunk

-- The junk values a source relies on deliberately when it divides or inverts at zero, raises
-- zero to a negative integer power, or takes the square root of a negative number
-- (`Arta.Junk.Convention`).
register_junk_convention "total real division" for "division" on ℝ at "x1 = 0"
  real_divide_by_zero : ∀ x : ℝ, x / 0 = 0 := div_zero

register_junk_convention "total real inversion" for "inverse" on ℝ at "x0 = 0"
  real_inverse_of_zero : (0 : ℝ)⁻¹ = 0 := inv_zero

register_junk_convention "total rational division" for "division" on ℚ at "x1 = 0"
  rational_divide_by_zero : ∀ q : ℚ, q / 0 = 0 := div_zero

register_junk_convention "total rational inversion" for "inverse" on ℚ at "x0 = 0"
  rational_inverse_of_zero : (0 : ℚ)⁻¹ = 0 := inv_zero

register_junk_convention "total integer power at a zero base" for "integer power" at "x0 = 0"
  integer_power_of_zero : ∀ n : ℤ, n ≠ 0 → (0 : ℝ) ^ n = 0 := fun n h => zero_zpow n h

register_junk_convention "total square root at a negative argument" for "Real.sqrt" on ℝ
    at "x0 < 0"
  square_root_of_negative : ∀ x : ℝ, x < 0 → √x = 0 := fun _ hx => Real.sqrt_eq_zero_of_nonpos hx.le

Definition nonnegative
  Let x ∈ ℝ.
  x is nonnegative iff 0 ≤ x.

Definition positive
  Let x ∈ ℝ.
  x is positive iff 0 < x.

Theorem div_lt_one
  Let a, b ∈ ℝ.
  Suppose 0 < b.
  Then a / b < 1 ↔ a < b.
Proof
  Because 0 < b, a / b < 1 ↔ a < b, as desired
    := _root_.div_lt_one (‹0 < b›)

Theorem bernoulli (Bernoulli's inequality)
  Let x ∈ ℝ and n ∈ ℕ.
  Suppose -2 ≤ x.
  Then 1 + n ⋅ x ≤ (1 + x) ^ n.
Proof
  Because -2 ≤ x, 1 + n ⋅ x ≤ (1 + x) ^ n, as desired
    := one_add_mul_le_pow (‹-2 ≤ x›) n

open Arta.Almanac.Field

Theorem power_successor
  Let x ∈ ℝ and n ∈ ℕ.
  Then x ^ (n + 1) = x ^ n ⋅ x.
Proof
  Then x ^ (n + 1) = x ^ n ⋅ x, as desired
    := pow_succ x n

Theorem power_monotone
  Let x ∈ ℝ and n, m ∈ ℕ.
  Suppose 1 ≤ x.
  Suppose n ≤ m.
  Then x ^ n ≤ x ^ m.
Proof
  Because 1 ≤ x, x ^ n ≤ x ^ m, since n ≤ m
    := pow_le_pow_right₀ (‹1 ≤ x›) (‹n ≤ m›)

Theorem multiply_nonnegative
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a.
  Suppose 0 ≤ b.
  Then 0 ≤ a ⋅ b.
Proof
  Because 0 ≤ a, 0 ≤ a ⋅ b, since 0 ≤ b
    := mul_nonneg (‹0 ≤ a›) (‹0 ≤ b›)

Theorem multiply_le_left
  Let a, b, c ∈ ℝ.
  Suppose a ≤ b.
  Suppose 0 ≤ c.
  Then c ⋅ a ≤ c ⋅ b.
Proof
  Because a ≤ b, c ⋅ a ≤ c ⋅ b, since 0 ≤ c
    := mul_le_mul_of_nonneg_left (‹a ≤ b›) (‹0 ≤ c›)

Theorem multiply_le_right
  Let a, b, c ∈ ℝ.
  Suppose a ≤ b.
  Suppose 0 ≤ c.
  Then a ⋅ c ≤ b ⋅ c.
Proof
  Because a ≤ b, a ⋅ c ≤ b ⋅ c, since 0 ≤ c
    := mul_le_mul_of_nonneg_right (‹a ≤ b›) (‹0 ≤ c›)

Theorem subtract_nonnegative
  Let a, b ∈ ℝ.
  Then 0 ≤ b - a ↔ a ≤ b.
Proof
  Then 0 ≤ b - a ↔ a ≤ b, as desired
    := sub_nonneg

Theorem reals_are_field
  ℝ, with the addition, multiplication, negation, inversion, zero and one, is a field.
Proof
  Then ℝ, with the addition, multiplication, negation, inversion, zero and one, is a field, as desired
    := ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      (fun a ↦ mul_inv_cancel₀ (a := a)), inv_zero, mul_add, exists_pair_ne ℝ⟩



variable {I : Type*}

@[junk_condition]
Theorem indexed_positive_power_ne_zero
  Let s : I → ℝ.
  Suppose ∀ i, 0 < s i.
  Let i ∈ I and n ∈ ℕ.
  Then (s i) ^ n ≠ 0.
Proof
  Because ∀ i, 0 < s i, 0 < s i
    := (‹∀ i, 0 < s i›) i
  Then (s i) ^ n ≠ 0, as desired
    := pow_ne_zero n this.ne'



Theorem nonnegative_square_root
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then √(x ^ 2) = x.
Proof
  Because 0 ≤ x, √(x ^ 2) = x
    := Real.sqrt_sq (‹0 ≤ x›)

Theorem absolute_le_square_root
  Let x, y ∈ ℝ.
  Suppose 0 ≤ y.
  Suppose x ^ 2 ≤ y.
  Then |x| ≤ √y.
Proof
  Because x ^ 2 ≤ y, |x| ≤ √y
    := Real.abs_le_sqrt (‹x ^ 2 ≤ y›)

Theorem le_absolute
  Let x ∈ ℝ.
  Then x ≤ |x|.
Proof
  Then x ≤ |x|
    := le_abs_self x

Theorem square_root_monotone
  Let x, y ∈ ℝ.
  Suppose x ≤ y.
  Then, under total square root at a negative argument, √x ≤ √y.
Proof
  Because x ≤ y, √x ≤ √y
    := Real.sqrt_le_sqrt (‹x ≤ y›)

Theorem equal_of_nonnegative_squares
  Let x, y ∈ ℝ.
  Suppose 0 ≤ x.
  Suppose 0 ≤ y.
  Suppose x ^ 2 = y ^ 2.
  Then x = y.
Proof
  Because 0 ≤ x ∧ 0 ≤ y,
      x = y, since x ^ 2 = y ^ 2
    := (sq_eq_sq₀ ‹0 ≤ x ∧ 0 ≤ y›.1 ‹0 ≤ x ∧ 0 ≤ y›.2).mp ‹x ^ 2 = y ^ 2›

Theorem nonnegative_nth_root
  Let r ∈ ℝ and n ∈ ℕ.
  Suppose 0 ≤ r and 0 < n.
  Then ∃ x : ℝ, 0 ≤ x ∧ x ^ n = r.
Proof
  We have 0 ≤ r ^ ((n : ℝ)⁻¹)
    := Real.rpow_nonneg ‹0 ≤ r› _
  Then (r ^ ((n : ℝ)⁻¹)) ^ n = r
    := Real.rpow_inv_natCast_pow ‹0 ≤ r› (by omega)
  Then ∃ x : ℝ, 0 ≤ x ∧ x ^ n = r
    := ⟨r ^ ((n : ℝ)⁻¹), ‹0 ≤ r ^ ((n : ℝ)⁻¹)›, this⟩

Theorem power_decreasing
  Let x ∈ ℝ and m, n ∈ ℕ.
  Suppose 0 ≤ x and x ≤ 1 and m ≤ n.
  Then x ^ n ≤ x ^ m.
Proof
  Then x ^ n ≤ x ^ m
    := pow_le_pow_of_le_one ‹0 ≤ x› ‹x ≤ 1› ‹m ≤ n›

Theorem power_nonnegative
  Let x ∈ ℝ and n ∈ ℕ.
  Suppose 0 ≤ x.
  Then 0 ≤ x ^ n.
Proof
  Because 0 ≤ x, 0 ≤ x ^ n
    := pow_nonneg (‹0 ≤ x›) n

open scoped BigOperators

Theorem sum_real_monotone
  Let n ∈ ℕ and f, g : Fin n → ℝ.
  Suppose ∀ i, f i ≤ g i.
  Then (∑ i, f i) ≤ ∑ i, g i.
Proof
  Because ∀ i, f i ≤ g i, (∑ i, f i) ≤ ∑ i, g i
    := Finset.sum_le_sum (fun i _ ↦ (‹∀ i, f i ≤ g i›) i)



Theorem natural_ceiling
  Let x ∈ ℝ.
  Then x ≤ (Nat.ceil x).
Proof
  Then x ≤ (Nat.ceil x), as desired
    := Nat.le_ceil x
@[junk_condition]
Theorem power_positive
  Let x ∈ ℝ and n ∈ ℕ.
  Suppose 0 < x.
  Then 0 < x^n.
Proof
  Then 0 < x^n, as desired
    := pow_pos ‹0 < x› n

Theorem divide_le_divide
  Let a, b, c, d ∈ ℝ.
  Suppose 0 < b and 0 < d.
  Then a / b ≤ c / d ↔ a ⋅ d ≤ c ⋅ b.
Proof
  Then a / b ≤ c / d ↔ a ⋅ d ≤ c ⋅ b, as desired
    := div_le_div_iff₀ ‹0 < b› ‹0 < d›

Theorem divide_equal
  Let a, b, c, d ∈ ℝ.
  Suppose b ≠ 0 and d ≠ 0.
  Then a / b = c / d ↔ a ⋅ d = c ⋅ b.
Proof
  Then a / b = c / d ↔ a ⋅ d = c ⋅ b, as desired
    := div_eq_div_iff ‹b ≠ 0› ‹d ≠ 0›

Theorem power_multiply
  Let x, y ∈ ℝ and n ∈ ℕ.
  Then (x⋅y)^n = x^n⋅y^n.
Proof
  Then (x⋅y)^n = x^n⋅y^n, as desired
    := mul_pow x y n

Theorem power_iterate
  Let x ∈ ℝ and m, n ∈ ℕ.
  Then x^(m⋅n) = (x^m)^n.
Proof
  Then x^(m⋅n) = (x^m)^n, as desired
    := pow_mul x m n

Theorem power_sum
  Let x ∈ ℝ and m, n ∈ ℕ.
  Then x^(m+n) = x^m⋅x^n.
Proof
  Then x^(m+n) = x^m⋅x^n, as desired
    := pow_add x m n

Theorem natural_nonnegative
  Let n ∈ ℕ.
  Then (0 : ℝ) ≤ n.
Proof
  Then (0 : ℝ) ≤ n, as desired
    := Nat.cast_nonneg n

@[junk_condition]
Theorem natural_positive
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (0 : ℝ) < n.
Proof
  Then (0 : ℝ) < n, as desired
    := Nat.cast_pos.mpr ‹0 < n›

Theorem natural_cast_le
  Let m, n ∈ ℕ.
  Then (m : ℝ) ≤ n ↔ m ≤ n.
Proof
  Then (m : ℝ) ≤ n ↔ m ≤ n, as desired
    := Nat.cast_le

Theorem natural_cast_lt
  Let m, n ∈ ℕ.
  Then (m : ℝ) < n ↔ m < n.
Proof
  Then (m : ℝ) < n ↔ m < n, as desired
    := Nat.cast_lt

Theorem natural_cast_power
  Let m, n ∈ ℕ.
  Then ((m^n : ℕ)) = (m : ℝ)^n.
Proof
  Then ((m^n : ℕ)) = (m : ℝ)^n, as desired
    := Nat.cast_pow m n

Theorem natural_cast_product
  Let m, n ∈ ℕ.
  Then ((m⋅n : ℕ)) = (m : ℝ)⋅(n).
Proof
  Then ((m⋅n : ℕ)) = (m : ℝ)⋅(n), as desired
    := Nat.cast_mul m n

@[junk_condition]
Theorem positive_nonzero
  Let x ∈ ℝ.
  Suppose 0 < x.
  Then x ≠ 0.
Proof
  Then x ≠ 0, as desired
    := ne_of_gt ‹0 < x›

Theorem natural_cast_three
  ((3 : ℕ) : ℝ) = 3.
Proof
  Then ((3 : ℕ) : ℝ) = 3, as desired
    := rfl

@[junk_condition]
Theorem natural_power_nonzero_of_square_lower_bound
  Let a, b, c, n ∈ ℕ.
  Suppose a ≤ b^2.
  Suppose c+1 ≤ a.
  Then (b : ℝ)^n ≠ 0.
Proof
  Because a ≤ b^2, 0 < b, since c + 1 ≤ a
    := by nlinarith [(‹a ≤ b^2›), (‹c+1 ≤ a›)]
  By natural_positive, (0 : ℝ) < b
    := natural_positive this
  By power_positive, 0 < (b : ℝ)^n
    := power_positive (n := n) this
  By positive_nonzero, (b : ℝ)^n ≠ 0, as desired
    := positive_nonzero this



Theorem divide_le_iff
  Let a, b, c ∈ ℝ.
  Suppose 0 < b.
  Then a / b ≤ c ↔ a ≤ c ⋅ b.
Proof
  Then a / b ≤ c ↔ a ≤ c ⋅ b, as desired
    := div_le_iff₀ ‹0 < b›

Theorem le_divide_iff
  Let a, b, c ∈ ℝ.
  Suppose 0 < c.
  Then a ≤ b / c ↔ a ⋅ c ≤ b.
Proof
  Then a ≤ b / c ↔ a ⋅ c ≤ b, as desired
    := le_div_iff₀ ‹0 < c›

Theorem lt_divide_iff
  Let a, b, c ∈ ℝ.
  Suppose 0 < c.
  Then a < b / c ↔ a ⋅ c < b.
Proof
  Then a < b / c ↔ a ⋅ c < b, as desired
    := lt_div_iff₀ ‹0 < c›

Theorem divide_nonnegative
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a and 0 < b.
  Then 0 ≤ a / b.
Proof
  Then 0 ≤ a / b, as desired
    := div_nonneg ‹0 ≤ a› ‹0 < b›.le

Theorem maximum_le
  Let a, b, c ∈ ℝ.
  Then max a b ≤ c ↔ a ≤ c ∧ b ≤ c.
Proof
  Then max a b ≤ c ↔ a ≤ c ∧ b ≤ c, as desired
    := max_le_iff

Theorem le_maximum_left
  Let a, b ∈ ℝ.
  Then a ≤ max a b.
Proof
  Then a ≤ max a b, as desired
    := le_max_left a b

Theorem le_maximum_right
  Let a, b ∈ ℝ.
  Then b ≤ max a b.
Proof
  Then b ≤ max a b, as desired
    := le_max_right a b

Theorem natural_cast_maximum
  Let a, b ∈ ℕ.
  Then ((max a b)) = max (a : ℝ) (b).
Proof
  Then ((max a b)) = max (a : ℝ) b, as desired
    := Nat.cast_max a b

Theorem sqrt_nonnegative
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then 0 ≤ Real.sqrt x.
Proof
  Then 0 ≤ Real.sqrt x, as desired
    := Real.sqrt_nonneg x

Theorem sqrt_square
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then Real.sqrt x ^ 2 = x.
Proof
  Then Real.sqrt x ^ 2 = x, as desired
    := Real.sq_sqrt ‹0 ≤ x›

@[junk_condition]
Theorem sqrt_positive
  Let x ∈ ℝ.
  Suppose 0 < x.
  Then 0 < Real.sqrt x.
Proof
  Then 0 < Real.sqrt x, as desired
    := Real.sqrt_pos.mpr ‹0 < x›

Theorem le_sqrt_iff
  Let x, y ∈ ℝ.
  Suppose 0 ≤ x and 0 ≤ y.
  Then x ≤ Real.sqrt y ↔ x ^ 2 ≤ y.
Proof
  Then x ≤ Real.sqrt y ↔ x ^ 2 ≤ y, as desired
    := Real.le_sqrt ‹0 ≤ x› ‹0 ≤ y›

Theorem ceiling_lt_add_one
  Let x ∈ ℝ.
  Suppose 0 ≤ x.
  Then (Nat.ceil x) < x + 1.
Proof
  Then (Nat.ceil x) < x + 1, as desired
    := Nat.ceil_lt_add_one ‹0 ≤ x›

Theorem divide_power
  Let x, y ∈ ℝ and n ∈ ℕ.
  Suppose y ≠ 0.
  Then (x / y) ^ n = x ^ n / y ^ n.
Proof
  Then (x / y) ^ n = x ^ n / y ^ n, as desired
    := div_pow x y n

Theorem power_le_power
  Let x, y ∈ ℝ and n ∈ ℕ.
  Suppose 0 ≤ x and x ≤ y.
  Then x ^ n ≤ y ^ n.
Proof
  Then x ^ n ≤ y ^ n, as desired
    := pow_le_pow_left₀ ‹0 ≤ x› ‹x ≤ y› n

Theorem divide_monotone_numerator
  Let a, b, c ∈ ℝ.
  Suppose a ≤ b and 0 < c.
  Then a / c ≤ b / c.
Proof
  Then a / c ≤ b / c, as desired
    := div_le_div_of_nonneg_right ‹a ≤ b› ‹0 < c›.le

Theorem divide_antitone_denominator
  Let a, b, c ∈ ℝ.
  Suppose 0 ≤ a and 0 < b and b ≤ c.
  Then a / c ≤ a / b.
Proof
  Then a / c ≤ a / b, as desired
    := div_le_div_of_nonneg_left ‹0 ≤ a› ‹0 < b› ‹b ≤ c›

Theorem divide_multiply_cancel
  Let a, b ∈ ℝ.
  Suppose b ≠ 0.
  Then a / b ⋅ b = a.
Proof
  Then a / b ⋅ b = a, as desired
    := div_mul_cancel₀ a ‹b ≠ 0›

Theorem multiply_positive
  Let a, b ∈ ℝ.
  Suppose 0 < a and 0 < b.
  Then 0 < a ⋅ b.
Proof
  Then 0 < a ⋅ b, as desired
    := mul_pos ‹0 < a› ‹0 < b›

@[junk_condition]
Theorem natural_nonzero_of_positive_power_bound
  Let a, n, b ∈ ℕ.
  Suppose (a+1)^n ≤ b.
  Then (b : ℝ) ≠ 0.
Proof
  We have 0 < (a+1)^n
    := Nat.pow_pos (by omega)
  We have 0 < b
    := by omega
  We have (0 : ℝ) < b
    := natural_positive this
  Then (b : ℝ) ≠ 0, as desired
    := positive_nonzero this

@[junk_condition]
Theorem natural_power_nonzero_of_positive_power_bound
  Let a, n, b, q ∈ ℕ.
  Suppose (a+1)^n ≤ b.
  Then (b : ℝ)^q ≠ 0.
Proof
  By natural_nonzero_of_positive_power_bound, (b : ℝ) ≠ 0
    := natural_nonzero_of_positive_power_bound ‹(a+1)^n ≤ b›
  Then (b : ℝ)^q ≠ 0, as desired
    := pow_ne_zero q this

@[junk_condition]
Theorem natural_sqrt_positive_of_positive_power_bound
  Let a, n, b ∈ ℕ.
  Suppose (a+1)^n ≤ b.
  Then 0 < Real.sqrt (b).
Proof
  We have 0 < (a+1)^n
    := Nat.pow_pos (by omega)
  We have 0 < b
    := by omega
  We have (0 : ℝ) < b
    := natural_positive this
  By sqrt_positive, 0 < Real.sqrt b, as desired
    := sqrt_positive this

@[junk_condition]
Theorem natural_sqrt_nonzero_of_positive_power_bound
  Let a, n, b ∈ ℕ.
  Suppose (a+1)^n ≤ b.
  Then Real.sqrt b ≠ 0.
Proof
  By natural_sqrt_positive_of_positive_power_bound, 0 < Real.sqrt b
    := natural_sqrt_positive_of_positive_power_bound ‹(a+1)^n ≤ b›
  By positive_nonzero, Real.sqrt b ≠ 0, as desired
    := positive_nonzero this

Theorem divide_divide
  Let a, b, c ∈ ℝ.
  Suppose b ≠ 0 and c ≠ 0.
  Then a / b / c = a / (b⋅c).
Proof
  Then a / b / c = a / (b⋅c), as desired
    := div_div a b c

Theorem reciprocal_ratio
  Let a, b ∈ ℝ.
  Suppose a ≠ 0 and b ≠ 0.
  Then 1 / (a/b) = b/a.
Proof
  Then 1 / (a/b) = b/a, as desired
    := by simp only [one_div, inv_div]

Theorem natural_cast_sum
  Let m, n ∈ ℕ.
  Then ((m+n : ℕ)) = (m : ℝ)+(n).
Proof
  Then ((m+n : ℕ)) = (m : ℝ)+(n), as desired
    := Nat.cast_add m n

Theorem natural_cast_zero
  ((0 : ℕ) : ℝ) = 0.
Proof
  Then ((0 : ℕ) : ℝ) = 0, as desired
    := Nat.cast_zero

Theorem natural_cast_one
  ((1 : ℕ) : ℝ) = 1.
Proof
  Then ((1 : ℕ) : ℝ) = 1, as desired
    := Nat.cast_one

Theorem natural_one_lt
  Let n ∈ ℕ.
  Suppose 1 < n.
  Then (1 : ℝ) < n.
Proof
  Then (1 : ℝ) < n, as desired
    := Nat.one_lt_cast.mpr ‹1 < n›

Theorem divide_positive
  Let a, b ∈ ℝ.
  Suppose 0 < a and 0 < b.
  Then 0 < a/b.
Proof
  Then 0 < a/b, as desired
    := div_pos ‹0 < a› ‹0 < b›

@[junk_condition]
Theorem natural_positive_of_one_lt
  Let n ∈ ℕ.
  Suppose 1 < n.
  Then (0 : ℝ) < n.
Proof
  We have 0 < n
    := by omega
  By natural_positive, (0 : ℝ) < n, as desired
    := natural_positive this

@[junk_condition]
Theorem power_nonzero_of_positive_lower_bound
  Let a, b ∈ ℝ and n ∈ ℕ.
  Suppose 0 < a and a ≤ b.
  Then b^n ≠ 0.
Proof
  We have 0 < b
    := by linarith
  By power_positive, 0 < b^n
    := power_positive (n := n) this
  By positive_nonzero, b^n ≠ 0, as desired
    := positive_nonzero this

Theorem positive_sum
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a and 0 < b.
  Then 0 < a+b.
Proof
  Then 0 < a+b, as desired
    := add_pos_of_nonneg_of_pos ‹0 ≤ a› ‹0 < b›

@[junk_condition]
Theorem positive_of_square_lt
  Let x, y ∈ ℝ.
  Suppose x ^ 2 < y.
  Then 0 < y.
Proof
  We have 0 ≤ x ^ 2
    := by positivity
  Then 0 < y, as desired
    := by linarith



Theorem real_square_nonnegative
  Let x ∈ ℝ.
  Then 0 ≤ x ^ 2.
Proof
  Then 0 ≤ x ^ 2, as desired
    := _root_.sq_nonneg x



Theorem square_root_nonnegative
  Let r ∈ ℝ.
  Suppose 0 ≤ r.
  Then 0 ≤ √r.
Proof
  Then 0 ≤ √r, as desired
    := Real.sqrt_nonneg r

Theorem square_root_squared
  Let r ∈ ℝ.
  Suppose 0 ≤ r.
  Then (√r) ^ 2 = r.
Proof
  Then (√r) ^ 2 = r, as desired
    := Real.sq_sqrt this

Theorem square_root_zero
  Let r ∈ ℝ.
  Suppose 0 ≤ r.
  Then √r = 0 ↔ r = 0.
Proof
  Then √r = 0 ↔ r = 0, as desired
    := Real.sqrt_eq_zero this

Theorem nonnegative_square_equality
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a and 0 ≤ b.
  Then a ^ 2 = b ^ 2 ↔ a = b.
Proof
  Then a ^ 2 = b ^ 2 ↔ a = b, as desired
    := sq_eq_sq₀ ‹0 ≤ a› ‹0 ≤ b›

Theorem nonnegative_square_comparison
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a and 0 ≤ b.
  Then a ^ 2 ≤ b ^ 2 ↔ a ≤ b.
Proof
  Then a ^ 2 ≤ b ^ 2 ↔ a ≤ b, as desired
    := sq_le_sq₀ ‹0 ≤ a› ‹0 ≤ b›

Theorem divide_square_twice
  Let a, b ∈ ℝ.
  Suppose b ≠ 0.
  Then (a / b ^ 2 ⋅ b) ⋅ b = a.
Proof
  We have (a / b ^ 2 ⋅ b) ⋅ b = a / b ^ 2 ⋅ b ^ 2
    := by ring
  Then (a / b ^ 2 ⋅ b) ⋅ b = a, as desired
    := by rw [this, div_mul_cancel₀ a (by simp [‹b ≠ 0›])]

Theorem square_product_zero
  Let a, b ∈ ℝ.
  Suppose b ≠ 0 and a ^ 2 ⋅ b ^ 2 = 0.
  Then a = 0.
Proof
  By mul_eq_zero, a ^ 2 = 0 ∨ b ^ 2 = 0
    := mul_eq_zero.mp ‹a ^ 2 ⋅ b ^ 2 = 0›
  Note b ^ 2 ≠ 0
    := pow_ne_zero 2 ‹b ≠ 0›
  Hence a ^ 2 = 0
    := ‹a ^ 2 = 0 ∨ b ^ 2 = 0›.resolve_right this
  Then a = 0, as desired
    := eq_zero_of_pow_eq_zero this

Theorem cancel_square_factor
  Let a, b, c ∈ ℝ.
  Suppose b ≠ 0 and a ⋅ b ^ 2 = c ⋅ b ^ 2.
  Then a = c.
Proof
  Then a = c, as desired
    := mul_right_cancel₀ (by simp [‹b ≠ 0›]) ‹a ⋅ b ^ 2 = c ⋅ b ^ 2›



Theorem divide_multiply
  Let a, b ∈ ℝ.
  Suppose b ≠ 0.
  Then a / b ⋅ b = a.
Proof
  Because b ≠ 0, a / b ⋅ b = a, as desired
    := div_mul_cancel₀ a (‹b ≠ 0›)

Theorem division_eq_iff
  Let a, b, c ∈ ℝ.
  Suppose b ≠ 0.
  Then a / b = c ↔ a = c ⋅ b.
Proof
  Because b ≠ 0, a / b = c ↔ a = c ⋅ b, as desired
    := div_eq_iff (‹b ≠ 0›)

Theorem product_nonzero
  Let a, b ∈ ℝ.
  Suppose a ≠ 0.
  Suppose b ≠ 0.
  Then a ⋅ b ≠ 0.
Proof
  Because a ≠ 0, a ⋅ b ≠ 0, since b ≠ 0
    := mul_ne_zero (‹a ≠ 0›) (‹b ≠ 0›)

Theorem cancel_right_nonzero
  Let a, b, c ∈ ℝ.
  Suppose c ≠ 0.
  Suppose a ⋅ c = b ⋅ c.
  Then a = b.
Proof
  Because a ⋅ c = b ⋅ c, a = b, since c ≠ 0
    := mul_right_cancel₀ (‹c ≠ 0›) (‹a ⋅ c = b ⋅ c›)

Theorem divide_self
  Let a ∈ ℝ.
  Suppose a ≠ 0.
  Then a / a = 1.
Proof
  Because a ≠ 0, a / a = 1, as desired
    := div_self (‹a ≠ 0›)



Theorem multiply_zero
  Let a ∈ ℝ.
  Then a ⋅ 0 = 0.
Proof
  We have a ⋅ (0 + 0) = a ⋅ 0 + a ⋅ 0
    := mul_add a 0 0
  This implies that a ⋅ 0 + a ⋅ 0 = a ⋅ 0 + 0
    := by rw [← this, _root_.zero_add, _root_.add_zero]
  Hence a ⋅ 0 = 0
    := add_left_cancel this

Theorem zero_multiply
  Let a ∈ ℝ.
  Then 0 ⋅ a = 0.
Proof
  We have 0 ⋅ a = a ⋅ 0
    := mul_comm 0 a
  The desired result follows from this and multiply_zero
    := by rw [this, multiply_zero]

Theorem multiply_one
  Let a ∈ ℝ.
  Then a ⋅ 1 = a.
Proof
  We have a ⋅ 1
      = 1 ⋅ a
        := mul_comm a 1
      = a
        := _root_.one_mul a

Theorem one_multiply
  Let a ∈ ℝ.
  Then 1 ⋅ a = a.
Proof
  The desired result follows from multiply_one
    := by rw [_root_.mul_comm]; exact multiply_one a

Theorem add_zero
  Let a ∈ ℝ.
  Then a + 0 = a.
Proof
  We have a + 0
      = 0 + a
        := add_comm a 0
      = a
        := _root_.zero_add a

Theorem zero_add
  Let a ∈ ℝ.
  Then 0 + a = a.
Proof
  The desired result follows from add_zero
    := by rw [_root_.add_comm]; exact add_zero a

Theorem product_zero
  Let a, b ∈ ℝ.
  Then a ⋅ b = 0 ↔ a = 0 ∨ b = 0.
Proof
  We consider the cases of a = 0
  Case a = 0
    Because a = 0, a ⋅ b = 0 ↔ a = 0 ∨ b = 0
      := by simp only [‹a = 0›, MulZeroClass.zero_mul, true_or, iff_self]
  Case a ≠ 0
    We have a ⋅ b = 0 ↔ b = 0
      := mul_eq_zero_iff_left ‹a ≠ 0›
    Hence a ⋅ b = 0 ↔ a = 0 ∨ b = 0
      := by simp only [‹a ≠ 0›, false_or]; exact this

Theorem multiply_conditional
  Let p : Prop.
  Suppose Decidable p.
  Let a, b, c ∈ ℝ.
  Then a ⋅ (if p then b else c) = if p then a ⋅ b else a ⋅ c.
Proof
  We consider the cases p and ¬ p
    := Classical.em p
  Case p
    We have a ⋅ (if p then b else c)
        = a ⋅ b, since p
          := by simp only [ite_eq_left ‹p›]
        = if p then a ⋅ b else a ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
  Case ¬ p
    We have a ⋅ (if p then b else c)
        = a ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]
        = if p then a ⋅ b else a ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]

Theorem conditional_multiply
  Let p : Prop.
  Suppose Decidable p.
  Let a, b, c ∈ ℝ.
  Then (if p then a else b) ⋅ c = if p then a ⋅ c else b ⋅ c.
Proof
  We consider the cases p and ¬ p
    := Classical.em p
  Case p
    We have (if p then a else b) ⋅ c
        = a ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
        = if p then a ⋅ c else b ⋅ c, since p
          := by simp only [ite_eq_left ‹p›]
  Case ¬ p
    We have (if p then a else b) ⋅ c
        = b ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]
        = if p then a ⋅ c else b ⋅ c, since ¬ p
          := by simp only [ite_eq_right ‹¬ p›]

Theorem rational_cast_equal
  Let a, b ∈ ℚ.
  Then a = (b : ℝ) ↔ a = b.
Proof
  We have (Rat.cast : ℚ → ℝ) is injective
    := Rat.cast_injective
  Hence a = (b : ℝ) ↔ a = b
    := this.eq_iff

Theorem rational_cast_zero
  Let a ∈ ℚ.
  Then (a : ℝ) = 0 ↔ a = 0.
Proof
  We have ((0 : ℚ) : ℝ) = 0
    := Rat.cast_zero
  The desired result follows from this and rational_cast_equal
    := by rw [← this]; exact rational_cast_equal (a := a) (b := 0)

Theorem rational_zero_cast
  ((0 : ℚ) : ℝ) = 0.
Proof
  The desired result follows from the definition of Rat.cast
    := by rw [Rat.cast_def]; norm_num

Theorem rational_one_cast
  ((1 : ℚ) : ℝ) = 1.
Proof
  The desired result follows from the definition of Rat.cast
    := by rw [Rat.cast_def]; norm_num

end Arta.Almanac.Reals



namespace Arta.Almanac.Reals

open HMul renaming hMul → multiplication
open Int renaming cast → inclusion
open HDiv renaming hDiv → division

open Arta.Almanac.Functions

Theorem quotient_product
  Let a, b, c, d ∈ ℝ.
  Then, under total real division, (a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d).
Proof
  We consider the cases of c = 0
  Case c = 0
    Because c = 0, (a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d)
      := by simp only [‹c = 0›, MulZeroClass.zero_mul, div_zero]
  Case c ≠ 0
    We consider the cases of d = 0
    Case d = 0
      Because d = 0, (a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d)
        := by simp only [‹d = 0›, MulZeroClass.mul_zero, div_zero]
    Case d ≠ 0
      We have c ⋅ d ≠ 0
        := mul_ne_zero ‹c ≠ 0› ‹d ≠ 0›
      We have a ⋅ b = ((a / c) ⋅ (b / d)) ⋅ (c ⋅ d)
        := by rw [mul_mul_mul_comm, div_mul_cancel₀ _ ‹c ≠ 0›, div_mul_cancel₀ _ ‹d ≠ 0›]
      Hence (a ⋅ b) / (c ⋅ d) = (a / c) ⋅ (b / d)
        := (div_eq_iff ‹c ⋅ d ≠ 0›).mpr this

Theorem cancel_positive_multiply_le
  Let c, a, b ∈ ℝ.
  Suppose 0 < c.
  Then c ⋅ a ≤ c ⋅ b ↔ a ≤ b.
Proof
  Because 0 < c, c ⋅ a ≤ c ⋅ b ↔ a ≤ b, as desired
    := mul_le_mul_iff_of_pos_left (‹0 < c›)

Theorem reciprocal_product
  Let a, b ∈ ℝ.
  Then, under total real inversion, (a ⋅ b)⁻¹ = a⁻¹ ⋅ b⁻¹.
Proof
  We have (a ⋅ b)⁻¹ = b⁻¹ ⋅ a⁻¹
    := mul_inv_rev a b
  Hence (a ⋅ b)⁻¹ = a⁻¹ ⋅ b⁻¹
    := by rw [this, mul_comm]

Theorem rational_cast_add
  Let p, q ∈ ℚ.
  Then ((p + q : ℚ)) = (p : ℝ) + (q).
Proof
  We have (p.den : ℝ) ≠ 0 ∧ (q.den : ℝ) ≠ 0
    := ⟨Nat.cast_ne_zero.mpr p.den_pos.ne', Nat.cast_ne_zero.mpr q.den_pos.ne'⟩
  Hence ((p + q : ℚ)) = (p : ℝ) + (q)
    := Rat.cast_add_of_ne_zero this.1 this.2

Theorem rational_cast_multiply
  Let p, q ∈ ℚ.
  Then ((p ⋅ q : ℚ)) = (p : ℝ) ⋅ (q).
Proof
  We have (p.den : ℝ) ≠ 0 ∧ (q.den : ℝ) ≠ 0
    := ⟨Nat.cast_ne_zero.mpr p.den_pos.ne', Nat.cast_ne_zero.mpr q.den_pos.ne'⟩
  Hence ((p ⋅ q : ℚ)) = (p : ℝ) ⋅ (q)
    := Rat.cast_mul_of_ne_zero this.1 this.2

Theorem rational_cast_negative
  Let p ∈ ℚ.
  Then ((-p : ℚ)) = -(p : ℝ).
Proof
  By rational_cast_add, (p : ℝ) + ((-p : ℚ) : ℝ) = ((p + -p : ℚ) : ℝ)
    := (rational_cast_add (p := p) (q := -p)).symm
  By rational_zero_cast, (p : ℝ) + ((-p : ℚ) : ℝ) = 0
    := by rw [this, add_neg_cancel, rational_zero_cast]
  Hence ((-p : ℚ)) = -(p : ℝ)
    := by linarith

Theorem positive_product
  Let x, y ∈ ℝ.
  Suppose 0 < x.
  Suppose 0 < y.
  Then 0 < x ⋅ y.
Proof
  Because 0 < x, 0 < x ⋅ y, since 0 < y
    := mul_pos (‹0 < x›) (‹0 < y›)

Theorem positive_nonnegative
  Let x ∈ ℝ.
  Suppose 0 < x.
  Then 0 ≤ x.
Proof
  Because 0 < x, 0 ≤ x, as desired
    := le_of_lt (‹0 < x›)

Theorem quotient_chain
  Let a, b, c ∈ ℝ.
  Suppose b ≠ 0.
  Suppose c ≠ 0.
  Then a / b ⋅ (b / c) = a / c.
Proof
  Because b ≠ 0, a / b ⋅ (b / c) = a / c, as desired
    := div_mul_div_cancel₀ (‹b ≠ 0›)

Theorem positive_value_one_of_eq
  Let x : {r : ℝ // 0 < r}.
  Suppose x = 1.
  Then (x : ℝ) = 1.
Proof
  Because x = 1, (x : ℝ) = 1, as desired
    := congrArg Subtype.val (‹x = 1›)

Theorem positive_product_value_of_eq
  Let x, y, z : {r : ℝ // 0 < r}.
  Suppose x ⋅ y = z.
  Then x ⋅ (y : ℝ) = (z).
Proof
  Because x ⋅ y = z, x ⋅ (y : ℝ) = z, as desired
    := congrArg Subtype.val (‹x ⋅ y = z›)

Theorem reciprocal_one
  (1 : ℝ)⁻¹ = 1.
Proof
  By divide_self, (1 : ℝ) / 1 = 1
    := divide_self (a := 1) one_ne_zero
  Hence (1 : ℝ)⁻¹ = 1
    := by simp only [one_div] at this; exact this

Theorem positive_product_value
  Let x, y : {r : ℝ // 0 < r}.
  Then ((x ⋅ y : {r : ℝ // 0 < r})) = (x : ℝ) ⋅ (y).
Proof
  By the definition of multiplication, ((x ⋅ y : {r : ℝ // 0 < r})) = (x : ℝ) ⋅ (y)
    := rfl

@[junk_condition]
Theorem positive_value_positive
  Let x : {r : ℝ // 0 < r}.
  Then 0 < (x : ℝ).
Proof
  Choose a ∈ ℝ such that (x : ℝ) = a ∧ 0 < a
    := ⟨x.val, rfl, x.property⟩
  Because 0 < a, 0 < (x : ℝ), since (x : ℝ) = a
    := by rw [‹(x : ℝ) = a ∧ 0 < a›.1]; exact ‹(x : ℝ) = a ∧ 0 < a›.2

@[junk_condition]
Theorem positive_value_nonzero
  Let x : {r : ℝ // 0 < r}.
  Then (x : ℝ) ≠ 0.
Proof
  By positive_value_positive, 0 < (x : ℝ)
    := positive_value_positive x
  Hence (x : ℝ) ≠ 0
    := ne_of_gt this



Theorem multiply_assoc
  Let x, y, z ∈ ℝ.
  Then x ⋅ y ⋅ z = x ⋅ (y ⋅ z).
Proof
  Clearly x ⋅ y ⋅ z = x ⋅ (y ⋅ z)
    := mul_assoc x y z

Theorem multiply_comm
  Let x, y ∈ ℝ.
  Then x ⋅ y = y ⋅ x.
Proof
  Clearly x ⋅ y = y ⋅ x
    := mul_comm x y

Theorem add_multiply
  Let x, y, z ∈ ℝ.
  Then (x + y) ⋅ z = x ⋅ z + y ⋅ z.
Proof
  The desired result follows from Arta.Almanac.Field.scalar_add_mul
    := Arta.Almanac.Field.scalar_add_mul (F := ℝ) (a := x) (b := y) (c := z)

Theorem multiply_add
  Let x, y, z ∈ ℝ.
  Then x ⋅ (y + z) = x ⋅ y + x ⋅ z.
Proof
  We have x ⋅ (y + z) = (y + z) ⋅ x
    := mul_comm x (y + z)
  The desired result follows from this and add_multiply
    := by rw [this, add_multiply, mul_comm y x, mul_comm z x]

Theorem negate_multiply
  Let x, y ∈ ℝ.
  Then -x ⋅ y = -(x ⋅ y).
Proof
  We have (x + -x) ⋅ y = 0
    := by rw [add_neg_cancel, zero_multiply]
  By add_multiply, x ⋅ y + -x ⋅ y = 0
    := by rw [← add_multiply]; exact this
  We have x ⋅ y + -x ⋅ y = x ⋅ y + -(x ⋅ y)
    := by rw [this, add_neg_cancel]
  Hence -x ⋅ y = -(x ⋅ y)
    := add_left_cancel this

Theorem subtract_multiply
  Let x, y, z ∈ ℝ.
  Then (x - y) ⋅ z = x ⋅ z - y ⋅ z.
Proof
  The desired result follows from add_multiply and negate_multiply
    := by simp only [sub_eq_add_neg, add_multiply, negate_multiply]

Theorem rational_cast_subtract
  Let x, y ∈ ℚ.
  Then ((x - y : ℚ)) = (x : ℝ) - (y).
Proof
  The desired result follows from rational_cast_add and rational_cast_negative
    := by simp only [sub_eq_add_neg, rational_cast_add, rational_cast_negative]

Theorem rational_positive_cast
  Let q ∈ ℚ.
  Suppose 0 < q.
  Then 0 < (q : ℝ).
Proof
  Because 0 < q, 0 < (q : ℝ), as desired
    := Rat.cast_pos.mpr (‹0 < q›)

Theorem natural_cast_nonzero
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (n : ℝ) ≠ 0.
Proof
  Because 0 < n, (n : ℝ) ≠ 0, as desired
    := Nat.cast_ne_zero.mpr (‹0 < n›).ne'

Theorem rational_denominator_cancel
  Let q ∈ ℚ.
  Then q.den ⋅ (q : ℝ) = (q.num).
Proof
  The desired result follows from the definition of Rat.cast
    := by rw [Rat.cast_def]; exact mul_div_cancel₀ _ (by simp)

Theorem rational_cast_power
  Let q ∈ ℚ and n ∈ ℕ.
  Then ((q ^ n : ℚ)) = (q : ℝ) ^ n.
Proof
  We use induction on n
  Case 0
    By rational_one_cast, ((q ^ 0 : ℚ)) = (q : ℝ) ^ 0
      := by simp only [pow_zero, rational_one_cast]
  Case n + 1
    By rational_cast_multiply, ((q ^ (n + 1) : ℚ)) = ((q ^ n : ℚ) : ℝ) ⋅ (q : ℝ)
      := by rw [pow_succ, rational_cast_multiply]
    The desired result follows from this and the induction hypothesis
      := by rw [this, ‹((q ^ n : ℚ) : ℝ) = (q : ℝ) ^ n›, pow_succ]

Theorem rational_cast_integer_power
  Let q ∈ ℚ and n ∈ ℤ.
  Suppose q ≠ 0.
  Then ((q ^ n : ℚ)) = (q : ℝ) ^ n.
Proof
  We consider the cases of 0 ≤ n
  Case 0 ≤ n
    Choose k ∈ ℕ such that n = (k : ℤ)
      := Int.eq_ofNat_of_zero_le ‹0 ≤ n›
    Substituting (k : ℤ) for n
    The desired result follows from rational_cast_power
      := rational_cast_power (q := q) (n := k)
  Case ¬ 0 ≤ n
    We have n < 0
      := lt_of_not_ge ‹¬ 0 ≤ n›
    Choose k ∈ ℕ such that n = -((k + 1 : ℕ) : ℤ)
      := Int.eq_negSucc_of_lt_zero this
    We have (q : ℝ) ≠ 0
      := Rat.cast_ne_zero.mpr ‹q ≠ 0›
    We have (q : ℝ) ^ (k + 1) ≠ 0
      := pow_ne_zero _ this
    We have q ^ (k + 1) ≠ 0
      := pow_ne_zero _ ‹q ≠ 0›
    We have q ^ n ⋅ q ^ (k + 1) = 1
      := by rw [‹n = -((k + 1 : ℕ) : ℤ)›, zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ this
    By rational_cast_multiply, rational_cast_power, and rational_one_cast,
        ((q ^ n : ℚ) : ℝ) ⋅ (q : ℝ) ^ (k + 1) = 1
      := by rw [← rational_cast_power, ← rational_cast_multiply, this, rational_one_cast]
    We have (q : ℝ) ^ n ⋅ (q : ℝ) ^ (k + 1) = 1
      := by rw [‹n = -((k + 1 : ℕ) : ℤ)›, zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ ‹(q : ℝ) ^ (k + 1) ≠ 0›
    We have ((q ^ n : ℚ) : ℝ) ⋅ (q : ℝ) ^ (k + 1) =
        (q : ℝ) ^ n ⋅ (q : ℝ) ^ (k + 1)
      := by rw [‹((q ^ n : ℚ) : ℝ) ⋅ (q : ℝ) ^ (k + 1) = 1›, this]
    Hence ((q ^ n : ℚ) : ℝ) = (q : ℝ) ^ n
      := mul_right_cancel₀ ‹(q : ℝ) ^ (k + 1) ≠ 0› this

Theorem integer_cast_product
  Let n, m ∈ ℤ.
  Then ((n ⋅ m : ℤ)) = (n : ℝ) ⋅ (m).
Proof
  We have ((n ⋅ m : ℤ) : ℚ) = (n : ℚ) ⋅ (m)
    := Int.cast_mul n m
  This implies that (((n ⋅ m : ℤ) : ℚ) : ℝ) = (((n : ℚ) ⋅ (m) : ℚ) : ℝ)
    := congrArg (fun q : ℚ ↦ (q : ℝ)) this
  The desired result follows from this and rational_cast_multiply
    := by rw [rational_cast_multiply] at this; simp only [Rat.cast_intCast] at this; exact this

Theorem natural_integer_cast
  Let n ∈ ℕ.
  Then ((n : ℤ)) = (n : ℝ).
Proof
  By the definition of inclusion, ((n : ℤ)) = (n : ℝ)
    := rfl

Theorem negative_product
  Let x, y ∈ ℝ.
  Suppose 0 < x.
  Suppose y < 0.
  Then x ⋅ y < 0.
Proof
  Because 0 < x, x ⋅ y < 0, since y < 0
    := mul_neg_of_pos_of_neg (‹0 < x›) (‹y < 0›)

Theorem negative_nonzero
  Let x ∈ ℝ.
  Suppose x < 0.
  Then x ≠ 0.
Proof
  Because x < 0, x ≠ 0, as desired
    := ne_of_lt (‹x < 0›)

Theorem real_trichotomy
  Let x, y ∈ ℝ.
  Then x < y ∨ x = y ∨ y < x.
Proof
  We consider the cases of x < y
  Case x < y
    Then x < y ∨ x = y ∨ y < x
      := Or.inl this
  Case ¬ x < y
    We consider the cases of x = y
    Case x = y
      Then x < y ∨ x = y ∨ y < x
        := Or.inr (Or.inl this)
    Case x ≠ y
      We have y ≤ x
        := le_of_not_gt ‹¬ x < y›
      We have y ≠ x
        := Ne.symm ‹x ≠ y›
      We have y < x
        := lt_of_le_of_ne ‹y ≤ x› this
      Hence x < y ∨ x = y ∨ y < x
        := Or.inr (Or.inr this)

Theorem positive_power
  Let x ∈ ℝ and n ∈ ℕ.
  Suppose 0 < x.
  Then 0 < x ^ n.
Proof
  Because 0 < x, 0 < x ^ n, as desired
    := pow_pos (‹0 < x›) n

Theorem positive_integer_power
  Let x ∈ ℝ and n ∈ ℤ.
  Suppose 0 < x.
  Then 0 < x ^ n.
Proof
  Because 0 < x, 0 < x ^ n, as desired
    := zpow_pos (‹0 < x›) n

Theorem rational_natural_smul
  Let n ∈ ℕ and x ∈ ℝ.
  Then (n : ℚ) • x = n • x.
Proof
  We have (n : ℚ) • x = ((n : ℚ) : ℝ) ⋅ x
    := Algebra.smul_def _ _
  Hence (n : ℚ) • x = n • x
    := by rw [this, Rat.cast_natCast, nsmul_eq_mul]

Theorem rational_integer_smul
  Let n ∈ ℤ and x ∈ ℝ.
  Then (n : ℚ) • x = n • x.
Proof
  We have (n : ℚ) • x = ((n : ℚ) : ℝ) ⋅ x
    := Algebra.smul_def _ _
  Hence (n : ℚ) • x = n • x
    := by rw [this, Rat.cast_intCast, zsmul_eq_mul]

Theorem rational_negative_one_smul
  Let x ∈ ℝ.
  Then (-1 : ℚ) • x = -x.
Proof
  By rational_integer_smul, ((-1 : ℤ) : ℚ) • x = (-1 : ℤ) • x
    := rational_integer_smul (n := -1) (x := x)
  Hence (-1 : ℚ) • x = -x
    := by simp only [Int.cast_neg, Int.cast_one, neg_one_zsmul] at this; exact this

Theorem divide_as_inverse
  Let x, y ∈ ℝ.
  Suppose y ≠ 0.
  Then x / y = x ⋅ y⁻¹.
Proof
  By the definition of division, x / y = x ⋅ y⁻¹
    := rfl

Theorem add_associative
  Let x, y, z ∈ ℝ.
  Then (x + y) + z = x + (y + z).
Proof
  Clearly (x + y) + z = x + (y + z)
    := add_assoc x y z

Theorem real_two_positive
  (0 : ℝ) < 2.
Proof
  The desired result follows from natural_positive
    := natural_positive (n := 2) (by decide)

@[junk_condition]
Theorem positive_rational_value_positive
  Let q : {r : ℚ // 0 < r}.
  Then 0 < (q : ℝ).
Proof
  The desired result follows from rational_positive_cast
    := rational_positive_cast (q := (q : ℚ)) q.property

-- The native real scalar action uses characteristic zero.

Theorem real_characteristic_zero
  CharZero ℝ.
Proof
  We have (Nat.cast : ℕ → ℝ) is injective
    := Nat.cast_injective
  Hence CharZero ℝ
    := ⟨this⟩

Theorem positive_right_factor
  Let x, y ∈ ℝ.
  Suppose 0 < x.
  Suppose 0 < x ⋅ y.
  Then 0 < y.
Proof
  Because 0 < x ⋅ y, 0 < y, since 0 < x
    := pos_of_mul_pos_right (‹0 < x ⋅ y›) (‹0 < x›).le

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Algebra.Algebra.Defs"
  classes in Mathlib.Algebra.Algebra.Defs
arta_plumbing "the classes of Mathlib.Algebra.Module.Defs"
  classes in Mathlib.Algebra.Module.Defs
arta_plumbing "the classes of Mathlib.Algebra.Order.Floor.Defs"
  classes in Mathlib.Algebra.Order.Floor.Defs
arta_plumbing "the classes of Mathlib.Algebra.Order.Kleene"
  classes in Mathlib.Algebra.Order.Kleene
arta_plumbing "the classes of Mathlib.Algebra.Star.Basic"
  classes in Mathlib.Algebra.Star.Basic
arta_plumbing "the classes of Mathlib.Analysis.Normed.Field.Basic"
  classes in Mathlib.Analysis.Normed.Field.Basic
arta_plumbing "the classes of Mathlib.Analysis.Normed.Group.Defs"
  classes in Mathlib.Analysis.Normed.Group.Defs
arta_plumbing "the classes of Mathlib.Analysis.Normed.Module.Basic"
  classes in Mathlib.Analysis.Normed.Module.Basic
arta_plumbing "the classes of Mathlib.Analysis.Normed.Ring.Basic"
  classes in Mathlib.Analysis.Normed.Ring.Basic
arta_plumbing "the classes of Mathlib.Analysis.RCLike.Basic"
  classes in Mathlib.Analysis.RCLike.Basic
arta_plumbing "the classes of Mathlib.Topology.MetricSpace.Pseudo.Defs"
  classes in Mathlib.Topology.MetricSpace.Pseudo.Defs
arta_plumbing "Prop-valued instances"
  DistribMulActionSemiHomClass.toAddMonoidHomClass, FloorSemiring.instCharZero, IsScalarTower.rat,
  IsScalarTower.right, SemilinearMapClass.toAddHomClass
arta_plumbing "data that holds proofs"
  ENNReal.instAdd, ENNReal.instTopologicalSpace, ENNReal.instZero, ENNReal.ofReal, Filter.atTop,
  Finsupp.instAdd, Finsupp.instFunLike, Finsupp.instZero, Finsupp.single, Fintype.linearCombination,
  LinearMap.instFunLike, LinearMap.quotKerEquivRange, Matrix.mulVecLin, Matrix.of,
  Module.Basis.instFunLike, Positive.Subtype.inv, Real.expOrderIso, SummationFilter.unconditional,
  UniformSpace.toTopologicalSpace, finSumFinEquiv, nhds
-- END scope plumbing

end Arta.Almanac.Reals
