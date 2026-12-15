import Corpus.Axler.Ch2C
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.List
import ArtaReader.Almanac.PolynomialFunctions.Factors
import ArtaReader.Almanac.PolynomialFunctions.RealOrComplex
import ArtaReader.Almanac.FiniteFamilies

open Arta.Almanac.RealOrComplex hiding RCLike real_part_add real_cast_zero real_cast_one real_cast_power
  real_cast_injective
open Arta.Almanac.Field
open Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open Arta.Almanac.FiniteFamilies (exists_append sum_append_pairs_apply)
open Arta.Almanac.Complex
open Arta.Almanac.Reals hiding product_zero
open scoped BigOperators Classical Arta.Almanac.PolynomialFunctions

open scoped Arta.Almanac.Degrees

open Arta.Almanac.Identifications
open Arta.Almanac.PolynomialFunctions (complex_polynomials_equal_on_reals conjugate_quadratic factor_list_coefficients
  factorization_scalar_nonzero finite_polynomial_degree finite_polynomial_sum
  linear_factors_polynomial monomial_hasDegree monomial_mul_hasDegree
  nonconstant_polynomial_degree nonreal_pair_irreducible nonreal_pair_quotient_real
  polyLE_coefficients polynomial_add polynomial_at_zero polynomial_compose polynomial_constant
  polynomial_continuous polynomial_degree_exists polynomial_degree_lt_coefficients
  polynomial_equal_away polynomial_identity polynomial_root_positive_degree
  polynomial_scalar_mul polynomial_zero positive_degree_nonconstant real_linear_product
  real_polynomial_extension real_polynomial_restriction represented_polynomial_mem_polyLE)
open Arta.Almanac.PolynomialFunctions renaming polynomial_coefficients_unique → polynomial_coefficients_determined

namespace Corpus.Axler

arta_book source Axler2024

-- LADR 1.1, lines 626–627: "we think of 𝐑 as a subset of 𝐂".
Throughout, we think of ℝ as a subfield of ℂ.

Throughout, let F be ℝ or ℂ.

-- LADR 2.11, lines 1952 and 1955: "degree −∞" and "−∞ < 𝑚".
Throughout, we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}.

Definition 4.1 complex_parts (real part and imaginary part)
  Let z ∈ ℂ.
  Define Re and Im by
    Re z = z.re and Im z = z.im.

open Complex renaming I → i in
Definition 4.2 complex_conjugate_and_absolute_value (complex conjugate and absolute value)
  Let z ∈ ℂ.
  Define conjugate and complexAbsolute by
    conjugate z = Re z - Im z ⋅ i and
    complexAbsolute z = √(Re z ^ 2 + Im z ^ 2).

open Complex renaming I → i in
Example 4.3 complex_example (real and imaginary part, complex conjugate, absolute value)
  Let z ∈ ℂ.
  Suppose z = 3 + 2 ⋅ i.
  Then Re z = 3 ∧ Im z = 2 ∧
    conjugate z = 3 - 2 ⋅ i ∧ complexAbsolute z = √13.
Proof
  We have Re z = 3 ∧ Im z = 2 using cartesian_parts
    := by rw [Re, Im, ‹z = 3 + 2 ⋅ Complex.I›]; exact cartesian_parts 3 2
  Then conjugate z = 3 - 2 ⋅ i
    := by rw [conjugate, this.1, this.2]; exact rfl
  We have complexAbsolute z = √(3 ^ 2 + 2 ^ 2)
                              := by rw [complexAbsolute, ‹Re z = 3 ∧ Im z = 2›.1,
                                ‹Re z = 3 ∧ Im z = 2›.2]
                            = √13
                              := by norm_num
  Then Re z = 3 ∧ Im z = 2 ∧
      conjugate z = 3 - 2 ⋅ i ∧ complexAbsolute z = √13, as desired
    := ⟨‹Re z = 3 ∧ Im z = 2›.1, ‹Re z = 3 ∧ Im z = 2›.2,
      ‹conjugate z = 3 - 2 ⋅ Complex.I›, this⟩

open Complex renaming I → i in
Theorem 4.4 complex_properties (properties of complex numbers)
  Let w, z ∈ ℂ.
  Then the following hold:
    (sum) z + conjugate z = 2 ⋅ Re z;
    (difference) z - conjugate z = 2 ⋅ Im z ⋅ i;
    (product) z ⋅ conjugate z = (complexAbsolute z) ^ 2;
    (additivity and multiplicativity) conjugate (w + z) = conjugate w + conjugate z ∧
      conjugate (w ⋅ z) = conjugate w ⋅ conjugate z;
    (double conjugate) conjugate (conjugate z) = z;
    (bounds on real and imaginary parts) |Re z| ≤ complexAbsolute z ∧
      |Im z| ≤ complexAbsolute z;
    (absolute value of the conjugate) complexAbsolute (conjugate z) = complexAbsolute z;
    (multiplicativity of absolute value) complexAbsolute (w ⋅ z) = complexAbsolute w ⋅ complexAbsolute z;
    (triangle inequality) complexAbsolute (w + z) ≤ complexAbsolute w + complexAbsolute z.
Proof
  We claim that for all u ∈ ℂ, Re (conjugate u) = Re u ∧ Im (conjugate u) = -Im u,
      and call this parts
    Let u ∈ ℂ
    We have Re (conjugate u) = Re u using real_part_subtract,
        real_part_multiply, real_part_real, imaginary_part_real, real_part_i and imaginary_part_i
      := by simp only [conjugate, Re, Im, real_part_subtract,
        real_part_multiply, real_part_real, imaginary_part_real, real_part_i, imaginary_part_i]; ring
    We have Im (conjugate u) = -Im u using imaginary_part_subtract,
        imaginary_part_multiply, real_part_real, imaginary_part_real, real_part_i and imaginary_part_i
      := by simp only [conjugate, Re, Im, imaginary_part_subtract,
        imaginary_part_multiply, real_part_real, imaginary_part_real, real_part_i, imaginary_part_i]; ring
    Then Re (conjugate u) = Re u ∧ Im (conjugate u) = -Im u
      := ⟨‹Re (conjugate u) = Re u›, this⟩
  We claim that for all u ∈ ℂ, 0 ≤ (Re u) ^ 2 + (Im u) ^ 2, and call this radicand
    Let u ∈ ℂ
    By real_square_nonnegative, 0 ≤ (Re u) ^ 2 + (Im u) ^ 2
      := by linarith [real_square_nonnegative (Re u), real_square_nonnegative (Im u)]
  We claim that for all u ∈ ℂ, 0 ≤ complexAbsolute u, and call this nonnegative
    Let u ∈ ℂ
    By radicand, 0 ≤ (Re u) ^ 2 + (Im u) ^ 2
      := radicand u
    By this and square_root_nonnegative, 0 ≤ complexAbsolute u
      := square_root_nonnegative this
  We claim that for all u ∈ ℂ, complexAbsolute u ^ 2 = (Re u) ^ 2 + (Im u) ^ 2,
      and call this square
    Let u ∈ ℂ
    By radicand, 0 ≤ (Re u) ^ 2 + (Im u) ^ 2
      := radicand u
    By this and square_root_squared, complexAbsolute u ^ 2 = (Re u) ^ 2 + (Im u) ^ 2
      := square_root_squared this
  We claim that for all u ∈ ℂ, u + conjugate u = 2 ⋅ Re u, and call this sum_conjugate
    Let u ∈ ℂ
    Then u + conjugate u = (Re u + Im u ⋅ i) + (Re u - Im u ⋅ i) using recompose
                           := by simp only [conjugate, Re, Im, recompose]
                         = 2 ⋅ Re u
                           := by ring
  We have z - conjugate z = (Re z + Im z ⋅ i) - (Re z - Im z ⋅ i) using recompose
                            := by simp only [conjugate, Re, Im, recompose]
                          = 2 ⋅ Im z ⋅ i
                            := by ring
  We claim that for all u ∈ ℂ, u ⋅ conjugate u = (complexAbsolute u) ^ 2,
      and call this conjugate_product
    Let u ∈ ℂ
    We have Re (u ⋅ conjugate u) = (Re u) ^ 2 + (Im u) ^ 2
        using parts and real_part_multiply
      := by
        simp only [Re, Im] at parts ⊢
        rw [real_part_multiply, (parts u).1, (parts u).2]
        ring
    We have Im (u ⋅ conjugate u) = 0 using parts and imaginary_part_multiply
      := by
        simp only [Re, Im] at parts ⊢
        rw [imaginary_part_multiply, (parts u).1, (parts u).2]
        ring
    We have (u ⋅ conjugate u).re = ((((Re u) ^ 2 + (Im u) ^ 2 : ℝ) : ℂ)).re
        using real_part_real
      := by rw [real_part_real]; exact ‹Re (u ⋅ conjugate u) = (Re u) ^ 2 + (Im u) ^ 2›
    We have (u ⋅ conjugate u).im = ((((Re u) ^ 2 + (Im u) ^ 2 : ℝ) : ℂ)).im
        using imaginary_part_real
      := by rw [imaginary_part_real]; exact ‹Im (u ⋅ conjugate u) = 0›
    By equal_of_parts, u ⋅ conjugate u = ((Re u) ^ 2 + (Im u) ^ 2 : ℝ)
      := equal_of_parts ‹(u ⋅ conjugate u).re = ((((Re u) ^ 2 + (Im u) ^ 2 : ℝ) : ℂ)).re› this
    By square and real_cast_power, u ⋅ conjugate u = (complexAbsolute u) ^ 2
      := by rw [this, ← square u, real_cast_power]
  We claim that for all u, v ∈ ℂ, conjugate (u + v) = conjugate u + conjugate v,
      and call this additive
    Let u, v ∈ ℂ
    We have (conjugate (u + v)).re = (conjugate u + conjugate v).re
        using parts and real_part_add
      := by
        simp only [Re, Im] at parts
        rw [(parts (u + v)).1, real_part_add, real_part_add, (parts u).1, (parts v).1]
    We have (conjugate (u + v)).im = (conjugate u + conjugate v).im
        using parts and imaginary_part_add
      := by
        simp only [Re, Im] at parts
        rw [(parts (u + v)).2, imaginary_part_add, imaginary_part_add, (parts u).2, (parts v).2]
        ring
    By equal_of_parts, conjugate (u + v) = conjugate u + conjugate v
      := equal_of_parts ‹(conjugate (u + v)).re = (conjugate u + conjugate v).re› this
  We claim that for all u, v ∈ ℂ, conjugate (u ⋅ v) = conjugate u ⋅ conjugate v,
      and call this multiplicative
    Let u, v ∈ ℂ
    We have (conjugate (u ⋅ v)).re = (conjugate u ⋅ conjugate v).re
        using parts and real_part_multiply
      := by
        simp only [Re, Im] at parts
        rw [(parts (u ⋅ v)).1, real_part_multiply, real_part_multiply,
          (parts u).1, (parts v).1, (parts u).2, (parts v).2]
        ring
    We have (conjugate (u ⋅ v)).im = (conjugate u ⋅ conjugate v).im
        using parts and imaginary_part_multiply
      := by
        simp only [Re, Im] at parts
        rw [(parts (u ⋅ v)).2, imaginary_part_multiply, imaginary_part_multiply,
          (parts u).1, (parts v).1, (parts u).2, (parts v).2]
        ring
    By equal_of_parts, conjugate (u ⋅ v) = conjugate u ⋅ conjugate v
      := equal_of_parts ‹(conjugate (u ⋅ v)).re = (conjugate u ⋅ conjugate v).re› this
  We claim that for all u ∈ ℂ, conjugate (conjugate u) = u, and call this double
    Let u ∈ ℂ
    We have Re (conjugate (conjugate u)) = Re u using parts
      := by rw [(parts (conjugate u)).1, (parts u).1]
    We have Im (conjugate (conjugate u)) = Im u using parts
      := by rw [(parts (conjugate u)).2, (parts u).2]; ring
    By equal_of_parts, conjugate (conjugate u) = u
      := equal_of_parts ‹Re (conjugate (conjugate u)) = Re u› this
  We claim that for all u ∈ ℂ, |Re u| ≤ complexAbsolute u ∧ |Im u| ≤ complexAbsolute u,
      and call this bounds
    Let u ∈ ℂ
    By radicand, 0 ≤ (Re u) ^ 2 + (Im u) ^ 2
      := radicand u
    We have (Re u) ^ 2 ≤ (Re u) ^ 2 + (Im u) ^ 2 using real_square_nonnegative
      := by linarith [real_square_nonnegative (Im u)]
    We have |Re u| ≤ complexAbsolute u using absolute_le_square_root
      := absolute_le_square_root ‹0 ≤ (Re u) ^ 2 + (Im u) ^ 2› this
    We have (Im u) ^ 2 ≤ (Re u) ^ 2 + (Im u) ^ 2 using real_square_nonnegative
      := by linarith [real_square_nonnegative (Re u)]
    We have |Im u| ≤ complexAbsolute u using absolute_le_square_root
      := absolute_le_square_root ‹0 ≤ (Re u) ^ 2 + (Im u) ^ 2› this
    Then |Re u| ≤ complexAbsolute u ∧ |Im u| ≤ complexAbsolute u
      := ⟨‹|Re u| ≤ complexAbsolute u›, this⟩
  We claim that for all u ∈ ℂ, complexAbsolute (conjugate u) = complexAbsolute u,
      and call this conjugate_absolute
    Let u ∈ ℂ
    By parts, (Re (conjugate u)) ^ 2 + (Im (conjugate u)) ^ 2 = (Re u) ^ 2 + (Im u) ^ 2
      := by rw [(parts u).1, (parts u).2]; ring
    Hence complexAbsolute (conjugate u) = complexAbsolute u
      := by simp only [complexAbsolute, this]
  We claim that for all u, v ∈ ℂ, complexAbsolute (u ⋅ v) = complexAbsolute u ⋅ complexAbsolute v,
      and call this absolute_multiplicative
    Let u, v ∈ ℂ
    We have complexAbsolute (u ⋅ v) ^ 2 = (Re u ⋅ Re v - Im u ⋅ Im v) ^ 2 + (Re u ⋅ Im v + Im u ⋅ Re v) ^ 2 using square
                                          := by rw [square (u ⋅ v)]; exact rfl
                                        = ((Re u) ^ 2 + (Im u) ^ 2) ⋅ ((Re v) ^ 2 + (Im v) ^ 2)
                                          := by ring
                                        = complexAbsolute u ^ 2 ⋅ complexAbsolute v ^ 2 using square
                                          := by rw [← square u, ← square v]
                                        = (complexAbsolute u ⋅ complexAbsolute v) ^ 2
                                          := by ring
    By nonnegative, 0 ≤ complexAbsolute (u ⋅ v)
      := nonnegative (u ⋅ v)
    By nonnegative, 0 ≤ complexAbsolute u
      := nonnegative u
    By nonnegative, 0 ≤ complexAbsolute v
      := nonnegative v
    By multiply_nonnegative, 0 ≤ complexAbsolute u ⋅ complexAbsolute v
      := multiply_nonnegative ‹0 ≤ complexAbsolute u› this
    By equal_of_nonnegative_squares,
      complexAbsolute (u ⋅ v) = complexAbsolute u ⋅ complexAbsolute v
      := equal_of_nonnegative_squares ‹0 ≤ complexAbsolute (u ⋅ v)› this
        ‹complexAbsolute (u ⋅ v) ^ 2 = (complexAbsolute u ⋅ complexAbsolute v) ^ 2›
  Define a = complexAbsolute (w + z)
  Define b = complexAbsolute w
  Define c = complexAbsolute z
  Define d = w ⋅ conjugate z
  We have a ^ 2 = (w + z) ⋅ (conjugate w + conjugate z) using conjugate_product and additive
                  := by unfold a; rw [← conjugate_product (w + z), additive w z]
                = w ⋅ conjugate w + z ⋅ conjugate z + d + z ⋅ conjugate w
                  := by unfold d; ring
                = b ^ 2 + c ^ 2 + d + conjugate d
                   using conjugate_product, multiplicative and double
                  := by unfold b c d; rw [conjugate_product w, conjugate_product z,
                     multiplicative w (conjugate z), double z]; ring
                = b ^ 2 + c ^ 2 + 2 ⋅ Re d using sum_conjugate
                  := by rw [← sum_conjugate d]; ring
  We have ((a ^ 2 : ℝ) : ℂ) = ((b ^ 2 + c ^ 2 + 2 ⋅ Re d : ℝ) : ℂ)
      using real_cast_add, real_cast_multiply, real_cast_power and real_cast_numeral
    := by
      simp only [real_cast_add, real_cast_multiply, real_cast_power, real_cast_numeral (n := 2)]
      exact this
  By real_cast_injective, a ^ 2 = b ^ 2 + c ^ 2 + 2 ⋅ Re d
    := real_cast_injective this
  We have Re d ≤ complexAbsolute d using le_absolute and bounds
    := by linarith [le_absolute (Re d), (bounds d).1]
  We have a ^ 2 ≤ b ^ 2 + c ^ 2 + 2 ⋅ complexAbsolute d
                  := by linarith [‹a ^ 2 = b ^ 2 + c ^ 2 + 2 ⋅ Re d›]
                = b ^ 2 + c ^ 2 + 2 ⋅ (b ⋅ c) using absolute_multiplicative and conjugate_absolute
                  := by unfold b c d; rw [absolute_multiplicative w (conjugate z), conjugate_absolute z]
                = (b + c) ^ 2
                  := by ring
  By nonnegative, 0 ≤ a
    := nonnegative (w + z)
  By nonnegative, 0 ≤ b + c
    := by linarith [nonnegative w, nonnegative z]
  We have √(a ^ 2) ≤ √((b + c) ^ 2) using square_root_monotone
    := square_root_monotone ‹a ^ 2 ≤ (b + c) ^ 2›
  Then complexAbsolute (w + z) ≤ complexAbsolute w + complexAbsolute z
      using nonnegative_square_root
    := by
      rw [nonnegative_square_root ‹0 ≤ a›, nonnegative_square_root ‹0 ≤ b + c›] at this
      unfold a b c at this
      exact this
  Then z + conjugate z = 2 ⋅ Re z ∧
    z - conjugate z = 2 ⋅ Im z ⋅ i ∧
    z ⋅ conjugate z = (complexAbsolute z) ^ 2 ∧
    (conjugate (w + z) = conjugate w + conjugate z ∧
      conjugate (w ⋅ z) = conjugate w ⋅ conjugate z) ∧
    conjugate (conjugate z) = z ∧
    (|Re z| ≤ complexAbsolute z ∧ |Im z| ≤ complexAbsolute z) ∧
    complexAbsolute (conjugate z) = complexAbsolute z ∧
    complexAbsolute (w ⋅ z) = complexAbsolute w ⋅ complexAbsolute z ∧
    complexAbsolute (w + z) ≤ complexAbsolute w + complexAbsolute z, as desired
      using sum_conjugate, conjugate_product, additive, multiplicative, double, bounds, conjugate_absolute and absolute_multiplicative
    := ⟨sum_conjugate z,
      ‹z - conjugate z = 2 ⋅ Im z ⋅ Complex.I›,
      conjugate_product z, ⟨additive w z, multiplicative w z⟩, double z, bounds z,
      conjugate_absolute z, absolute_multiplicative w z, this⟩

Definition 4.5 zeros (zero of a polynomial)
  Let p : F → F.
  Define zeros p = {a | p a = 0}.

Theorem 4.6 zero_iff_factor (each zero of a polynomial corresponds to a degree-one factor)
  Let m ∈ ℕ.
  Suppose 0 < m.
  Let p ∈ polynomials and a ∈ F.
  Suppose p has degree m.
  Then p a = 0 ↔ ∃ q ∈ polynomials,
    q has degree (m - 1) ∧ ∀ z : F, p z = (z - a) ⋅ q z.
Proof
  First suppose p a = 0
    Choose c ∈ Fin (m + 1) → F such that
        c (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, c k ⋅ z ^ k.val
      := ‹HasDegree p m›
    We have c (Fin.last m) ≠ 0
      := ‹c (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, c k ⋅ z ^ k.val›.1
    We have ∀ z : F, p z = ∑ k, c k ⋅ z ^ k.val, and call this hp
      := ‹c (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, c k ⋅ z ^ k.val›.2
    Define factors = fun k : Fin (m + 1) ↦ fun j : Fin (m - 1 + 1) ↦
      if j.val < k.val then a ^ (k.val - 1 - j.val) else 0
    Define b = fun j : Fin (m - 1 + 1) ↦ ∑ k : Fin (m + 1), c k ⋅ factors k j
    Define q = fun z : F ↦ ∑ j, b j ⋅ z ^ j.val
    We claim that ∀ k : Fin (m + 1), k ≠ Fin.last m →
        c k ⋅ (if m - 1 < k.val then a ^ (k.val - 1 - (m - 1)) else 0) = 0, and call this htail
      Let k ∈ Fin (m + 1)
      Suppose k ≠ Fin.last m
      We claim that k.val ≠ m
        Suppose k.val = m
        We have k = Fin.last m
          := Fin.ext this
        This is a contradiction
      We have ¬ m - 1 < k.val
        := by omega
      Then c k ⋅ (if m - 1 < k.val then a ^ (k.val - 1 - (m - 1)) else 0) = 0
        := by rw [ite_eq_right this]; ring
    We have m - 1 < m, and call this hpositive
      := by omega
    We have b (Fin.last (m - 1)) =
        c (Fin.last m) ⋅ factors (Fin.last m) (Fin.last (m - 1))
        using htail and Arta.Almanac.FiniteSums.sum_at_single
      := Arta.Almanac.FiniteSums.sum_at_single
        (f := fun k ↦ c k ⋅ factors k (Fin.last (m - 1)))
        (k := Fin.last m) htail
    We have b (Fin.last (m - 1)) = c (Fin.last m) using hpositive
      := by
        rw [this]
        unfold factors
        simp only [Fin.val_last, ite_eq_left hpositive, Nat.sub_self]
        ring
    We claim that b (Fin.last (m - 1)) ≠ 0
      Suppose b (Fin.last (m - 1)) = 0
      Then c (Fin.last m) = 0, a contradiction
        := ‹b (Fin.last (m - 1)) = c (Fin.last m)›.symm.trans this
    We have q has degree (m - 1), and call this hq
      := ⟨b, this, fun _ ↦ rfl⟩
    We have q ∈ polynomials, and call this hpoly
      := ⟨m - 1, b, fun _ ↦ rfl⟩
    We claim that ∀ z : F, p z = (z - a) ⋅ q z
      Let z ∈ F
      We claim that ∀ k : Fin (m + 1), c k ⋅ (z ^ k.val - a ^ k.val) =
          c k ⋅ z ^ k.val - c k ⋅ a ^ k.val
        Let k ∈ Fin (m + 1)
        Then c k ⋅ (z ^ k.val - a ^ k.val) = c k ⋅ z ^ k.val - c k ⋅ a ^ k.val
          := by ring
      We have (∑ k, c k ⋅ (z ^ k.val - a ^ k.val)) =
          ∑ k, (c k ⋅ z ^ k.val - c k ⋅ a ^ k.val), and call this hdistribute
          using Arta.Almanac.FiniteSums.sum_equal
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
      We have (∑ k, (c k ⋅ z ^ k.val - c k ⋅ a ^ k.val)) =
          (∑ k, c k ⋅ z ^ k.val) - ∑ k, c k ⋅ a ^ k.val, and call this hsubtract
          using Arta.Almanac.FiniteSums.sum_subtract
        := Arta.Almanac.FiniteSums.sum_subtract Finset.univ (fun k ↦ c k ⋅ z ^ k.val) (fun k ↦ c k ⋅ a ^ k.val)
      We have p z = ∑ k, c k ⋅ (z ^ k.val - a ^ k.val), and call this hdifference
          using hp, hdistribute and hsubtract
        := by rw [hdistribute, hsubtract, ← hp z, ← hp a, ‹p a = 0›]; ring
      We claim that ∀ k : Fin (m + 1), z ^ k.val - a ^ k.val = (z - a) ⋅
          ∑ j : Fin (m - 1 + 1),
            (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val,
          and call this hpowers
        Let k ∈ Fin (m + 1)
        By Arta.Almanac.FiniteSums.power_difference_sum,
            z ^ k.val - a ^ k.val = (z - a) ⋅
              ∑ j : Fin (m - 1 + 1),
                (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val
          := Arta.Almanac.FiniteSums.power_difference_sum (n := k.val) (N := m - 1 + 1) (z := z) (a := a) (by omega)
      We claim that ∀ k : Fin (m + 1), c k ⋅ (z ^ k.val - a ^ k.val) =
          (z - a) ⋅ (c k ⋅ ∑ j : Fin (m - 1 + 1),
            (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val)
        Let k ∈ Fin (m + 1)
        By hpowers, c k ⋅ (z ^ k.val - a ^ k.val) =
            (z - a) ⋅ (c k ⋅ ∑ j : Fin (m - 1 + 1),
              (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val)
          := by rw [hpowers k]; ring
      We have (∑ k, c k ⋅ (z ^ k.val - a ^ k.val)) =
          ∑ k : Fin (m + 1), (z - a) ⋅ (c k ⋅
            ∑ j : Fin (m - 1 + 1),
              (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val),
          and call this hfactor using Arta.Almanac.FiniteSums.sum_equal
        := Arta.Almanac.FiniteSums.sum_equal (S := Finset.univ) (fun k _ ↦ this k)
      Define weighted = fun k : Fin (m + 1) ↦
        c k ⋅ ∑ j : Fin (m - 1 + 1), factors k j ⋅ z ^ j.val
      We have (∑ k : Fin (m + 1), (z - a) ⋅ (c k ⋅
          ∑ j : Fin (m - 1 + 1),
            (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val)) =
          (z - a) ⋅ ∑ k : Fin (m + 1), c k ⋅
            ∑ j : Fin (m - 1 + 1),
              (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val,
          and call this hcollect using Arta.Almanac.FiniteSums.mul_sum
        := (Arta.Almanac.FiniteSums.mul_sum Finset.univ
          weighted (z - a)).symm
      We have (∑ k : Fin (m + 1), c k ⋅
          ∑ j : Fin (m - 1 + 1),
            (if j.val < k.val then a ^ (k.val - 1 - j.val) else 0) ⋅ z ^ j.val) = q z
          using Arta.Almanac.FiniteSums.weighted_sum_interchange
        := Arta.Almanac.FiniteSums.weighted_sum_interchange (X := Fin (m + 1)) (Y := Fin (m - 1 + 1))
          (c := c) (h := factors)
          (v := fun j ↦ z ^ j.val)
      Hence p z = (z - a) ⋅ q z using hdifference, hfactor and hcollect
        := by rw [hdifference, hfactor, hcollect, this]
    Then ∃ q ∈ polynomials,
        q has degree (m - 1) ∧ ∀ z : F, p z = (z - a) ⋅ q z, as desired using hpoly and hq
      := ⟨q, hpoly, hq, this⟩
  Conversely, suppose ∃ q ∈ polynomials,
    q has degree (m - 1) ∧ ∀ z : F, p z = (z - a) ⋅ q z
    Choose q ∈ polynomials (F := F) such that
        q has degree (m - 1) ∧ ∀ z : F, p z = (z - a) ⋅ q z
      := this
    We have p a = (a - a) ⋅ q a
      := ‹q ∈ polynomials ∧ HasDegree q (m - 1) ∧ ∀ z : F, p z = (z - a) ⋅ q z›.2.2 a
    Then p a = 0, as desired
      := by rw [this]; ring

Theorem 4.8 zeros_le_degree (degree m implies at most m zeros)
  Let m ∈ ℕ.
  Suppose 0 < m.
  Let p ∈ polynomials.
  Suppose p has degree m.
  Then ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ m.
Proof
  We claim that (∀ k : ℕ, 0 < k → ∀ r ∈ polynomials,
      r has degree k → ∃ S : Finset F,
        (∀ z : F, z ∈ S ↔ z ∈ zeros r) ∧ S.card ≤ k)
    Let k ∈ ℕ
    We use strong induction on k
    Suppose 0 < k
    Let r ∈ polynomials (F := F)
    Suppose r has degree k
    We consider the cases of k = 1
    Case k = 1
      We have r has degree 1
        := by rw [← ‹k = 1›]; exact ‹HasDegree r k›
      Choose a : Fin 2 → F such that a 1 ≠ 0 ∧
          ∀ z : F, r z = ∑ j, a j ⋅ z ^ j.val
        := this
      We claim that for all z ∈ F, r z = a 0 + a 1 ⋅ z
        Let z ∈ F
        By sum_two, r z = a 0 + a 1 ⋅ z
          := by rw [‹a 1 ≠ 0 ∧ ∀ z : F, r z = ∑ j, a j ⋅ z ^ j.val›.2 z,
            sum_two]; simp only [Fin.val_zero, Fin.val_one]; ring
      We have a 1 ≠ 0
        := ‹a 1 ≠ 0 ∧ ∀ z : F, r z = ∑ j, a j ⋅ z ^ j.val›.1
      We claim that for all z ∈ F, z ∈ ({-a 0 / a 1} : Finset F) ↔ z ∈ zeros r
        Let z ∈ F
        By linear_zero, r z = 0 ↔ z = -a 0 / a 1
          := by
            rw [‹∀ z : F, r z = a 0 + a 1 ⋅ z› z]
            exact linear_zero (a := a 0) (b := a 1) (z := z) ‹a 1 ≠ 0›
        By member_singleton, z ∈ ({-a 0 / a 1} : Finset F) ↔ z ∈ zeros r
          := by rw [member_singleton (x := z) (y := -a 0 / a 1)]; exact this.symm
      By singleton_card, ({-a 0 / a 1} : Finset F).card ≤ k
        := by rw [singleton_card]; omega
      Take {-a 0 / a 1}
      Thus (∀ z : F, z ∈ ({-a 0 / a 1} : Finset F) ↔ z ∈ zeros r) ∧
          ({-a 0 / a 1} : Finset F).card ≤ k
        := ⟨‹∀ z : F, z ∈ {-a 0 / a 1} ↔ z ∈ zeros r›, this⟩
    Case k ≠ 1
      We have 1 < k
        := by omega
      We consider the cases (¬ ∃ a : F, r a = 0) and (∃ a : F, r a = 0)
        := (Classical.em (∃ a : F, r a = 0)).symm
      Case ¬ ∃ a : F, r a = 0
        We claim that for all z ∈ F, z ∈ (∅ : Finset F) ↔ z ∈ zeros r
          Let z ∈ F
          First suppose z ∈ (∅ : Finset F)
            But z ∉ (∅ : Finset F), a contradiction
              := member_empty z
          Conversely, suppose z ∈ zeros r
            We have ∃ a : F, r a = 0
              := ⟨z, this⟩
            Thus z ∈ (∅ : Finset F)
              := (‹¬ ∃ a : F, r a = 0› this).elim
        By card_empty, (∅ : Finset F).card ≤ k
          := by rw [card_empty]; omega
        Thus ∃ S : Finset F, (∀ z : F, z ∈ S ↔ z ∈ zeros r) ∧ S.card ≤ k
          := ⟨∅, ‹∀ z : F, z ∈ (∅) ↔ z ∈ zeros r›, this⟩
      Case ∃ a : F, r a = 0
        Choose a ∈ F such that r a = 0
          := this
        Choose q ∈ polynomials (F := F) such that
            q has degree (k - 1) ∧ ∀ z : F, r z = (z - a) ⋅ q z using 4.6
          := (zero_iff_factor (m := k) (p := r) (a := a) ‹0 < k› ‹r ∈ polynomials›
            ‹HasDegree r k›).mp ‹r a = 0›
        We have q has degree (k - 1) ∧ ∀ z : F, r z = (z - a) ⋅ q z
          := ‹q ∈ polynomials ∧ HasDegree q (k - 1) ∧ ∀ z : F, r z = (z - a) ⋅ q z›.2
        By the induction hypothesis, ∃ S : Finset F,
            (∀ z : F, z ∈ S ↔ z ∈ zeros q) ∧ S.card ≤ k - 1
          := ih (k - 1) (by omega) (by omega) q
            ‹q ∈ polynomials ∧ HasDegree q (k - 1) ∧ ∀ z : F, r z = (z - a) ⋅ q z›.1
            this.1
        Choose S : Finset F such that
            (∀ z : F, z ∈ S ↔ z ∈ zeros q) ∧ S.card ≤ k - 1
          := this
        We claim that for all z ∈ F, z ∈ insert a S ↔ z ∈ zeros r
          Let z ∈ F
          We have r z = 0 ↔ z = a ∨ q z = 0 using product_zero and difference_zero
            := by rw [‹HasDegree q (k - 1) ∧ ∀ z : F, r z = (z - a) ⋅ q z›.2 z,
              product_zero, difference_zero]
          By member_insert, z ∈ insert a S ↔ z ∈ zeros r
            := by
              rw [member_insert, ‹(∀ z : F, z ∈ S ↔ z ∈ zeros q) ∧ S.card ≤ k - 1›.1 z]
              exact this.symm
        By insert_card_le, (insert a S).card ≤ S.card + 1
          := insert_card_le S a
        Hence (insert a S).card ≤ k
          := by omega
        Thus ∃ T : Finset F, (∀ z : F, z ∈ T ↔ z ∈ zeros r) ∧ T.card ≤ k
          := ⟨insert a S, ‹∀ z : F, z ∈ insert a S ↔ z ∈ zeros r›, this⟩
  Thus ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ m, as desired
    := this m ‹0 < m› p ‹p ∈ polynomials› ‹HasDegree p m›

Theorem 4.8 of Axler2024 is proved by zeros_le_degree.

Definition monomials
  Let n ∈ ℕ.
  Define monomials n = the list (fun _z : F ↦ 1), (fun z : F ↦ z), …, (fun z : F ↦ z ^ n).

Theorem monomial_combination_value
  Let n ∈ ℕ and a ∈ Fin (n + 1) → F and z ∈ F.
  Then (∑ i, a i • monomials n i) z = ∑ i, a i ⋅ z ^ i.val.
Proof
  By sum_map, (∑ i, a i • monomials n i) z = ∑ i, a i ⋅ z ^ i.val
    := sum_map Finset.univ (f := fun p : F → F ↦ p z) (fun i ↦ a i • monomials n i) rfl (fun _ _ ↦ rfl)

Theorem monomials_span
  Let n ∈ ℕ.
  Then span (monomials (F := F) n) = polyLE n.
Proof
  We claim that (span (monomials (F := F) n) ⊆ polyLE n)
    Let p ∈ span (monomials (F := F) n)
    Choose a ∈ Fin (n + 1) → F such that p = ∑ i, a i • monomials n i
      := this
    We claim that (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val)
      Let z ∈ F
      By monomial_combination_value, p z = ∑ i, a i ⋅ z ^ i.val
        := by rw [‹p = ∑ i, a i • monomials n i›, monomial_combination_value]
    By represented_polynomial_mem_polyLE, p ∈ polyLE n
      := represented_polynomial_mem_polyLE this
  We claim that (polyLE (F := F) n ⊆ span (monomials n))
    Let p ∈ polyLE (F := F) n
    Choose a ∈ Fin (n + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
        using polyLE_coefficients
      := polyLE_coefficients this
    We claim that (∀ z : F, p z = (∑ i, a i • monomials n i) z)
      Let z ∈ F
      By monomial_combination_value, p z = (∑ i, a i • monomials n i) z
        := by rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, monomial_combination_value]
    We have p = ∑ i, a i • monomials n i
      := funext this
    Thus p ∈ span (monomials n)
      := ⟨a, this⟩
  Thus span (monomials (F := F) n) = polyLE n
    := Arta.Almanac.Sets.subset_antisymm ‹span (monomials n) ⊆ polyLE n› this

Theorem monomials_independent
  Let n ∈ ℕ.
  Then (monomials (F := F) n) is linearly independent.
Proof
  Let a ∈ Fin (n + 1) → F
  Suppose ∑ i, a i • monomials n i = 0
  We claim that (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = 0)
    Let z ∈ F
    By monomial_combination_value, (∑ i, a i ⋅ z ^ i.val) = 0
      := by rw [← monomial_combination_value, ‹∑ i, a i • monomials n i = 0›]; exact rfl
  By zero_polynomial_coefficients, ∀ i, a i = 0
    := zero_polynomial_coefficients this

Theorem monomials_basis
  Let n ∈ ℕ.
  Then (monomials (F := F) n) is a basis of (polyLE n).
Proof
  By monomials_independent, (monomials (F := F) n) is linearly independent
    := monomials_independent n
  By monomials_span, span (monomials (F := F) n) = polyLE n
    := monomials_span n
  Thus (monomials (F := F) n) is a basis of (polyLE n)
    := ⟨‹LinIndep (monomials n)›, this⟩

Theorem polyLE_subspace
  Let n ∈ ℕ.
  Then (polyLE n) is a subspace of (F → F).
Proof
  By 2.6 and monomials_span, (polyLE n) is a subspace of (F → F)
    := by rw [← monomials_span]; exact (span_smallest (monomials n)).1

Theorem polyLE_finite_dimensional
  Let n ∈ ℕ.
  Then (polyLE (F := F) n) is finite-dimensional.
Proof
  By monomials_span, (polyLE (F := F) n) is finite-dimensional
    := ⟨n + 1, monomials n, monomials_span n⟩

Theorem polyLE_dimension
  Let n ∈ ℕ.
  Then dim (polyLE (F := F) n) = n + 1.
Proof
  By monomials_basis, (monomials (F := F) n) is a basis of (polyLE n)
    := monomials_basis n
  By dim_eq_length, dim (polyLE (F := F) n) = n + 1
    := dim_eq_length (U := polyLE (F := F) n) (v := monomials n) this

section SubspaceBasisCriterion

Throughout, let V be a vector space over F.

Theorem independent_basis_in
  Let U ⊆ V.
  Suppose U is finite-dimensional.
  Let n ∈ ℕ and v ∈ Fin n → V.
  Suppose v is linearly independent and ∀ i, v i ∈ U.
  Suppose n = dim U.
  Then v is a basis of U.
Proof
  Choose k ∈ ℕ such that ∃ w : Fin k → V, (Fin.append v w) is a basis of U
      using extend_basis_in
    := extend_basis_in ‹IsFiniteDimensional U› (u := v)
      ‹LinIndep v› ‹∀ i, v i ∈ U›
  Choose w ∈ Fin k → V such that (Fin.append v w) is a basis of U
    := this
  By dim_eq_length, dim U = n + k
    := dim_eq_length (v := Fin.append v w) this
  Hence k = 0
    := by omega
  Substituting 0 for k
    := this
  By append_left, ∀ i : Fin n, Fin.append v w i = v i
    := append_left v w
  Hence Fin.append v w = v
    := funext this
  Thus v is a basis of U
    := by rw [← this]; exact ‹IsBasis (Fin.append v w) U›

Theorem independent_combination_unique
  Let N ∈ ℕ and v : Fin N → V and a, b : Fin N → F.
  Suppose v is linearly independent.
  Suppose (∑ i, a i • v i) = ∑ i, b i • v i.
  Then a = b.
Proof
  We claim that ∀ i : Fin N, (a i - b i) • v i = a i • v i - b i • v i
    Let i ∈ Fin N
    By scalar_sub_smul, (a i - b i) • v i = a i • v i - b i • v i
      := scalar_sub_smul (a i) (b i) (v i)
  By sum_equal and sum_subtract, (∑ i, (a i - b i) • v i) = 0
    := by rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i), sum_subtract,
      ‹(∑ i, a i • v i) = ∑ i, b i • v i›]; exact (sub_eq_zero _ _).mpr rfl
  We have ∀ i, a i - b i = 0
    := ‹LinIndep v› (fun i ↦ a i - b i) this
  We claim that ∀ i : Fin N, a i = b i
    Let i ∈ Fin N
    Then a i - b i = 0
      := ‹∀ i, a i - b i = 0› i
    By difference_zero, a i = b i
      := (difference_zero (a i) (b i)).mp this
  Then a = b
    := funext this

end SubspaceBasisCriterion

Theorem ordered_degrees_independent
  Let n ∈ ℕ and v : Fin (n + 1) → (F → F).
  Suppose ∀ i, (v i) has degree i.val.
  Then v is linearly independent.
Proof
  We claim that ∀ i : Fin (n + 1), ∃ a : Fin (n + 1) → F,
      a i ≠ 0 ∧ (∀ j, i.val < j.val → a j = 0) ∧
        ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val, and call this representations
    Let i ∈ Fin (n + 1)
    Choose b : Fin (i.val + 1) → F such that
        b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val
      := ‹∀ i, HasDegree (v i) i.val› i
    Define a = padFinite b (n + 1)
    By padFinite_value, a i = b (Fin.last i.val)
      := padFinite_value (a := b) (j := Fin.last i.val) rfl
    Hence a i ≠ 0
      := by rw [this]; exact ‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.1
    We claim that ∀ j : Fin (n + 1), i.val < j.val → a j = 0
      Let j ∈ Fin (n + 1)
      Suppose i.val < j.val
      By padFinite_zero, a j = 0
        := padFinite_zero (a := b) (i := j) (by omega)
    We claim that ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val
      Let z ∈ F
      By sum_padFinite, v i z = ∑ j, a j ⋅ z ^ j.val
        := by
          rw [‹b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val›.2 z]
          exact (sum_padFinite (a := b) (n := n + 1) (f := fun k ↦ z ^ k) (by omega)).symm
    Then ∃ a : Fin (n + 1) → F, a i ≠ 0 ∧
        (∀ j, i.val < j.val → a j = 0) ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val
      := ⟨a, ‹a i ≠ 0›, ‹∀ j : Fin (n + 1), i.val < j.val → a j = 0›, this⟩
  For each i, choose A i : Fin (n + 1) → F such that
      (A i) i ≠ 0 ∧ (∀ j, i.val < j.val → (A i) j = 0) ∧
        ∀ z : F, v i z = ∑ j, (A i) j ⋅ z ^ j.val using representations
    := representations
  Let c ∈ Fin (n + 1) → F
  Suppose ∑ i, c i • v i = 0
  Define d = fun j : Fin (n + 1) ↦ ∑ i, c i ⋅ A i j
  We claim that ∀ z : F, (∑ j, d j ⋅ z ^ j.val) = 0
    Let z ∈ F
    We have (∑ i, c i • v i) z = 0
      := congrFun ‹∑ i, c i • v i = 0› z
    By sum_map, (∑ i, c i ⋅ v i z) = (∑ i, c i • v i) z
      := (sum_map Finset.univ (f := fun p : F → F ↦ p z)
        (fun i ↦ c i • v i) rfl (fun _ _ ↦ rfl)).symm
    Hence (∑ i, c i ⋅ v i z) = 0
      := this.trans ‹(∑ i, c i • v i) z = 0›
    We claim that ∀ i : Fin (n + 1), c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val
      Let i ∈ Fin (n + 1)
      Then c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val
        := by rw [(‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
          ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.2 z]
    By sum_equal, (∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0
      := by rw [← sum_equal (S := Finset.univ) (fun i _ ↦ this i)]; exact ‹(∑ i, c i ⋅ v i z) = 0›
    By weighted_sum_interchange,
        (∑ j, d j ⋅ z ^ j.val) = ∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val
      := (weighted_sum_interchange (c := c) (h := A) (v := fun j ↦ z ^ j.val)).symm
    Hence (∑ j, d j ⋅ z ^ j.val) = 0
      := this.trans ‹(∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0›
  By zero_polynomial_coefficients, ∀ j, d j = 0
    := zero_polynomial_coefficients (a := d) this
  We claim that ¬ ∃ i : Fin (n + 1), c i ≠ 0
    Suppose ∃ i : Fin (n + 1), c i ≠ 0
    Define nonzero = fun i : Fin (n + 1) ↦ c i ≠ 0
    Choose k ∈ Fin (n + 1) such that c k ≠ 0 ∧ ∀ i, c i ≠ 0 → i ≤ k
        using greatest_finite_index
      := greatest_finite_index (P := nonzero) ‹∃ i : Fin (n + 1), c i ≠ 0›
    We claim that ∀ i : Fin (n + 1), i ≠ k → c i ⋅ A i k = 0
      Let i ∈ Fin (n + 1)
      Suppose i ≠ k
      We consider the cases of i.val < k.val
      Case i.val < k.val
        We have A i k = 0
          := (‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
            ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› i).2.1 k this
        Then c i ⋅ A i k = 0
          := by rw [this]; ring
      Case ¬ i.val < k.val
        We claim that c i = 0
          Suppose for a contradiction that c i ≠ 0
          We have i ≤ k
            := ‹c k ≠ 0 ∧ ∀ i, c i ≠ 0 → i ≤ k›.2 i this
          We have i.val = k.val
            := by omega
          We have i = k
            := Fin.ext this
          This is a contradiction
        Then c i ⋅ A i k = 0
          := by rw [this]; ring
    By sum_at_single, d k = c k ⋅ A k k
      := sum_at_single (f := fun i ↦ c i ⋅ A i k) this
    We have c k ⋅ A k k = 0
      := by rw [← this]; exact ‹∀ j, d j = 0› k
    By product_zero, c k = 0 ∨ A k k = 0
      := (product_zero (c k) (A k k)).mp this
    We consider the cases c k = 0 and A k k = 0
      := this
    Case c k = 0
      This is a contradiction
    Case A k k = 0
      But A k k ≠ 0, a contradiction
        := (‹∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧
          ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val› k).1
  Let i ∈ Fin (n + 1)
  Suppose for a contradiction that c i ≠ 0
  We have ∃ j : Fin (n + 1), c j ≠ 0
    := ⟨i, this⟩
  This is a contradiction

Theorem ordered_degrees_basis
  Let n ∈ ℕ and v : Fin (n + 1) → (F → F).
  Suppose ∀ i, (v i) has degree i.val.
  Then v is a basis of (polyLE n).
Proof
  By ordered_degrees_independent, v is linearly independent
    := ordered_degrees_independent ‹∀ i, HasDegree (v i) i.val›
  We claim that ∀ i, v i ∈ polyLE n
    Let i ∈ Fin (n + 1)
    Choose a : Fin (i.val + 1) → F such that
        a (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val
      := ‹∀ i, HasDegree (v i) i.val› i
    We have v i ∈ polynomials
      := ⟨i.val, a, ‹a (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val›.2⟩
    By 2.11, degree (v i) = i.val
      := by rw [← (degree_spec (v i)).2.1 i.val]; exact ‹∀ i, HasDegree (v i) i.val› i
    By withBot_coe_le_iff, degree (v i) ≤ n
      := by rw [this]; exact (withBot_coe_le_iff i.val n).mpr (by omega)
    Then v i ∈ polyLE n
      := ⟨‹v i ∈ polynomials›, this⟩
  By polyLE_finite_dimensional, (polyLE (F := F) n) is finite-dimensional
    := polyLE_finite_dimensional n
  By polyLE_dimension, dim (polyLE (F := F) n) = n + 1
    := polyLE_dimension n
  We have v is a basis of (polyLE n) using independent_basis_in
    := independent_basis_in (U := polyLE (F := F) n)
      ‹IsFiniteDimensional (polyLE n)› ‹LinIndep v›
      ‹∀ i, v i ∈ polyLE n› this.symm

Theorem ordered_degrees_basis_size
  Let N ∈ ℕ and v : Fin N → (F → F).
  Suppose 0 < N and ∀ i, (v i) has degree i.val.
  Then v is a basis of (polyLE (N - 1)).
Proof
  Choose n ∈ ℕ such that N = n + 1
    := ⟨N - 1, by omega⟩
  Substituting (n + 1) for N
  By ordered_degrees_basis, v is a basis of (polyLE n)
    := ordered_degrees_basis ‹∀ i, HasDegree (v i) i.val›
  Then v is a basis of (polyLE (n + 1 - 1))
    := this

Definition divisionList
  Let m, k ∈ ℕ and s : F → F.
  Define divisionList m k s = the list
    (fun _z : F ↦ 1), (fun z : F ↦ z), …, (fun z : F ↦ z ^ (m - 1)),
    s, (fun z : F ↦ z ⋅ s z), …, (fun z : F ↦ z ^ (k - 1) ⋅ s z).

Theorem divisionList_degree
  Let m, k ∈ ℕ and s : F → F.
  Suppose s has degree m.
  Then ∀ i : Fin (m + k), (divisionList m k s i) has degree i.val.
Proof
  Let i ∈ Fin (m + k)
  By append_index_cases, (∃ j : Fin m, i = Fin.castAdd k j) ∨
      ∃ j : Fin k, i = Fin.natAdd m j
    := append_index_cases i
  We consider the cases (∃ j : Fin m, i = Fin.castAdd k j) and
      (∃ j : Fin k, i = Fin.natAdd m j)
    := this
  Case ∃ j : Fin m, i = Fin.castAdd k j
    Choose j ∈ Fin m such that i = Fin.castAdd k j
      := this
    By append_left, divisionList m k s i = (fun z : F ↦ z ^ j.val)
      := by rw [‹i = Fin.castAdd k j›]; exact append_left _ _ j
    By monomial_hasDegree, (divisionList m k s i) has degree i.val
      := by rw [this, ‹i = Fin.castAdd k j›]; exact monomial_hasDegree j.val
  Case ∃ j : Fin k, i = Fin.natAdd m j
    Choose j ∈ Fin k such that i = Fin.natAdd m j
      := this
    By append_right, divisionList m k s i = (fun z : F ↦ z ^ j.val ⋅ s z)
      := by rw [‹i = Fin.natAdd m j›]; exact append_right _ _ j
    By monomial_mul_hasDegree, (divisionList m k s i) has degree (j.val + m)
      := by rw [this]; exact monomial_mul_hasDegree (p := s) (n := m) (k := j.val) ‹HasDegree s m›
    We have i.val = j.val + m
      := by rw [‹i = Fin.natAdd m j›]; simp only [Fin.val_natAdd]; omega
    Then (divisionList m k s i) has degree i.val
      := by rw [this]; exact ‹HasDegree (divisionList m k s i) (j.val + m)›

Theorem divisionList_append_value
  Let m, k ∈ ℕ and s : F → F and a : Fin m → F and b : Fin k → F and z ∈ F.
  Then (∑ i, Fin.append a b i • divisionList m k s i) z =
    s z ⋅ (∑ j, b j ⋅ z ^ j.val) + ∑ i, a i ⋅ z ^ i.val.
Proof
  By sum_append_pairs_apply, (∑ i, Fin.append a b i • divisionList m k s i) z =
      (∑ i, a i ⋅ z ^ i.val) + ∑ j, b j ⋅ (z ^ j.val ⋅ s z)
    := sum_append_pairs_apply a b _ _ (fun c p ↦ c • p) z
  We claim that ∀ j : Fin k, b j ⋅ (z ^ j.val ⋅ s z) = s z ⋅ (b j ⋅ z ^ j.val)
    Let j ∈ Fin k
    Then b j ⋅ (z ^ j.val ⋅ s z) = s z ⋅ (b j ⋅ z ^ j.val)
      := by ring
  By sum_equal and Arta.Almanac.FiniteSums.mul_sum,
      (∑ j, b j ⋅ (z ^ j.val ⋅ s z)) = s z ⋅ ∑ j, b j ⋅ z ^ j.val
    := by
      rw [sum_equal (S := Finset.univ) (fun j _ ↦ this j)]
      exact (Arta.Almanac.FiniteSums.mul_sum Finset.univ (fun j : Fin k ↦ b j ⋅ z ^ j.val) (s z)).symm
  Then (∑ i, Fin.append a b i • divisionList m k s i) z =
      s z ⋅ (∑ j, b j ⋅ z ^ j.val) + ∑ i, a i ⋅ z ^ i.val
    := by rw [‹(∑ i, Fin.append a b i • divisionList m k s i) z =
      (∑ i, a i ⋅ z ^ i.val) + ∑ j, b j ⋅ (z ^ j.val ⋅ s z)›, this]; ring

Theorem division_exists
  Let p, s ∈ polynomials.
  Suppose s ≠ 0.
  Then ∃ q ∈ polynomials (F := F), ∃ r ∈ polynomials,
    p = s ⋅ q + r ∧ degree r < degree s.
Proof
  Choose m ∈ ℕ such that s has degree m using polynomial_degree_exists
    := polynomial_degree_exists ‹s ∈ polynomials› ‹s ≠ 0›
  By 2.11, degree s = m
    := by rw [← (degree_spec s).2.1 m]; exact this
  We consider the cases of degree p < degree s
  Case degree p < degree s
    By polynomial_zero, (0 : F → F) ∈ polynomials
      := polynomial_zero
    We claim that ∀ z : F, p z = s z ⋅ 0 + p z
      Let z ∈ F
      Then p z = s z ⋅ 0 + p z
        := by ring
    We have p = s ⋅ 0 + p
      := funext this
    Then ∃ q ∈ polynomials, ∃ r ∈ polynomials,
        p = s ⋅ q + r ∧ degree r < degree s
      := ⟨0, ‹0 ∈ polynomials›, p, ‹p ∈ polynomials›, this,
        ‹degree p < degree s›⟩
  Case ¬ degree p < degree s
    We claim that p ≠ 0
      Suppose p = 0
      By 2.11, degree p = -∞
        := (degree_spec p).1 this
      By withBot_bottom_less, degree p < degree s
        := by rw [this, ‹degree s = m›]; exact withBot_bottom_less m
      This is a contradiction
    Choose n ∈ ℕ such that p has degree n using polynomial_degree_exists
      := polynomial_degree_exists ‹p ∈ polynomials› this
    By 2.11, degree p = n
      := by rw [← (degree_spec p).2.1 n]; exact this
    We claim that ¬ n < m
      Suppose n < m
      By withBot_coe_lt_iff, degree p < degree s
        := by
          rw [‹degree p = n›, ‹degree s = m›]
          exact (withBot_coe_lt_iff n m).mpr ‹n < m›
      This is a contradiction
    Hence m ≤ n
      := by omega
    Define k = n - m + 1
    We have m + k = (n - m + m) + 1
      := by unfold k; omega
    By Arta.Almanac.Naturals.subtract_add, m + k = n + 1
      := by rw [this, Arta.Almanac.Naturals.subtract_add ‹m ≤ n›]
    By divisionList_degree, ∀ i : Fin (m + k), (divisionList m k s i) has degree i.val
      := divisionList_degree (k := k) ‹HasDegree s m›
    By ordered_degrees_basis_size, (divisionList m k s) is a basis of (polyLE (m + k - 1))
      := ordered_degrees_basis_size (v := divisionList m k s) (by omega) this
    We have m + k - 1 = n
      := congrArg (fun t : ℕ ↦ t - 1) ‹m + k = n + 1›
    Hence (divisionList m k s) is a basis of (polyLE n)
      := by rw [← this]; exact ‹IsBasis (divisionList m k s) (polyLE (m + k - 1))›
    By withBot_coe_le_iff, (n : ℕ ∪ {-∞}) ≤ n
      := (withBot_coe_le_iff n n).mpr (by omega)
    We have degree p ≤ n
      := by simp only [‹degree p = n›]; exact this
    We have p ∈ polyLE n
      := ⟨‹p ∈ polynomials›, this⟩
    We have p ∈ span (divisionList m k s)
      := by rw [‹IsBasis (divisionList m k s) (polyLE n)›.2]; exact this
    Choose a : Fin (m + k) → F such that p = ∑ i, a i • divisionList m k s i
      := this
    Choose c, b such that a = Fin.append c b using exists_append
      := exists_append a
    Define q = fun z : F ↦ ∑ j, b j ⋅ z ^ j.val
    Define r = fun z : F ↦ ∑ i, c i ⋅ z ^ i.val
    By finite_polynomial_sum, q ∈ polynomials
      := finite_polynomial_sum b
    By finite_polynomial_sum, r ∈ polynomials
      := finite_polynomial_sum c
    By finite_polynomial_degree, degree r < m
      := finite_polynomial_degree c
    Hence degree r < degree s
      := by rw [‹degree s = m›]; exact this
    We claim that ∀ z : F, p z = s z ⋅ q z + r z
      Let z ∈ F
      By divisionList_append_value, p z = s z ⋅ q z + r z
        := by
          rw [‹p = ∑ i, a i • divisionList m k s i›, ‹a = Fin.append c b›]
          exact divisionList_append_value s c b z
    We have p = s ⋅ q + r
      := funext this
    Then ∃ q ∈ polynomials, ∃ r ∈ polynomials,
        p = s ⋅ q + r ∧ degree r < degree s
      := ⟨q, ‹q ∈ polynomials›, r, ‹r ∈ polynomials›, this, ‹degree r < degree s›⟩

Theorem division_unique
  Let s, q, q', r, r' ∈ polynomials (F := F).
  Suppose s ≠ 0.
  Suppose s ⋅ q + r = s ⋅ q' + r'.
  Suppose degree r < degree s and degree r' < degree s.
  Then q' = q ∧ r' = r.
Proof
  Choose m ∈ ℕ such that s has degree m using polynomial_degree_exists
    := polynomial_degree_exists ‹s ∈ polynomials› ‹s ≠ 0›
  By 2.11, degree s = m
    := by rw [← (degree_spec s).2.1 m]; exact this
  We have degree r < m ∧ degree r' < m
    := by rw [← this]; exact ⟨‹degree r < degree s›, ‹degree r' < degree s›⟩
  Choose a : Fin m → F such that ∀ z : F, r z = ∑ i, a i ⋅ z ^ i.val
      using polynomial_degree_lt_coefficients
    := polynomial_degree_lt_coefficients ‹r ∈ polynomials› this.1
  Choose a' : Fin m → F such that ∀ z : F, r' z = ∑ i, a' i ⋅ z ^ i.val
      using polynomial_degree_lt_coefficients
    := polynomial_degree_lt_coefficients ‹r' ∈ polynomials›
      ‹degree r < m ∧ degree r' < m›.2
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F, ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := ‹q ∈ polynomials›
  Choose b : Fin (n + 1) → F such that ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := this
  Choose n' ∈ ℕ such that ∃ b' : Fin (n' + 1) → F, ∀ z : F, q' z = ∑ i, b' i ⋅ z ^ i.val
    := ‹q' ∈ polynomials›
  Choose b' : Fin (n' + 1) → F such that ∀ z : F, q' z = ∑ i, b' i ⋅ z ^ i.val
    := this
  Define k = n + n' + 1
  Define B = padFinite b k
  Define B' = padFinite b' k
  We claim that ∀ z : F, q z = ∑ i, B i ⋅ z ^ i.val
    Let z ∈ F
    By sum_padFinite, q z = ∑ i, B i ⋅ z ^ i.val
      := by
        rw [‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val› z]
        exact (sum_padFinite (a := b) (n := k) (f := fun j ↦ z ^ j) (by unfold k; omega)).symm
  We claim that ∀ z : F, q' z = ∑ i, B' i ⋅ z ^ i.val
    Let z ∈ F
    By sum_padFinite, q' z = ∑ i, B' i ⋅ z ^ i.val
      := by
        rw [‹∀ z : F, q' z = ∑ i, b' i ⋅ z ^ i.val› z]
        exact (sum_padFinite (a := b') (n := k) (f := fun j ↦ z ^ j) (by unfold k; omega)).symm
  By divisionList_degree, ∀ i : Fin (m + k), (divisionList m k s i) has degree i.val
    := divisionList_degree (k := k) ‹HasDegree s m›
  By ordered_degrees_basis_size, (divisionList m k s) is a basis of (polyLE (m + k - 1))
    := ordered_degrees_basis_size (v := divisionList m k s) (by unfold k; omega) this
  We have (divisionList m k s) is linearly independent
    := this.1
  We claim that ∀ z : F,
      (∑ i, Fin.append a B i • divisionList m k s i) z =
        (∑ i, Fin.append a' B' i • divisionList m k s i) z
    Let z ∈ F
    We have s z ⋅ q z + r z = s z ⋅ q' z + r' z
      := congrFun ‹s ⋅ q + r = s ⋅ q' + r'› z
    By divisionList_append_value,
        (∑ i, Fin.append a B i • divisionList m k s i) z =
          (∑ i, Fin.append a' B' i • divisionList m k s i) z
      := by rw [divisionList_append_value, divisionList_append_value,
        ← ‹∀ z : F, q z = ∑ i, B i ⋅ z ^ i.val› z,
        ← ‹∀ z : F, q' z = ∑ i, B' i ⋅ z ^ i.val› z,
        ← ‹∀ z : F, r z = ∑ i, a i ⋅ z ^ i.val› z,
        ← ‹∀ z : F, r' z = ∑ i, a' i ⋅ z ^ i.val› z]; exact this
  We have (∑ i, Fin.append a B i • divisionList m k s i) =
      ∑ i, Fin.append a' B' i • divisionList m k s i
    := funext this
  By independent_combination_unique, Fin.append a B = Fin.append a' B'
    := independent_combination_unique (v := divisionList m k s)
      (a := Fin.append a B) (b := Fin.append a' B')
      ‹LinIndep (divisionList m k s)› this
  We claim that ∀ i : Fin m, a i = a' i
    Let i ∈ Fin m
    By append_left, a i = a' i
      := by
        rw [← append_left a B i, ← append_left a' B' i]
        exact congrFun ‹Fin.append a B = Fin.append a' B'› (Fin.castAdd k i)
  We have a = a'
    := funext this
  We claim that ∀ j : Fin k, B j = B' j
    Let j ∈ Fin k
    By append_right, B j = B' j
      := by
        rw [← append_right a B j, ← append_right a' B' j]
        exact congrFun ‹Fin.append a B = Fin.append a' B'› (Fin.natAdd m j)
  We have B = B'
    := funext this
  We claim that ∀ z : F, q' z = q z
    Let z ∈ F
    Then q' z = q z
      := by rw [‹∀ z : F, q' z = ∑ i, B' i ⋅ z ^ i.val› z,
        ‹∀ z : F, q z = ∑ i, B i ⋅ z ^ i.val› z, ‹B = B'›]
  We have q' = q
    := funext this
  We claim that ∀ z : F, r' z = r z
    Let z ∈ F
    Then r' z = r z
      := by rw [‹∀ z : F, r' z = ∑ i, a' i ⋅ z ^ i.val› z,
        ‹∀ z : F, r z = ∑ i, a i ⋅ z ^ i.val› z, ‹a = a'›]
  We have r' = r
    := funext this
  Then q' = q ∧ r' = r
    := ⟨‹q' = q›, this⟩

Theorem 4.9 division_algorithm (division algorithm for polynomials)
  Let p, s ∈ polynomials.
  Suppose s ≠ 0.
  Then ∃ q ∈ polynomials, ∃ r ∈ polynomials,
    p = s ⋅ q + r ∧ degree r < degree s ∧
    ∀ q' ∈ polynomials, ∀ r' ∈ polynomials (F := F),
      p = s ⋅ q' + r' → degree r' < degree s → q' = q ∧ r' = r.
Proof
  Choose q ∈ polynomials (F := F) such that ∃ r ∈ polynomials,
      p = s ⋅ q + r ∧ degree r < degree s using division_exists
    := division_exists ‹p ∈ polynomials› ‹s ∈ polynomials› ‹s ≠ 0›
  We have q ∈ polynomials
    := this.1
  Choose r ∈ polynomials (F := F) such that p = s ⋅ q + r ∧ degree r < degree s
    := ‹q ∈ polynomials ∧ ∃ r ∈ polynomials, p = s ⋅ q + r ∧ degree r < degree s›.2
  We have r ∈ polynomials
    := this.1
  We have p = s ⋅ q + r ∧ degree r < degree s
    := ‹r ∈ polynomials ∧ p = s ⋅ q + r ∧ degree r < degree s›.2
  We claim that ∀ q' ∈ polynomials, ∀ r' ∈ polynomials,
      p = s ⋅ q' + r' → degree r' < degree s → q' = q ∧ r' = r
    Let q' ∈ polynomials (F := F)
    Let r' ∈ polynomials (F := F)
    Suppose p = s ⋅ q' + r'
    Suppose degree r' < degree s
    We have s ⋅ q + r = s ⋅ q' + r'
      := ‹p = s ⋅ q + r ∧ degree r < degree s›.1.symm.trans ‹p = s ⋅ q' + r'›
    By division_unique, q' = q ∧ r' = r
      := division_unique ‹s ∈ polynomials› ‹q ∈ polynomials› ‹q' ∈ polynomials›
        ‹r ∈ polynomials› ‹r' ∈ polynomials› ‹s ≠ 0› this
        ‹p = s ⋅ q + r ∧ degree r < degree s›.2 ‹degree r' < degree s›
  Then ∃ q ∈ polynomials, ∃ r ∈ polynomials,
      p = s ⋅ q + r ∧ degree r < degree s ∧
      ∀ q' ∈ polynomials, ∀ r' ∈ polynomials,
        p = s ⋅ q' + r' → degree r' < degree s → q' = q ∧ r' = r, as desired
    := ⟨q, ‹q ∈ polynomials›, r, ‹r ∈ polynomials›,
      ‹p = s ⋅ q + r ∧ degree r < degree s›.1,
      ‹p = s ⋅ q + r ∧ degree r < degree s›.2, this⟩

open Complex renaming I → i in
Theorem complex_nth_root
  Let w ∈ ℂ and k ∈ ℕ.
  Suppose 0 < k.
  Then ∃ β : ℂ, β ^ k = w.
Proof
  Choose r ∈ ℝ such that ∃ θ : ℝ, 0 ≤ r ∧
      r ⋅ (Real.cos θ + Real.sin θ ⋅ i) = w using polar_coordinates
    := polar_coordinates w
  Choose θ ∈ ℝ such that 0 ≤ r ∧
      r ⋅ (Real.cos θ + Real.sin θ ⋅ i) = w
    := this
  Choose x ∈ ℝ such that 0 ≤ x ∧ x ^ k = r using nonnegative_nth_root
    := nonnegative_nth_root ‹0 ≤ r ∧
      r ⋅ (Real.cos θ + Real.sin θ ⋅ Complex.I) = w›.1 ‹0 < k›
  Define α = θ / k
  By natural_cast_nonzero, (k : ℝ) ≠ 0
    := natural_cast_nonzero ‹0 < k›
  By multiply_quotient_cancel, k ⋅ α = θ
    := multiply_quotient_cancel θ ‹(k : ℝ) ≠ 0›
  By de_moivre, (Real.cos α + Real.sin α ⋅ i) ^ k =
      Real.cos θ + Real.sin θ ⋅ i
    := by rw [de_moivre, this]
  Define β = x ⋅ (Real.cos α + Real.sin α ⋅ i)
  By power_product, β ^ k = x ^ k ⋅ (Real.cos α + Real.sin α ⋅ i) ^ k
    := power_product (x : ℂ) (Real.cos α + Real.sin α ⋅ Complex.I) k
  By real_cast_power, β ^ k = r ⋅ (Real.cos θ + Real.sin θ ⋅ i)
    := by rw [this, ← real_cast_power, ‹0 ≤ x ∧ x ^ k = r›.2,
      ‹(Real.cos α + Real.sin α ⋅ Complex.I) ^ k =
        Real.cos θ + Real.sin θ ⋅ Complex.I›]
  Then ∃ β : ℂ, β ^ k = w
    := ⟨β, this.trans ‹0 ≤ r ∧
      r ⋅ (Real.cos θ + Real.sin θ ⋅ Complex.I) = w›.2⟩

Theorem polynomial_large_outside_disk
  Let p ∈ polynomials (F := ℂ) and m ∈ ℕ.
  Suppose p has degree m and 0 < m.
  Then ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖.
Proof
  Choose a : Fin (m + 1) → ℂ such that a (Fin.last m) ≠ 0 ∧
      ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹HasDegree p m›
  Define C = ∑ i : Fin m, ‖a i.castSucc‖
  By absolute_positive, 0 < ‖a (Fin.last m)‖
    := absolute_positive ‹a (Fin.last m) ≠ 0 ∧ ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val›.1
  Define R = max 1 ((‖p 0‖ + C + 1) / ‖a (Fin.last m)‖)
  By le_maximum_left, 1 ≤ R
    := le_maximum_left 1 ((‖p 0‖ + C + 1) / ‖a (Fin.last m)‖)
  We have 0 ≤ R
    := by linarith
  We claim that ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖
    Let z ∈ ℂ
    Suppose R ≤ ‖z‖
    We have 1 ≤ ‖z‖
      := by linarith
    Define u = fun i : Fin m ↦ a i.castSucc ⋅ z ^ i.val
    By sum_fin_last, p z = (∑ i, u i) + a (Fin.last m) ⋅ z ^ m
      := by
        rw [‹a (Fin.last m) ≠ 0 ∧ ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val›.2 z]
        exact sum_fin_last (fun i ↦ a i ⋅ z ^ i.val)
    We claim that ∀ i : Fin m, ‖u i‖ ≤ ‖a i.castSucc‖ ⋅ ‖z‖ ^ (m - 1)
      Let i ∈ Fin m
      By power_monotone, ‖z‖ ^ i.val ≤ ‖z‖ ^ (m - 1)
        := power_monotone ‹1 ≤ ‖z‖› (by omega)
      By absolute_nonnegative, 0 ≤ ‖a i.castSucc‖
        := absolute_nonnegative (a i.castSucc)
      By multiply_le_left, ‖a i.castSucc‖ ⋅ ‖z‖ ^ i.val ≤ ‖a i.castSucc‖ ⋅ ‖z‖ ^ (m - 1)
        := multiply_le_left ‹‖z‖ ^ i.val ≤ ‖z‖ ^ (m - 1)› this
      By absolute_product and absolute_power, ‖u i‖ ≤ ‖a i.castSucc‖ ⋅ ‖z‖ ^ (m - 1)
        := by unfold u; rw [absolute_product, absolute_power]; exact this
    By sum_real_monotone, (∑ i, ‖u i‖) ≤ ∑ i : Fin m, ‖a i.castSucc‖ ⋅ ‖z‖ ^ (m - 1)
      := sum_real_monotone this
    By sum_right_multiply, (∑ i, ‖u i‖) ≤ C ⋅ ‖z‖ ^ (m - 1)
      := by rw [← sum_right_multiply] at this; exact this
    By absolute_sum, ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖
      := absolute_sum u
    We have ‖∑ i, u i‖ ≤ C ⋅ ‖z‖ ^ (m - 1)
      := by linarith
    By absolute_reverse_triangle,
        ‖a (Fin.last m) ⋅ z ^ m‖ - ‖∑ i, u i‖ ≤ ‖a (Fin.last m) ⋅ z ^ m + ∑ i, u i‖
      := absolute_reverse_triangle (a (Fin.last m) ⋅ z ^ m) (∑ i, u i)
    We have a (Fin.last m) ⋅ z ^ m + ∑ i, u i = p z
      := by rw [‹p z = (∑ i, u i) + a (Fin.last m) ⋅ z ^ m›]; ring
    By absolute_product and absolute_power,
        ‖a (Fin.last m)‖ ⋅ ‖z‖ ^ m - ‖∑ i, u i‖ ≤ ‖p z‖, and call this leading_bound
      := by
        rw [← absolute_power, ← absolute_product, ← this]
        exact ‹‖a (Fin.last m) ⋅ z ^ m‖ - ‖∑ i, u i‖ ≤
          ‖a (Fin.last m) ⋅ z ^ m + ∑ i, u i‖›
    We have m = m - 1 + 1
      := by omega
    By power_successor, ‖z‖ ^ m = ‖z‖ ^ (m - 1) ⋅ ‖z‖
      := by rw [← power_successor ‖z‖ (m - 1), ← this]
    By leading_bound, ‖a (Fin.last m)‖ ⋅ (‖z‖ ^ (m - 1) ⋅ ‖z‖) - ‖∑ i, u i‖ ≤ ‖p z‖
      := by rw [← this]; exact leading_bound
    We have ‖z‖ ^ (m - 1) ⋅ (‖a (Fin.last m)‖ ⋅ ‖z‖ - C) ≤ ‖p z‖
      := by nlinarith only [this, ‹‖∑ i, u i‖ ≤ C ⋅ ‖z‖ ^ (m - 1)›]
    By le_maximum_right, (‖p 0‖ + C + 1) / ‖a (Fin.last m)‖ ≤ R
      := le_maximum_right 1 ((‖p 0‖ + C + 1) / ‖a (Fin.last m)‖)
    We have (‖p 0‖ + C + 1) / ‖a (Fin.last m)‖ ≤ ‖z‖
      := by linarith
    By divide_le_iff, ‖p 0‖ + C + 1 ≤ ‖z‖ ⋅ ‖a (Fin.last m)‖
      := (divide_le_iff (‖p 0‖ + C + 1) ‖z‖ ‹0 < ‖a (Fin.last m)‖›).mp this
    By power_monotone, 1 ≤ ‖z‖ ^ (m - 1)
      := power_monotone (n := 0) ‹1 ≤ ‖z‖› (by omega)
    By absolute_nonnegative, 0 ≤ ‖p 0‖
      := absolute_nonnegative (p 0)
    Then ‖p 0‖ < ‖p z‖
      := by nlinarith only [this, ‹1 ≤ ‖z‖ ^ (m - 1)›,
        ‹‖p 0‖ + C + 1 ≤ ‖z‖ ⋅ ‖a (Fin.last m)‖›,
        ‹‖z‖ ^ (m - 1) ⋅ (‖a (Fin.last m)‖ ⋅ ‖z‖ - C) ≤ ‖p z‖›]
  Then ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖
    := ⟨R, ‹0 ≤ R›, this⟩

Theorem polynomial_global_minimum
  Let p ∈ polynomials (F := ℂ).
  Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c).
  Then ∃ ζ : ℂ, ∀ z : ℂ, ‖p ζ‖ ≤ ‖p z‖.
Proof
  Choose m ∈ ℕ such that 0 < m ∧ p has degree m using nonconstant_polynomial_degree
    := nonconstant_polynomial_degree ‹p ∈ polynomials (F := ℂ)› ‹¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)›
  Choose R ∈ ℝ such that 0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖
      using polynomial_large_outside_disk
    := polynomial_large_outside_disk ‹p ∈ polynomials (F := ℂ)› ‹0 < m ∧ HasDegree p m›.2
      ‹0 < m ∧ HasDegree p m›.1
  By polynomial_continuous, Continuous p
    := polynomial_continuous ‹p ∈ polynomials (F := ℂ)›
  By continuous_absolute_complex, Continuous (fun z ↦ ‖p z‖)
    := continuous_absolute_complex this
  Choose ζ ∈ ℂ such that ‖ζ‖ ≤ R ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖p ζ‖ ≤ ‖p z‖
      using closed_disk_minimum
    := closed_disk_minimum this ‹0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖›.1
  By absolute_real, ‖(0 : ℂ)‖ = 0
    := absolute_real (x := 0) (by norm_num)
  We have ‖(0 : ℂ)‖ ≤ R
    := by rw [this]; exact ‹0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖›.1
  We have ‖p ζ‖ ≤ ‖p 0‖
    := ‹‖ζ‖ ≤ R ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖p ζ‖ ≤ ‖p z‖›.2 0 this
  We claim that ∀ z : ℂ, ‖p ζ‖ ≤ ‖p z‖
    Let z ∈ ℂ
    We consider the cases of ‖z‖ ≤ R
    Case ‖z‖ ≤ R
      Then ‖p ζ‖ ≤ ‖p z‖
        := ‹‖ζ‖ ≤ R ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖p ζ‖ ≤ ‖p z‖›.2 z this
    Case ¬ ‖z‖ ≤ R
      We have R ≤ ‖z‖
        := by linarith
      We have ‖p 0‖ < ‖p z‖
        := ‹0 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖p 0‖ < ‖p z‖›.2 z this
      Then ‖p ζ‖ ≤ ‖p z‖
        := by linarith
  Then ∃ ζ : ℂ, ∀ z : ℂ, ‖p ζ‖ ≤ ‖p z‖
    := ⟨ζ, this⟩

Theorem normalized_polynomial_dip
  Let q ∈ polynomials (F := ℂ).
  Suppose q 0 = 1.
  Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, q z = c).
  Then ∃ z : ℂ, ‖q z‖ < 1.
Proof
  Choose m ∈ ℕ such that 0 < m ∧ q has degree m using nonconstant_polynomial_degree
    := nonconstant_polynomial_degree ‹q ∈ polynomials (F := ℂ)› ‹¬ (∃ c : ℂ, ∀ z : ℂ, q z = c)›
  Choose a : Fin (m + 1) → ℂ such that a (Fin.last m) ≠ 0 ∧
      ∀ z : ℂ, q z = ∑ i, a i ⋅ z ^ i.val
    := ‹0 < m ∧ HasDegree q m›.2
  By polynomial_at_zero, a 0 = 1
    := by rw [← polynomial_at_zero a,
      ← ‹a (Fin.last m) ≠ 0 ∧ ∀ z : ℂ, q z = ∑ i, a i ⋅ z ^ i.val›.2 0, ‹q 0 = 1›]
  Define P = fun i : Fin (m + 1) ↦ 0 < i.val ∧ a i ≠ 0
  We have ∃ i : Fin (m + 1), P i
    := ⟨Fin.last m, ‹0 < m ∧ HasDegree q m›.1,
      ‹a (Fin.last m) ≠ 0 ∧ ∀ z : ℂ, q z = ∑ i, a i ⋅ z ^ i.val›.1⟩
  Choose k ∈ Fin (m + 1) such that P k ∧ ∀ i, P i → k ≤ i using least_finite_index
    := least_finite_index this
  We have 0 < k.val ∧ a k ≠ 0
    := this.1
  We claim that ∀ i : Fin (m + 1), 0 < i.val → i.val < k.val → a i = 0
    Let i ∈ Fin (m + 1)
    Suppose 0 < i.val
    Suppose i.val < k.val
    Suppose for a contradiction that a i ≠ 0
    We have P i
      := ⟨‹0 < i.val›, this⟩
    We have k ≤ i
      := ‹P k ∧ ∀ i, P i → k ≤ i›.2 i this
    Because i.val < k.val, ¬ (k ≤ i), a contradiction
      := by omega
  Choose β ∈ ℂ such that β ^ k.val = -1 / a k using complex_nth_root
    := complex_nth_root (-1 / a k) ‹0 < k.val ∧ a k ≠ 0›.1
  By multiply_quotient_cancel, a k ⋅ β ^ k.val = -1
    := by rw [‹β ^ k.val = -1 / a k›]; exact multiply_quotient_cancel (-1) ‹0 < k.val ∧ a k ≠ 0›.2
  Define b = fun i : Fin (m + 1) ↦ if k.val < i.val then a i ⋅ β ^ i.val else 0
  Define C = ∑ i, ‖b i‖
  We claim that ∀ i : Fin (m + 1), 0 ≤ ‖b i‖
    Let i ∈ Fin (m + 1)
    By absolute_nonnegative, 0 ≤ ‖b i‖
      := absolute_nonnegative (b i)
  By sum_real_monotone, (∑ _i : Fin (m + 1), 0) ≤ C
    := sum_real_monotone this
  By sum_zero, 0 ≤ C
    := by rw [sum_zero] at this; exact this
  Define c = C + 2
  We have 1 < c
    := by unfold c; linarith
  We claim that ∀ t : ℝ, 0 < t → t < 1 →
      ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ c
    Let t ∈ ℝ
    Suppose 0 < t
    Suppose t < 1
    Define u = fun i : Fin (m + 1) ↦ if k.val < i.val then a i ⋅ (t ⋅ β) ^ i.val else 0
    We claim that ∀ i : Fin (m + 1), 0 < i.val → i.val < k.val →
        a i ⋅ (t ⋅ β) ^ i.val = 0
      Let i ∈ Fin (m + 1)
      Suppose 0 < i.val
      Suppose i.val < k.val
      We have a i = 0
        := ‹∀ i : Fin (m + 1), 0 < i.val → i.val < k.val → a i = 0› i
          ‹0 < i.val› ‹i.val < k.val›
      Then a i ⋅ (t ⋅ β) ^ i.val = 0
        := by rw [this]; ring
    By sum_leading_tail, q (t ⋅ β) =
        a 0 ⋅ (t ⋅ β) ^ (0 : Fin (m + 1)).val +
          a k ⋅ (t ⋅ β) ^ k.val + ∑ i, u i
      := by
        rw [‹a (Fin.last m) ≠ 0 ∧ ∀ z : ℂ, q z = ∑ i, a i ⋅ z ^ i.val›.2 (t ⋅ β)]
        exact sum_leading_tail (f := fun i ↦ a i ⋅ (t ⋅ β) ^ i.val)
          ‹0 < k.val ∧ a k ≠ 0›.1 this
    We have a 0 ⋅ (t ⋅ β) ^ (0 : Fin (m + 1)).val = 1
      := by rw [‹a 0 = 1›]; simp only [Fin.val_zero]; ring
    By power_product, a k ⋅ (t ⋅ β) ^ k.val =
        t ^ k.val ⋅ (a k ⋅ β ^ k.val)
      := by rw [power_product]; ring
    We have a k ⋅ (t ⋅ β) ^ k.val = -t ^ k.val
      := by rw [this, ‹a k ⋅ β ^ k.val = -1›]; ring
    We have q (t ⋅ β) = 1 - t ^ k.val + ∑ i, u i
      := by rw [‹q (t ⋅ β) =
        a 0 ⋅ (t ⋅ β) ^ (0 : Fin (m + 1)).val +
          a k ⋅ (t ⋅ β) ^ k.val + ∑ i, u i›,
        ‹a 0 ⋅ (t ⋅ β) ^ (0 : Fin (m + 1)).val = 1›, this]; ring
    We claim that ∀ i : Fin (m + 1), ‖u i‖ ≤ t ^ (k.val + 1) ⋅ ‖b i‖
      Let i ∈ Fin (m + 1)
      We consider the cases of k.val < i.val
      Case k.val < i.val
        We have u i = a i ⋅ (t ⋅ β) ^ i.val
          := ite_eq_left this
        We have b i = a i ⋅ β ^ i.val
          := ite_eq_left ‹k.val < i.val›
        By power_product, u i = t ^ i.val ⋅ b i
          := by rw [‹u i = a i ⋅ (t ⋅ β) ^ i.val›, this, power_product]; ring
        By absolute_real, ‖(t : ℂ)‖ = t
          := absolute_real (by linarith)
        By absolute_product and absolute_power, ‖u i‖ = t ^ i.val ⋅ ‖b i‖
          := by rw [‹u i = t ^ i.val ⋅ b i›, absolute_product, absolute_power, this]
        By power_decreasing, t ^ i.val ≤ t ^ (k.val + 1)
          := power_decreasing (by linarith) (by linarith) (by omega)
        By absolute_nonnegative, 0 ≤ ‖b i‖
          := absolute_nonnegative (b i)
        By multiply_le_right, t ^ i.val ⋅ ‖b i‖ ≤ t ^ (k.val + 1) ⋅ ‖b i‖
          := multiply_le_right ‹t ^ i.val ≤ t ^ (k.val + 1)› this
        Then ‖u i‖ ≤ t ^ (k.val + 1) ⋅ ‖b i‖
          := by rw [‹‖u i‖ = t ^ i.val ⋅ ‖b i‖›]; exact this
      Case ¬ k.val < i.val
        We have u i = 0
          := ite_eq_right this
        We have b i = 0
          := ite_eq_right ‹¬ k.val < i.val›
        By absolute_real, ‖(0 : ℂ)‖ = 0
          := absolute_real (x := 0) (by norm_num)
        Then ‖u i‖ ≤ t ^ (k.val + 1) ⋅ ‖b i‖
          := by rw [‹u i = 0›, ‹b i = 0›, this]; nlinarith
    By sum_real_monotone, (∑ i, ‖u i‖) ≤ ∑ i, t ^ (k.val + 1) ⋅ ‖b i‖
      := sum_real_monotone this
    By Arta.Almanac.FiniteSums.mul_sum, (∑ i, ‖u i‖) ≤ t ^ (k.val + 1) ⋅ C
      := by rw [← Arta.Almanac.FiniteSums.mul_sum] at this; exact this
    By absolute_sum, ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖
      := absolute_sum u
    We have ‖∑ i, u i‖ ≤ t ^ (k.val + 1) ⋅ C
      := by linarith
    By power_decreasing, t ^ k.val ≤ 1
      := power_decreasing (m := 0) (n := k.val) (by linarith) (by linarith) (by omega)
    We have 0 ≤ 1 - t ^ k.val
      := by linarith only [this]
    By real_cast_subtract, real_cast_power and real_cast_one,
        (1 : ℂ) - t ^ k.val = (1 - t ^ k.val : ℝ)
      := by rw [real_cast_subtract, real_cast_power, real_cast_one]
    By absolute_real, ‖(1 : ℂ) - t ^ k.val‖ = 1 - t ^ k.val
      := by rw [this]; exact absolute_real ‹0 ≤ 1 - t ^ k.val›
    By absolute_triangle, ‖q (t ⋅ β)‖ ≤ ‖(1 : ℂ) - t ^ k.val‖ + ‖∑ i, u i‖
      := by
        rw [‹q (t ⋅ β) = 1 - t ^ k.val + ∑ i, u i›]
        exact absolute_triangle (1 - t ^ k.val) (∑ i, u i)
    We have ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + ‖∑ i, u i‖
      := by rw [← ‹‖(1 : ℂ) - t ^ k.val‖ = 1 - t ^ k.val›]; exact this
    We have ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ C
      := by linarith only [this, ‹‖∑ i, u i‖ ≤ t ^ (k.val + 1) ⋅ C›]
    By power_nonnegative, 0 ≤ t ^ (k.val + 1)
      := power_nonnegative (k.val + 1) (by linarith)
    Then ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ c
      := by unfold c; linarith only [this,
        ‹‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ C›]
  Define t = 1 / (2 ⋅ c)
  We have 2 ⋅ c ≠ 0
    := by linarith only [‹1 < c›]
  By quotient_multiply_cancel, t ⋅ (2 ⋅ c) = 1
    := quotient_multiply_cancel 1 ‹2 ⋅ c ≠ 0›
  We have 0 < t
    := by nlinarith
  We have t < 1
    := by nlinarith
  We have t ⋅ c = 1 / 2
    := by nlinarith
  We have ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ c
    := ‹∀ t : ℝ, 0 < t → t < 1 →
      ‖q (t ⋅ β)‖ ≤ 1 - t ^ k.val + t ^ (k.val + 1) ⋅ c› t ‹0 < t› ‹t < 1›
  By positive_power, 0 < t ^ k.val
    := positive_power k.val ‹0 < t›
  By power_successor, t ^ (k.val + 1) ⋅ c = t ^ k.val ⋅ (t ⋅ c)
    := by rw [power_successor]; ring
  We have t ^ (k.val + 1) ⋅ c = t ^ k.val / 2
    := by rw [this, ‹t ⋅ c = 1 / 2›]; ring
  We have ‖q (t ⋅ β)‖ < 1
    := by nlinarith
  Then ∃ z : ℂ, ‖q z‖ < 1
    := ⟨t ⋅ β, this⟩

Theorem 4.12 fta (fundamental theorem of algebra, first version)
  Let p ∈ polynomials (F := ℂ).
  Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c).
  Then ∃ z : ℂ, p z = 0.
Proof
  Choose ζ ∈ ℂ such that ∀ z : ℂ, ‖p ζ‖ ≤ ‖p z‖ using polynomial_global_minimum
    := polynomial_global_minimum ‹p ∈ polynomials (F := ℂ)› ‹¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)›
  We claim that p ζ = 0
    Suppose for a contradiction that p ζ ≠ 0
    Define q = fun z : ℂ ↦ p (z + ζ) / p ζ
    By polynomial_identity, (fun z : ℂ ↦ z) ∈ polynomials (F := ℂ)
      := polynomial_identity
    By polynomial_constant, (fun _ : ℂ ↦ ζ) ∈ polynomials (F := ℂ)
      := polynomial_constant ζ
    Define h = fun z : ℂ ↦ z + ζ
    By polynomial_add, h ∈ polynomials (F := ℂ)
      := polynomial_add ‹(fun z : ℂ ↦ z) ∈ polynomials (F := ℂ)› ‹(fun _ : ℂ ↦ ζ) ∈ polynomials (F := ℂ)›
    By polynomial_compose, (fun z ↦ p (h z)) ∈ polynomials (F := ℂ)
      := polynomial_compose ‹p ∈ polynomials (F := ℂ)› this
    Define r = fun z : ℂ ↦ (p ζ)⁻¹ ⋅ p (h z)
    By polynomial_scalar_mul, r ∈ polynomials (F := ℂ)
      := polynomial_scalar_mul this (p ζ)⁻¹
    We claim that ∀ z : ℂ, q z = r z
      Let z ∈ ℂ
      Then q z = r z
        := by unfold q r h; ring
    We have q = r
      := funext this
    We have q ∈ polynomials (F := ℂ)
      := by rw [this]; exact ‹r ∈ polynomials (F := ℂ)›
    We have 0 + ζ = ζ
      := by ring
    We have q 0 = p ζ / p ζ
      := by unfold q; rw [this]
    By quotient_self, q 0 = 1
      := by rw [this, quotient_self ‹p ζ ≠ 0›]
    We claim that ¬ (∃ c : ℂ, ∀ z : ℂ, q z = c)
      Suppose ∃ c : ℂ, ∀ z : ℂ, q z = c
      Choose d ∈ ℂ such that ∀ z : ℂ, q z = d
        := this
      We claim that ∀ z : ℂ, p z = d ⋅ p ζ
        Let z ∈ ℂ
        We have q (z - ζ) = d
          := ‹∀ z : ℂ, q z = d› (z - ζ)
        We have (z - ζ) + ζ = z
          := by ring
        We have p z / p ζ = d
          := by rw [← this]; exact ‹q (z - ζ) = d›
        By quotient_equation, p z = d ⋅ p ζ
          := (quotient_equation (p z) d ‹p ζ ≠ 0›).mp this
      We have ∃ c : ℂ, ∀ z : ℂ, p z = c
        := ⟨d ⋅ p ζ, this⟩
      This is a contradiction
    By absolute_positive, 0 < ‖p ζ‖
      := absolute_positive ‹p ζ ≠ 0›
    We claim that ∀ z : ℂ, 1 ≤ ‖q z‖
      Let z ∈ ℂ
      We have ‖p ζ‖ ≤ ‖p (z + ζ)‖
        := ‹∀ z : ℂ, ‖p ζ‖ ≤ ‖p z‖› (z + ζ)
      By le_divide_iff, 1 ≤ ‖p (z + ζ)‖ / ‖p ζ‖
        := (le_divide_iff 1 ‖p (z + ζ)‖ ‹0 < ‖p ζ‖›).mpr (by linarith)
      By absolute_quotient, ‖q z‖ = ‖p (z + ζ)‖ / ‖p ζ‖
        := absolute_quotient (p (z + ζ)) ‹p ζ ≠ 0›
      Then 1 ≤ ‖q z‖
        := by rw [this]; exact ‹1 ≤ ‖p (z + ζ)‖ / ‖p ζ‖›
    Choose z ∈ ℂ such that ‖q z‖ < 1 using normalized_polynomial_dip
      := normalized_polynomial_dip ‹q ∈ polynomials (F := ℂ)› ‹q 0 = 1›
        ‹¬ (∃ c : ℂ, ∀ z : ℂ, q z = c)›
    We have 1 ≤ ‖q z‖
      := ‹∀ z : ℂ, 1 ≤ ‖q z‖› z
    This is a contradiction
  Then ∃ z : ℂ, p z = 0, as desired
    := ⟨ζ, this⟩

Theorem factorization_scalar_unique
  Let c, c' ∈ F and l, l' : List F.
  Suppose c ≠ 0 and c' ≠ 0.
  Suppose ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod =
    c' ⋅ (l'.map (fun α ↦ z - α)).prod.
  Then c' = c.
Proof
  Choose a : Fin (l.length + 1) → F such that a (Fin.last l.length) = c ∧
      ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      using factor_list_coefficients
    := factor_list_coefficients l c
  Choose b : Fin (l'.length + 1) → F such that b (Fin.last l'.length) = c' ∧
      ∀ z : F, c' ⋅ (l'.map (fun α ↦ z - α)).prod = ∑ i, b i ⋅ z ^ i.val
      using factor_list_coefficients
    := factor_list_coefficients l' c'
  We claim that ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val
    Let z ∈ F
    Then (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val
      := by
        rw [← ‹a (Fin.last l.length) = c ∧
          ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.2 z,
          ‹∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = c' ⋅ (l'.map (fun α ↦ z - α)).prod› z]
        exact ‹b (Fin.last l'.length) = c' ∧
          ∀ z : F, c' ⋅ (l'.map (fun α ↦ z - α)).prod = ∑ i, b i ⋅ z ^ i.val›.2 z
  By polynomial_coefficients_determined,
      (∀ i : Fin (l.length + 1), l'.length < i.val → a i = 0) ∧
      (∀ j : Fin (l'.length + 1), l.length < j.val → b j = 0) ∧
      (∀ i : Fin (l.length + 1), ∀ j : Fin (l'.length + 1), i.val = j.val → a i = b j)
    := polynomial_coefficients_determined this
  We claim that ¬ l'.length < l.length
    Suppose l'.length < l.length
    We have a (Fin.last l.length) = 0
      := ‹(∀ i : Fin (l.length + 1), l'.length < i.val → a i = 0) ∧
        (∀ j : Fin (l'.length + 1), l.length < j.val → b j = 0) ∧
        (∀ i : Fin (l.length + 1), ∀ j : Fin (l'.length + 1), i.val = j.val → a i = b j)›.1
        (Fin.last l.length) this
    We have c = 0
      := ‹a (Fin.last l.length) = c ∧
        ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.1.symm.trans this
    This is a contradiction
  We claim that ¬ l.length < l'.length
    Suppose l.length < l'.length
    We have b (Fin.last l'.length) = 0
      := ‹(∀ i : Fin (l.length + 1), l'.length < i.val → a i = 0) ∧
        (∀ j : Fin (l'.length + 1), l.length < j.val → b j = 0) ∧
        (∀ i : Fin (l.length + 1), ∀ j : Fin (l'.length + 1), i.val = j.val → a i = b j)›.2.1
        (Fin.last l'.length) this
    We have c' = 0
      := ‹b (Fin.last l'.length) = c' ∧
        ∀ z : F, c' ⋅ (l'.map (fun α ↦ z - α)).prod = ∑ i, b i ⋅ z ^ i.val›.1.symm.trans this
    This is a contradiction
  We have l.length = l'.length
    := by omega
  We have a (Fin.last l.length) = b (Fin.last l'.length)
    := ‹(∀ i : Fin (l.length + 1), l'.length < i.val → a i = 0) ∧
      (∀ j : Fin (l'.length + 1), l.length < j.val → b j = 0) ∧
      (∀ i : Fin (l.length + 1), ∀ j : Fin (l'.length + 1), i.val = j.val → a i = b j)›.2.2
      (Fin.last l.length) (Fin.last l'.length) this
  Then c' = c
    := by rw [← ‹b (Fin.last l'.length) = c' ∧
      ∀ z : F, c' ⋅ (l'.map (fun α ↦ z - α)).prod = ∑ i, b i ⋅ z ^ i.val›.1, ← this,
      ‹a (Fin.last l.length) = c ∧
        ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.1]

Theorem linear_factors_unique
  Let l : List F.
  Then ∀ l' : List F, (∀ z : F, (l.map (fun α ↦ z - α)).prod =
    (l'.map (fun α ↦ z - α)).prod) → l'.Perm l.
Proof
  We use induction on l
  Case nil
    Let l' ∈ List F
    Suppose ∀ z : F, (([]).map (fun α ↦ z - α)).prod =
      (l'.map (fun α ↦ z - α)).prod
    By list_cases, l' = [] ∨ ∃ α : F, ∃ r : List F, l' = α :: r
      := list_cases l'
    We consider the cases (l' = []) and (∃ α : F, ∃ r : List F, l' = α :: r)
      := this
    Case l' = []
      We have l'.Perm []
        := by rw [this]
    Case ∃ α : F, ∃ r : List F, l' = α :: r
      Choose α ∈ F such that ∃ r : List F, l' = α :: r
        := this
      Choose r ∈ List F such that l' = α :: r
        := this
      We have (([]).map (fun τ ↦ α - τ)).prod = (l'.map (fun τ ↦ α - τ)).prod
        := ‹∀ z : F, (([]).map (fun α ↦ z - α)).prod =
          (l'.map (fun α ↦ z - α)).prod› α
      By list_map_nil and list_product_nil, 1 = (l'.map (fun τ ↦ α - τ)).prod
        := by rw [list_map_nil, list_product_nil] at this; exact this
      By list_map_cons and list_product_cons, (l'.map (fun τ ↦ α - τ)).prod = 0
        := by rw [‹l' = α :: r›, list_map_cons, list_product_cons]; ring
      We have (1 : F) = 0
        := ‹1 = (l'.map (fun τ ↦ α - τ)).prod›.trans this
      But (1 : F) ≠ 0, a contradiction
        := by norm_num
  Case cons α l
    Let l' ∈ List F
    Suppose ∀ z : F, ((α :: l).map (fun τ ↦ z - τ)).prod =
      (l'.map (fun τ ↦ z - τ)).prod
    By list_map_cons and list_product_cons, ((α :: l).map (fun τ ↦ α - τ)).prod = 0
      := by rw [list_map_cons, list_product_cons]; ring
    We have (l'.map (fun τ ↦ α - τ)).prod = 0
      := by
        rw [← ‹∀ z : F, ((α :: l).map (fun τ ↦ z - τ)).prod =
          (l'.map (fun τ ↦ z - τ)).prod› α]
        exact this
    By list_product_zero, 0 ∈ l'.map (fun τ ↦ α - τ)
      := (list_product_zero (l'.map (fun τ ↦ α - τ))).mp this
    By list_map_member, ∃ τ ∈ l', α - τ = 0
      := (list_map_member (fun τ ↦ α - τ) l' 0).mp this
    Choose τ ∈ l' such that α - τ = 0
      := this
    By difference_zero, α = τ
      := (difference_zero α τ).mp this.2
    We have α ∈ l'
      := by rw [this]; exact ‹τ ∈ l' ∧ α - τ = 0›.1
    Choose r ∈ List F such that l'.Perm (α :: r) using list_member_cons_permutation
      := list_member_cons_permutation this
    Define f = fun z : F ↦ (l.map (fun τ ↦ z - τ)).prod
    Define g = fun z : F ↦ (r.map (fun τ ↦ z - τ)).prod
    By linear_factors_polynomial, f ∈ polynomials
      := linear_factors_polynomial l
    By linear_factors_polynomial, g ∈ polynomials
      := linear_factors_polynomial r
    We claim that ∀ z : F, z ≠ α → f z = g z
      Let z ∈ F
      Suppose z ≠ α
      By list_permutation_map, (l'.map (fun τ ↦ z - τ)).Perm ((α :: r).map (fun τ ↦ z - τ))
        := list_permutation_map (fun τ ↦ z - τ) ‹l'.Perm (α :: r)›
      By list_product_permutation, (l'.map (fun τ ↦ z - τ)).prod =
          ((α :: r).map (fun τ ↦ z - τ)).prod
        := list_product_permutation this
      We have ((α :: l).map (fun τ ↦ z - τ)).prod = ((α :: r).map (fun τ ↦ z - τ)).prod
        := by
          rw [‹∀ z : F, ((α :: l).map (fun τ ↦ z - τ)).prod =
            (l'.map (fun τ ↦ z - τ)).prod› z]
          exact this
      By list_map_cons and list_product_cons, (z - α) ⋅ f z = (z - α) ⋅ g z
        := by rw [list_map_cons, list_map_cons, list_product_cons, list_product_cons] at this; exact this
      We claim that z - α ≠ 0
        Suppose z - α = 0
        By difference_zero, z = α
          := (difference_zero z α).mp this
        This is a contradiction
      By nonzero_product_cancel, f z = g z
        := nonzero_product_cancel this ‹(z - α) ⋅ f z = (z - α) ⋅ g z›
    By polynomial_equal_away, f = g
      := polynomial_equal_away ‹f ∈ polynomials› ‹g ∈ polynomials› this
    We have ∀ z : F, (l.map (fun τ ↦ z - τ)).prod = (r.map (fun τ ↦ z - τ)).prod
      := congrFun this
    By the induction hypothesis, r.Perm l
      := ih r this
    By list_permutation_cons, (α :: r).Perm (α :: l)
      := list_permutation_cons α this
    By list_permutation_transitive, l'.Perm (α :: l)
      := list_permutation_transitive ‹l'.Perm (α :: r)› this

Theorem polynomial_factorization_exists
  Let m ∈ ℕ.
  Then ∀ p ∈ polynomials (F := ℂ), p has degree m →
    ∃ c : ℂ, ∃ l : List ℂ, c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod.
Proof
  We use strong induction on m
  Let p ∈ polynomials (F := ℂ)
  Suppose p has degree m
  We consider the cases of m = 0
  Case m = 0
    We have p has degree 0
      := by rw [← this]; exact ‹HasDegree p m›
    Choose a : Fin 1 → ℂ such that a (Fin.last 0) ≠ 0 ∧
        ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    We claim that ∀ z : ℂ, p z = a 0 ⋅ (([]).map (fun α ↦ z - α)).prod
      Let z ∈ ℂ
      By sum_one, list_map_nil and list_product_nil,
          p z = a 0 ⋅ (([]).map (fun α ↦ z - α)).prod
        := by rw [‹a (Fin.last 0) ≠ 0 ∧ ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val›.2 z,
          sum_one, list_map_nil, list_product_nil]; simp only [Fin.val_zero]; ring
    Define empty = ([] : List ℂ)
    Then ∃ c : ℂ, ∃ l : List ℂ, c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod
      := ⟨a 0, empty, ‹a (Fin.last 0) ≠ 0 ∧ ∀ z : ℂ, p z = ∑ i, a i ⋅ z ^ i.val›.1, this⟩
  Case m ≠ 0
    We have 0 < m
      := by omega
    By positive_degree_nonconstant, ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)
      := positive_degree_nonconstant ‹HasDegree p m› this
    Choose α ∈ ℂ such that p α = 0 using 4.12
      := fta ‹p ∈ polynomials (F := ℂ)› this
    Choose q ∈ polynomials (F := ℂ) such that
        q has degree (m - 1) ∧ ∀ z : ℂ, p z = (z - α) ⋅ q z using 4.6
      := (zero_iff_factor (p := p) (a := α) ‹0 < m› ‹p ∈ polynomials (F := ℂ)›
        ‹HasDegree p m›).mp this
    We have q ∈ polynomials (F := ℂ)
      := this.1
    We have q has degree (m - 1)
      := ‹q ∈ polynomials (F := ℂ) ∧ HasDegree q (m - 1) ∧ ∀ z : ℂ, p z = (z - α) ⋅ q z›.2.1
    By the induction hypothesis, ∃ c : ℂ, ∃ l : List ℂ, c ≠ 0 ∧
        ∀ z : ℂ, q z = c ⋅ (l.map (fun τ ↦ z - τ)).prod
      := ih (m - 1) (by omega) q ‹q ∈ polynomials (F := ℂ)› this
    Choose c ∈ ℂ such that ∃ l : List ℂ, c ≠ 0 ∧
        ∀ z : ℂ, q z = c ⋅ (l.map (fun τ ↦ z - τ)).prod
      := this
    Choose l ∈ List ℂ such that c ≠ 0 ∧ ∀ z : ℂ, q z = c ⋅ (l.map (fun τ ↦ z - τ)).prod
      := this
    We claim that ∀ z : ℂ, p z = c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod
      Let z ∈ ℂ
      By list_map_cons and list_product_cons, p z = c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod
        := by rw [‹q ∈ polynomials (F := ℂ) ∧ HasDegree q (m - 1) ∧ ∀ z : ℂ, p z = (z - α) ⋅ q z›.2.2 z,
          ‹c ≠ 0 ∧ ∀ z : ℂ, q z = c ⋅ (l.map (fun τ ↦ z - τ)).prod›.2 z,
          list_map_cons, list_product_cons]; ring
    Then ∃ c : ℂ, ∃ l : List ℂ, c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod
      := ⟨c, α :: l, ‹c ≠ 0 ∧ ∀ z : ℂ, q z = c ⋅ (l.map (fun τ ↦ z - τ)).prod›.1, this⟩

Theorem 4.13 fta2 (fundamental theorem of algebra, second version)
  Let p ∈ polynomials (F := ℂ).
  Suppose ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c).
  Then ∃ c : ℂ, ∃ l : List ℂ,
    (∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod) ∧
    ∀ c' : ℂ, ∀ l' : List ℂ,
      (∀ z : ℂ, p z = c' ⋅ (l'.map (fun a ↦ z - a)).prod) → c' = c ∧ l'.Perm l.
Proof
  Choose m ∈ ℕ such that 0 < m ∧ p has degree m using nonconstant_polynomial_degree
    := nonconstant_polynomial_degree ‹p ∈ polynomials (F := ℂ)› ‹¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)›
  Choose c ∈ ℂ such that ∃ l : List ℂ, c ≠ 0 ∧
      ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod using polynomial_factorization_exists
    := polynomial_factorization_exists m p ‹p ∈ polynomials (F := ℂ)› ‹0 < m ∧ HasDegree p m›.2
  Choose l ∈ List ℂ such that c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod
    := this
  We claim that ∀ c' : ℂ, ∀ l' : List ℂ,
      (∀ z : ℂ, p z = c' ⋅ (l'.map (fun α ↦ z - α)).prod) → c' = c ∧ l'.Perm l
    Let c' ∈ ℂ
    Let l' ∈ List ℂ
    Suppose ∀ z : ℂ, p z = c' ⋅ (l'.map (fun α ↦ z - α)).prod
    By factorization_scalar_nonzero, c' ≠ 0
      := factorization_scalar_nonzero ‹¬ (∃ d : ℂ, ∀ z : ℂ, p z = d)›
        ‹∀ z : ℂ, p z = c' ⋅ (l'.map (fun α ↦ z - α)).prod›
    We claim that ∀ z : ℂ, c ⋅ (l.map (fun α ↦ z - α)).prod =
        c' ⋅ (l'.map (fun α ↦ z - α)).prod
      Let z ∈ ℂ
      Then c ⋅ (l.map (fun α ↦ z - α)).prod = c' ⋅ (l'.map (fun α ↦ z - α)).prod
        := by
          rw [← ‹c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod›.2 z]
          exact ‹∀ z : ℂ, p z = c' ⋅ (l'.map (fun α ↦ z - α)).prod› z
    By factorization_scalar_unique, c' = c
      := factorization_scalar_unique ‹c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod›.1
        ‹c' ≠ 0› this
    We claim that ∀ z : ℂ, (l.map (fun α ↦ z - α)).prod = (l'.map (fun α ↦ z - α)).prod
      Let z ∈ ℂ
      We have c ⋅ (l.map (fun α ↦ z - α)).prod = c' ⋅ (l'.map (fun α ↦ z - α)).prod
        := ‹∀ z : ℂ, c ⋅ (l.map (fun α ↦ z - α)).prod =
          c' ⋅ (l'.map (fun α ↦ z - α)).prod› z
      We have c ⋅ (l.map (fun α ↦ z - α)).prod = c ⋅ (l'.map (fun α ↦ z - α)).prod
        := by rw [‹c' = c›] at this; exact this
      By nonzero_product_cancel, (l.map (fun α ↦ z - α)).prod = (l'.map (fun α ↦ z - α)).prod
        := nonzero_product_cancel
          ‹c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod›.1 this
    By linear_factors_unique, l'.Perm l
      := linear_factors_unique l l' this
    Then c' = c ∧ l'.Perm l
      := ⟨‹c' = c›, this⟩
  Then ∃ c : ℂ, ∃ l : List ℂ,
      (∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod) ∧
      ∀ c' : ℂ, ∀ l' : List ℂ,
        (∀ z : ℂ, p z = c' ⋅ (l'.map (fun α ↦ z - α)).prod) → c' = c ∧ l'.Perm l, as desired
    := ⟨c, l, ‹c ≠ 0 ∧ ∀ z : ℂ, p z = c ⋅ (l.map (fun α ↦ z - α)).prod›.2, this⟩

Theorem 4.14 conj_zero (polynomials with real coefficients have nonreal zeros in pairs)
  Let p ∈ polynomials (F := ℂ).
  Suppose ∃ m : ℕ, ∃ a : Fin (m + 1) → ℝ,
    ∀ z : ℂ, p z = ∑ k, a k ⋅ z ^ k.val.
  Let a ∈ ℂ.
  Suppose p a = 0.
  Then p (conjugate a) = 0.
Proof
  Choose m ∈ ℕ such that ∃ r : Fin (m + 1) → ℝ,
      ∀ z : ℂ, p z = ∑ k, r k ⋅ z ^ k.val
    := ‹∃ m : ℕ, ∃ a : Fin (m + 1) → ℝ, ∀ z : ℂ, p z = ∑ k, a k ⋅ z ^ k.val›
  Choose r ∈ Fin (m + 1) → ℝ such that ∀ z : ℂ, p z = ∑ k, r k ⋅ z ^ k.val
    := ‹∃ r : Fin (m + 1) → ℝ, ∀ z : ℂ, p z = ∑ k, r k ⋅ z ^ k.val›
  Then ∑ k, r k ⋅ a ^ k.val = 0
    := by rw [← ‹∀ z : ℂ, p z = ∑ k, r k ⋅ z ^ k.val› a]; exact ‹p a = 0›
  We have conjugate (∑ k, r k ⋅ a ^ k.val) = conjugate 0
    := congrArg conjugate this
  We claim that for all x ∈ ℝ, conjugate x = x
    Let x ∈ ℝ
    By real_part_real, imaginary_part_real and real_cast_zero, conjugate x = x
      := by simp only [conjugate, Re, Im, real_part_real, imaginary_part_real, real_cast_zero]; ring
  We have conjugate 0 = 0 using real_cast_zero
    := by rw [← real_cast_zero, this 0]
  We have conjugate 1 = 1 using real_cast_one
    := by rw [← real_cast_one, ‹∀ x : ℝ, conjugate x = x› 1]
  We claim that for all k ∈ Fin (m + 1),
      conjugate (r k ⋅ a ^ k.val) = r k ⋅ conjugate a ^ k.val
    Let k ∈ Fin (m + 1)
    By 4.4 and power_map, conjugate (a ^ k.val) = conjugate a ^ k.val
      := power_map (f := conjugate) ‹conjugate 1 = 1›
        (fun u v ↦ (complex_properties u v).2.2.2.1.2) a k.val
    By 4.4, conjugate (r k ⋅ a ^ k.val) = r k ⋅ conjugate a ^ k.val
      := by rw [(complex_properties (r k) (a ^ k.val)).2.2.2.1.2,
        ‹∀ x : ℝ, conjugate x = x› (r k), this]
  We have conjugate (∑ k, r k ⋅ a ^ k.val) =
      ∑ k, conjugate (r k ⋅ a ^ k.val) using 4.4 and sum_map
    := sum_map (S := Finset.univ) (f := conjugate)
      (g := fun k ↦ r k ⋅ a ^ k.val) ‹conjugate 0 = 0›
      (fun u v ↦ (complex_properties u v).2.2.2.1.1)
  Hence ∑ k, r k ⋅ conjugate a ^ k.val = 0 using sum_equal
    := by rw [← sum_equal (S := Finset.univ)
      (f := fun k ↦ conjugate (r k ⋅ a ^ k.val))
      (g := fun k ↦ r k ⋅ conjugate a ^ k.val)
      (fun k _ ↦ ‹∀ k : Fin (m + 1),
        conjugate (r k ⋅ a ^ k.val) = r k ⋅ conjugate a ^ k.val› k),
      ← this, ‹conjugate (∑ k, r k ⋅ a ^ k.val) = conjugate 0›,
      ‹conjugate 0 = 0›]
  Thus p (conjugate a) = 0, as desired
    := by rw [‹∀ z : ℂ, p z = ∑ k, r k ⋅ z ^ k.val› (conjugate a)]; exact this

Theorem 4.15 quadratic_factorization (factorization of a quadratic polynomial)
  Let b, c ∈ ℝ.
  Then (∃ a₁ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)) ↔ b ^ 2 ≥ 4 ⋅ c.
Proof
  We claim that for all x ∈ ℝ, x ^ 2 + b ⋅ x + c = (x + b / 2) ^ 2 + (c - b ^ 2 / 4)
    Let x ∈ ℝ
    Then x ^ 2 + b ⋅ x + c = (x + b / 2) ^ 2 + (c - b ^ 2 / 4)
      := by ring
  We claim that b ^ 2 < 4 ⋅ c →
      ¬ ∃ a₁ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)
    Suppose b ^ 2 < 4 ⋅ c
    We claim that for all x ∈ ℝ, (x + b / 2) ^ 2 + (c - b ^ 2 / 4) > 0
      Let x ∈ ℝ
      We have 0 ≤ (x + b / 2) ^ 2 using real_square_nonnegative
        := real_square_nonnegative (x + b / 2)
      Then (x + b / 2) ^ 2 + (c - b ^ 2 / 4) > 0
        := by linarith
    We claim that for all x ∈ ℝ, x ^ 2 + b ⋅ x + c ≠ 0
      Let x ∈ ℝ
      We have (x + b / 2) ^ 2 + (c - b ^ 2 / 4) > 0
        := ‹∀ x : ℝ, (x + b / 2) ^ 2 + (c - b ^ 2 / 4) > 0› x
      We have x ^ 2 + b ⋅ x + c > 0
        := by rw [‹∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x + b / 2) ^ 2 + (c - b ^ 2 / 4)› x]; exact this
      Hence x ^ 2 + b ⋅ x + c ≠ 0 using positive_nonzero
        := positive_nonzero this
    Suppose not
    Choose a₁ ∈ ℝ such that ∃ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)
      := ‹∃ a₁ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)›
    Choose a₂ ∈ ℝ such that ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)
      := ‹∃ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)›
    We have a₁ ^ 2 + b ⋅ a₁ + c = 0
      := by rw [‹∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)› a₁]; ring
    This is a contradiction
  First suppose ∃ a₁ a₂ : ℝ, ∀ x : ℝ, x ^ 2 + b ⋅ x + c = (x - a₁) ⋅ (x - a₂)
    Suppose not
    We have b ^ 2 < 4 ⋅ c
      := by linarith
    This is a contradiction
  Conversely, suppose b ^ 2 ≥ 4 ⋅ c
    We have 0 ≤ b ^ 2 / 4 - c
      := by linarith
    Choose d ∈ ℝ such that d ^ 2 = b ^ 2 / 4 - c using square_root_squared
      := ⟨√(b ^ 2 / 4 - c), square_root_squared this⟩
    We claim that for all x ∈ ℝ,
        x ^ 2 + b ⋅ x + c = (x + b / 2 + d) ⋅ (x + b / 2 - d)
      Let x ∈ ℝ
      Then x ^ 2 + b ⋅ x + c = (x + b / 2) ^ 2 - d ^ 2
                              := by rw [‹∀ x : ℝ, x ^ 2 + b ⋅ x + c =
                                (x + b / 2) ^ 2 + (c - b ^ 2 / 4)› x, ‹d ^ 2 = b ^ 2 / 4 - c›]; ring
                             = (x + b / 2 + d) ⋅ (x + b / 2 - d)
                               := by ring
    Take -(b / 2) - d, -(b / 2) + d
    Let x ∈ ℝ
    Then x ^ 2 + b ⋅ x + c = (x - (-(b / 2) - d)) ⋅ (x - (-(b / 2) + d)), as desired
      := by rw [this x]; ring

Theorem conjugate_parts
  Let z ∈ ℂ.
  Then (conjugate z).re = z.re ∧ (conjugate z).im = -z.im.
Proof
  We have (conjugate z).re = z.re using real_part_subtract, real_part_multiply, real_part_real, imaginary_part_real, real_part_i and imaginary_part_i
    := by simp only [conjugate, Re, Im, real_part_subtract, real_part_multiply,
      real_part_real, imaginary_part_real, real_part_i, imaginary_part_i]; ring
  We have (conjugate z).im = -z.im using imaginary_part_subtract, imaginary_part_multiply, real_part_real, imaginary_part_real, real_part_i and imaginary_part_i
    := by simp only [conjugate, Re, Im, imaginary_part_subtract, imaginary_part_multiply,
      real_part_real, imaginary_part_real, real_part_i, imaginary_part_i]; ring
  Then (conjugate z).re = z.re ∧ (conjugate z).im = -z.im
    := ⟨‹(conjugate z).re = z.re›, this⟩

Theorem conjugate_eq_star
  Let z ∈ ℂ.
  Then conjugate z = star z.
Proof
  By conjugate_parts, (conjugate z).re = (star z).re
    := by rw [(conjugate_parts z).1, (Arta.Almanac.PolynomialFunctions.conjugate_parts z).1]
  By conjugate_parts, (conjugate z).im = (star z).im
    := by rw [(conjugate_parts z).2, (Arta.Almanac.PolynomialFunctions.conjugate_parts z).2]
  By equal_of_parts, conjugate z = star z
    := equal_of_parts ‹(conjugate z).re = (star z).re› this

Theorem real_values_linear_factorization
  Let p : ℝ → ℝ and c ∈ ℂ and l : List ℂ.
  Suppose ∀ α ∈ l, α.im = 0.
  Suppose ∀ x : ℝ, p x = c ⋅ (l.map (fun α ↦ (x : ℂ) - α)).prod.
  Then ∀ x : ℝ, p x = c.re ⋅ ((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod.
Proof
  Let x ∈ ℝ
  By real_linear_product, (p x : ℂ) =
      c ⋅ ((((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod : ℝ) : ℂ)
    := by rw [‹∀ x : ℝ, p x = c ⋅ (l.map (fun α ↦ (x : ℂ) - α)).prod› x,
      real_linear_product ‹∀ α ∈ l, α.im = 0› x]
  We have ((p x : ℂ)).re =
      (c ⋅ ((((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod : ℝ) : ℂ)).re
    := congrArg (fun z : ℂ ↦ z.re) this
  By real_part_real, imaginary_part_real and real_part_multiply,
      p x = c.re ⋅ ((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod
    := by
      rw [real_part_multiply, real_part_real, real_part_real, imaginary_part_real] at this
      rw [this]
      ring

Theorem factorization_with_real_roots
  Let p : ℝ → ℝ and P ∈ polynomials (F := ℂ).
  Suppose ¬ (∃ d : ℝ, ∀ x : ℝ, p x = d).
  Suppose ¬ (∃ d : ℂ, ∀ z : ℂ, P z = d).
  Suppose ∀ x : ℝ, P x = p x.
  Suppose ∀ α : ℂ, P α = 0 → α.im = 0.
  Then ∃ c : ℝ, ∃ l : List ℝ, ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod.
Proof
  Choose c ∈ ℂ such that ∃ l : List ℂ,
      (∀ z : ℂ, P z = c ⋅ (l.map (fun a ↦ z - a)).prod) ∧
      ∀ c' : ℂ, ∀ l' : List ℂ,
        (∀ z : ℂ, P z = c' ⋅ (l'.map (fun a ↦ z - a)).prod) → c' = c ∧ l'.Perm l using 4.13
    := fta2 ‹P ∈ polynomials (F := ℂ)› ‹¬ (∃ d : ℂ, ∀ z : ℂ, P z = d)›
  Choose l ∈ List ℂ such that
      (∀ z : ℂ, P z = c ⋅ (l.map (fun a ↦ z - a)).prod) ∧
      ∀ c' : ℂ, ∀ l' : List ℂ,
        (∀ z : ℂ, P z = c' ⋅ (l'.map (fun a ↦ z - a)).prod) → c' = c ∧ l'.Perm l
    := this
  We have ∀ z : ℂ, P z = c ⋅ (l.map (fun a ↦ z - a)).prod
    := this.1
  We claim that ∀ α ∈ l, α.im = 0
    Let α ∈ l
    We have α - α = 0
      := by ring
    By list_map_member, 0 ∈ l.map (fun a ↦ α - a)
      := (list_map_member (fun a ↦ α - a) l 0).mpr ⟨α, ‹α ∈ l›, this⟩
    By list_product_zero, (l.map (fun a ↦ α - a)).prod = 0
      := (list_product_zero (l.map (fun a ↦ α - a))).mpr this
    We have P α = 0
      := by rw [‹∀ z : ℂ, P z = c ⋅ (l.map (fun a ↦ z - a)).prod› α, this]; ring
    Then α.im = 0
      := ‹∀ α : ℂ, P α = 0 → α.im = 0› α this
  We claim that ∀ x : ℝ, p x = c ⋅ (l.map (fun α ↦ (x : ℂ) - α)).prod
    Let x ∈ ℝ
    Then p x = c ⋅ (l.map (fun α ↦ (x : ℂ) - α)).prod
      := by
        rw [← ‹∀ x : ℝ, P x = p x› x]
        exact ‹∀ z : ℂ, P z = c ⋅ (l.map (fun a ↦ z - a)).prod› x
  By real_values_linear_factorization,
      ∀ x : ℝ, p x = c.re ⋅ ((l.map (fun α ↦ α.re)).map (fun a ↦ x - a)).prod
    := real_values_linear_factorization ‹∀ α ∈ l, α.im = 0› this
  Then ∃ c : ℝ, ∃ l : List ℝ, ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod
    := ⟨c.re, l.map (fun α ↦ α.re), this⟩

Theorem nonreal_pair_factorization
  Let P ∈ polynomials (F := ℂ) and n ∈ ℕ and α ∈ ℂ.
  Suppose P has degree n.
  Suppose ∃ m : ℕ, ∃ a : Fin (m + 1) → ℝ,
    ∀ z : ℂ, P z = ∑ k, a k ⋅ z ^ k.val.
  Suppose P α = 0 and α.im ≠ 0.
  Then ∃ k : ℕ, n = k + 2 ∧ ∃ q ∈ polynomials (F := ℂ), q has degree k ∧
    ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z.
Proof
  By polynomial_root_positive_degree, 0 < n
    := polynomial_root_positive_degree ‹HasDegree P n› ‹P α = 0›
  Choose r ∈ polynomials (F := ℂ) such that r has degree (n - 1) ∧
      ∀ z : ℂ, P z = (z - α) ⋅ r z using 4.6
    := (zero_iff_factor (m := n) (p := P) (a := α) this ‹P ∈ polynomials (F := ℂ)›
      ‹HasDegree P n›).mp ‹P α = 0›
  We have r ∈ polynomials (F := ℂ)
    := this.1
  We have r has degree (n - 1)
    := ‹r ∈ polynomials (F := ℂ) ∧ HasDegree r (n - 1) ∧ ∀ z : ℂ, P z = (z - α) ⋅ r z›.2.1
  By 4.14, P (conjugate α) = 0
    := conj_zero ‹P ∈ polynomials (F := ℂ)›
      ‹∃ m : ℕ, ∃ a : Fin (m + 1) → ℝ, ∀ z : ℂ, P z = ∑ k, a k ⋅ z ^ k.val›
      ‹P α = 0›
  We have (conjugate α - α) ⋅ r (conjugate α) = 0
    := by
      rw [← ‹r ∈ polynomials (F := ℂ) ∧ HasDegree r (n - 1) ∧
        ∀ z : ℂ, P z = (z - α) ⋅ r z›.2.2 (conjugate α)]
      exact this
  By product_zero, conjugate α - α = 0 ∨ r (conjugate α) = 0
    := (product_zero (conjugate α - α) (r (conjugate α))).mp this
  We claim that r (conjugate α) = 0
    We consider the cases (conjugate α - α = 0) and (r (conjugate α) = 0)
      := ‹conjugate α - α = 0 ∨ r (conjugate α) = 0›
    Case conjugate α - α = 0
      By difference_zero, conjugate α = α
        := (difference_zero (conjugate α) α).mp this
      We have (conjugate α).im = α.im
        := congrArg (fun z : ℂ ↦ z.im) this
      By conjugate_parts, -α.im = α.im
        := by rw [← (conjugate_parts α).2]; exact this
      We have α.im = 0
        := by linarith
      This is a contradiction
    Case r (conjugate α) = 0
      Then r (conjugate α) = 0
        := this
  By polynomial_root_positive_degree, 0 < n - 1
    := polynomial_root_positive_degree ‹HasDegree r (n - 1)› this
  Choose q ∈ polynomials (F := ℂ) such that q has degree (n - 1 - 1) ∧
      ∀ z : ℂ, r z = (z - conjugate α) ⋅ q z using 4.6
    := (zero_iff_factor (m := n - 1) (p := r) (a := conjugate α) this
      ‹r ∈ polynomials (F := ℂ)› ‹HasDegree r (n - 1)›).mp ‹r (conjugate α) = 0›
  We have q ∈ polynomials (F := ℂ)
    := this.1
  Define k = n - 1 - 1
  We have n = k + 2
    := by unfold k; omega
  We have q has degree k
    := ‹q ∈ polynomials (F := ℂ) ∧ HasDegree q (n - 1 - 1) ∧
      ∀ z : ℂ, r z = (z - conjugate α) ⋅ q z›.2.1
  We claim that ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z
    Let z ∈ ℂ
    Then P z = (z - α) ⋅ (z - conjugate α) ⋅ q z
      := by rw [‹r ∈ polynomials (F := ℂ) ∧ HasDegree r (n - 1) ∧
        ∀ z : ℂ, P z = (z - α) ⋅ r z›.2.2 z,
        ‹q ∈ polynomials (F := ℂ) ∧ HasDegree q (n - 1 - 1) ∧
          ∀ z : ℂ, r z = (z - conjugate α) ⋅ q z›.2.2 z]; ring
  Then ∃ k : ℕ, n = k + 2 ∧ ∃ q ∈ polynomials (F := ℂ), q has degree k ∧
      ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z
    := ⟨k, ‹n = k + 2›, q, ‹q ∈ polynomials (F := ℂ)›, ‹HasDegree q k›, this⟩

Theorem real_factorization_exists
  Let n ∈ ℕ.
  Then ∀ p ∈ polynomials (F := ℝ), p has degree n →
    ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod.
Proof
  We use strong induction on n
  Let p ∈ polynomials (F := ℝ)
  Suppose p has degree n
  We consider the cases of n = 0
  Case n = 0
    We have p has degree 0
      := by rw [← this]; exact ‹HasDegree p n›
    Choose a : Fin 1 → ℝ such that a (Fin.last 0) ≠ 0 ∧
        ∀ x : ℝ, p x = ∑ i, a i ⋅ x ^ i.val, and call this coefficients
      := this
    We claim that ∀ bc ∈ ([] : List (ℝ × ℝ)), bc.1 ^ 2 < 4 ⋅ bc.2
      Let bc ∈ []
      But bc ∉ [], a contradiction
        := list_member_nil bc
    We claim that ∀ x : ℝ, p x = a 0 ⋅ (([]).map (fun r ↦ x - r)).prod ⋅
        (([] : List (ℝ × ℝ)).map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
      Let x ∈ ℝ
      By coefficients, sum_one, list_map_nil and list_product_nil,
          p x = a 0 ⋅ (([]).map (fun r ↦ x - r)).prod ⋅
            (([] : List (ℝ × ℝ)).map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := by rw [coefficients.2 x, sum_one, list_map_nil, list_product_nil,
          list_map_nil, list_product_nil]; simp only [Fin.val_zero]; ring
    Define empty_linear = ([] : List ℝ)
    Define empty_quadratic = ([] : List (ℝ × ℝ))
    Then ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
        (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
        ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
          (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
      := ⟨a 0, empty_linear, empty_quadratic, ‹∀ bc ∈ ([] : List (ℝ × ℝ)), bc.1 ^ 2 < 4 ⋅ bc.2›, this⟩
  Case n ≠ 0
    We have 0 < n
      := by omega
    By positive_degree_nonconstant, ¬ (∃ d : ℝ, ∀ x : ℝ, p x = d)
      := positive_degree_nonconstant ‹HasDegree p n› this
    Choose P ∈ polynomials (F := ℂ) such that P has degree n ∧
        (∀ x : ℝ, P x = p x) ∧
        ∃ a : Fin (n + 1) → ℝ, ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val,
        and call this extension using real_polynomial_extension
      := real_polynomial_extension ‹p ∈ polynomials (F := ℝ)› ‹HasDegree p n›
    We have P ∈ polynomials (F := ℂ) using extension
      := extension.1
    We have P has degree n using extension
      := extension.2.1
    By positive_degree_nonconstant, ¬ (∃ d : ℂ, ∀ z : ℂ, P z = d)
      := positive_degree_nonconstant ‹HasDegree P n› ‹0 < n›
    We consider the cases of ∃ α : ℂ, P α = 0 ∧ α.im ≠ 0
    Case ∃ α : ℂ, P α = 0 ∧ α.im ≠ 0
      Choose α ∈ ℂ such that P α = 0 ∧ α.im ≠ 0, and call this nonreal_root
        := this
      We have ∃ m : ℕ, ∃ a : Fin (m + 1) → ℝ,
          ∀ z : ℂ, P z = ∑ k, a k ⋅ z ^ k.val using extension
        := ⟨n, extension.2.2.2⟩
      By nonreal_pair_factorization and nonreal_root,
          ∃ k : ℕ, n = k + 2 ∧ ∃ q ∈ polynomials (F := ℂ), q has degree k ∧
            ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z
        := nonreal_pair_factorization ‹P ∈ polynomials (F := ℂ)› ‹HasDegree P n› this
          nonreal_root.1 nonreal_root.2
      Choose k ∈ ℕ such that n = k + 2 ∧ ∃ q ∈ polynomials (F := ℂ), q has degree k ∧
          ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z
        := this
      We have n = k + 2
        := this.1
      Choose q ∈ polynomials (F := ℂ) such that q has degree k ∧
          ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z, and call this pair_factorization
        := ‹n = k + 2 ∧ ∃ q ∈ polynomials (F := ℂ), HasDegree q k ∧
          ∀ z : ℂ, P z = (z - α) ⋅ (z - conjugate α) ⋅ q z›.2
      We have q ∈ polynomials (F := ℂ) using pair_factorization
        := pair_factorization.1
      We have q has degree k using pair_factorization
        := pair_factorization.2.1
      By nonreal_pair_quotient_real, conjugate_eq_star, nonreal_root, extension and pair_factorization,
          ∀ x : ℝ, (q x).im = 0
        := nonreal_pair_quotient_real nonreal_root.2 extension.2.2.1
          (by simpa only [conjugate_eq_star] using pair_factorization.2.2)
      Choose r ∈ polynomials (F := ℝ) such that r has degree k ∧
          ∀ x : ℝ, q x = r x, and call this restriction using real_polynomial_restriction
        := real_polynomial_restriction ‹q ∈ polynomials (F := ℂ)› ‹HasDegree q k› this
      By the induction hypothesis and restriction,
          ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
            (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
            ∀ x : ℝ, r x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
              (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := ih k (by omega) r restriction.1 restriction.2.1
      Choose c ∈ ℝ such that ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          ∀ x : ℝ, r x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := this
      Choose l ∈ List ℝ such that ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          ∀ x : ℝ, r x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := this
      Choose Q ∈ List (ℝ × ℝ) such that (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          ∀ x : ℝ, r x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod, and call this factors
        := this
      Define bc = (-2 ⋅ α.re, α.re ^ 2 + α.im ^ 2)
      By nonreal_pair_irreducible and nonreal_root, bc.1 ^ 2 < 4 ⋅ bc.2
        := nonreal_pair_irreducible nonreal_root.2
      We claim that ∀ de ∈ bc :: Q, de.1 ^ 2 < 4 ⋅ de.2
        Let de ∈ bc :: Q
        By list_member_cons, de = bc ∨ de ∈ Q
          := (list_member_cons de bc Q).mp ‹de ∈ bc :: Q›
        We consider the cases (de = bc) and (de ∈ Q)
          := this
        Case de = bc
          Then de.1 ^ 2 < 4 ⋅ de.2
            := by rw [this]; exact ‹bc.1 ^ 2 < 4 ⋅ bc.2›
        Case de ∈ Q
          Then de.1 ^ 2 < 4 ⋅ de.2 using factors
            := factors.1 de this
      We claim that ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
          ((bc :: Q).map (fun de ↦ x ^ 2 + de.1 ⋅ x + de.2)).prod
        Let x ∈ ℝ
        By conjugate_eq_star, conjugate_quadratic, extension, pair_factorization and restriction,
            (p x : ℂ) =
              ((x : ℂ) ^ 2 + (bc.1 : ℂ) ⋅ (x : ℂ) + (bc.2 : ℂ)) ⋅ (r x : ℂ)
          := by rw [← extension.2.2.1 x, pair_factorization.2.2 x,
            conjugate_eq_star, conjugate_quadratic, restriction.2.2 x]
        By real_cast_add, real_cast_multiply and real_cast_power,
            (p x : ℂ) = (((x ^ 2 + bc.1 ⋅ x + bc.2) ⋅ r x : ℝ) : ℂ)
          := by rw [real_cast_multiply, real_cast_add, real_cast_add,
            real_cast_multiply, real_cast_power]; exact this
        By real_cast_injective, p x = (x ^ 2 + bc.1 ⋅ x + bc.2) ⋅ r x
          := real_cast_injective this
        By factors, list_map_cons and list_product_cons,
            p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
              ((bc :: Q).map (fun de ↦ x ^ 2 + de.1 ⋅ x + de.2)).prod
          := by rw [this, factors.2 x, list_map_cons, list_product_cons]; ring
      Then ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := ⟨c, l, bc :: Q, ‹∀ de ∈ bc :: Q, de.1 ^ 2 < 4 ⋅ de.2›, this⟩
    Case ¬ ∃ α : ℂ, P α = 0 ∧ α.im ≠ 0
      We claim that ∀ α : ℂ, P α = 0 → α.im = 0
        Let α ∈ ℂ
        Suppose P α = 0
        Suppose for a contradiction that α.im ≠ 0
        We have ∃ α : ℂ, P α = 0 ∧ α.im ≠ 0
          := ⟨α, ‹P α = 0›, this⟩
        This is a contradiction
      By factorization_with_real_roots and extension,
          ∃ c : ℝ, ∃ l : List ℝ, ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod
        := factorization_with_real_roots ‹P ∈ polynomials (F := ℂ)›
          ‹¬ (∃ d : ℝ, ∀ x : ℝ, p x = d)› ‹¬ (∃ d : ℂ, ∀ z : ℂ, P z = d)› extension.2.2.1 this
      Choose c ∈ ℝ such that ∃ l : List ℝ, ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod
        := this
      Choose l ∈ List ℝ such that ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod
        := this
      We claim that ∀ bc ∈ ([] : List (ℝ × ℝ)), bc.1 ^ 2 < 4 ⋅ bc.2
        Let bc ∈ []
        But bc ∉ [], a contradiction
          := list_member_nil bc
      We claim that ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
          (([] : List (ℝ × ℝ)).map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        Let x ∈ ℝ
        By list_map_nil and list_product_nil,
            p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
              (([] : List (ℝ × ℝ)).map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
          := by rw [list_map_nil, list_product_nil,
            ‹∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod› x]; ring
      Define empty_quadratic = ([] : List (ℝ × ℝ))
      Then ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
          (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
          ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
        := ⟨c, l, empty_quadratic, ‹∀ bc ∈ ([] : List (ℝ × ℝ)), bc.1 ^ 2 < 4 ⋅ bc.2›, this⟩

Definition realRootEntry
  Let z ∈ ℂ.
  Define realRootEntry z = if z.im = 0 then some z.re else none.

Definition quadraticRootEntry
  Let z ∈ ℂ.
  Define quadraticRootEntry z = if 0 < z.im then some (-2 ⋅ z.re, z.re ^ 2 + z.im ^ 2) else none.

open Complex renaming I → i in
Theorem quadratic_upper_root
  Let bc ∈ ℝ × ℝ.
  Suppose bc.1 ^ 2 < 4 ⋅ bc.2.
  Then ∃ α : ℂ, 0 < α.im ∧ (-2 ⋅ α.re, α.re ^ 2 + α.im ^ 2) = bc.
Proof
  We have 0 ≤ bc.2 - bc.1 ^ 2 / 4
    := by linarith
  Define α = (-bc.1 / 2 : ℝ) + (√(bc.2 - bc.1 ^ 2 / 4)) ⋅ i
  By cartesian_parts, α.re = -bc.1 / 2 ∧ α.im = √(bc.2 - bc.1 ^ 2 / 4), and call this parts
    := cartesian_parts (-bc.1 / 2) (√(bc.2 - bc.1 ^ 2 / 4))
  By square_root_squared, √(bc.2 - bc.1 ^ 2 / 4) ^ 2 = bc.2 - bc.1 ^ 2 / 4
    := square_root_squared ‹0 ≤ bc.2 - bc.1 ^ 2 / 4›
  By square_root_nonnegative, 0 ≤ √(bc.2 - bc.1 ^ 2 / 4)
    := square_root_nonnegative ‹0 ≤ bc.2 - bc.1 ^ 2 / 4›
  We have 0 < √(bc.2 - bc.1 ^ 2 / 4)
    := by nlinarith
  We have 0 < α.im using parts
    := by rw [parts.2]; exact this
  We have -2 ⋅ α.re = bc.1 using parts
    := by rw [parts.1]; ring
  We have α.re ^ 2 + α.im ^ 2 = bc.2 using parts
    := by rw [parts.1, parts.2, ‹√(bc.2 - bc.1 ^ 2 / 4) ^ 2 = bc.2 - bc.1 ^ 2 / 4›]; ring
  We have (-2 ⋅ α.re, α.re ^ 2 + α.im ^ 2) = bc
    := Prod.ext ‹-2 ⋅ α.re = bc.1› this
  Then ∃ α : ℂ, 0 < α.im ∧ (-2 ⋅ α.re, α.re ^ 2 + α.im ^ 2) = bc
    := ⟨α, ‹0 < α.im›, this⟩

Theorem real_root_entries
  Let x ∈ ℝ.
  Then realRootEntry x = some x ∧ quadraticRootEntry x = none.
Proof
  By imaginary_part_real and real_part_real, realRootEntry x = some x
    := by unfold realRootEntry; rw [imaginary_part_real, ite_eq_left rfl, real_part_real]
  By imaginary_part_real, quadraticRootEntry x = none
    := by unfold quadraticRootEntry; rw [imaginary_part_real, ite_eq_right (by norm_num)]
  Then realRootEntry x = some x ∧ quadraticRootEntry x = none
    := ⟨‹realRootEntry x = some x›, this⟩

Theorem quadratic_root_pair
  Let bc ∈ ℝ × ℝ.
  Suppose bc.1 ^ 2 < 4 ⋅ bc.2.
  Then ∃ α : ℂ,
    (∀ z : ℂ, z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)) ∧
    realRootEntry α = none ∧ realRootEntry (conjugate α) = none ∧
    quadraticRootEntry α = some bc ∧ quadraticRootEntry (conjugate α) = none.
Proof
  Choose α ∈ ℂ such that 0 < α.im ∧ (-2 ⋅ α.re, α.re ^ 2 + α.im ^ 2) = bc,
      and call this root using quadratic_upper_root
    := quadratic_upper_root ‹bc.1 ^ 2 < 4 ⋅ bc.2›
  We have -2 ⋅ α.re = bc.1 using root
    := congrArg Prod.fst root.2
  We have α.re ^ 2 + α.im ^ 2 = bc.2 using root
    := congrArg Prod.snd root.2
  We claim that ∀ z : ℂ, z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)
    Let z ∈ ℂ
    By conjugate_eq_star and conjugate_quadratic,
        z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)
      := by rw [conjugate_eq_star, conjugate_quadratic, ‹-2 ⋅ α.re = bc.1›, ‹α.re ^ 2 + α.im ^ 2 = bc.2›]
  We have α.im ≠ 0 using root
    := by linarith [root.1]
  We have realRootEntry α = none
    := ite_eq_right this
  By conjugate_parts, (conjugate α).im = -α.im
    := (conjugate_parts α).2
  We have (conjugate α).im < 0 using root
    := by linarith [root.1]
  We have (conjugate α).im ≠ 0
    := by linarith only [‹(conjugate α).im < 0›]
  We have realRootEntry (conjugate α) = none
    := ite_eq_right this
  We have quadraticRootEntry α = some bc using root
    := by unfold quadraticRootEntry; rw [ite_eq_left root.1, root.2]
  We have ¬ 0 < (conjugate α).im
    := by linarith only [‹(conjugate α).im < 0›]
  We have quadraticRootEntry (conjugate α) = none
    := ite_eq_right this
  Then ∃ α : ℂ,
      (∀ z : ℂ, z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)) ∧
      realRootEntry α = none ∧ realRootEntry (conjugate α) = none ∧
      quadraticRootEntry α = some bc ∧ quadraticRootEntry (conjugate α) = none
    := ⟨α, ‹∀ z : ℂ, z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)›,
      ‹realRootEntry α = none›, ‹realRootEntry (conjugate α) = none›,
      ‹quadraticRootEntry α = some bc›, this⟩

Theorem quadratic_complex_roots
  Let Q ∈ List (ℝ × ℝ).
  Then (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) →
    ∃ L : List ℂ,
      (∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
      L.filterMap realRootEntry = [] ∧ L.filterMap quadraticRootEntry = Q.
Proof
  We use induction on Q
  Case nil
    Suppose ∀ bc ∈ ([] : List (ℝ × ℝ)), bc.1 ^ 2 < 4 ⋅ bc.2
    Define L = ([] : List ℂ)
    We claim that ∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
        (([] : List (ℝ × ℝ)).map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
      Let z ∈ ℂ
      By list_map_nil, (L.map (fun α ↦ z - α)).prod =
          (([] : List (ℝ × ℝ)).map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
        := by unfold L; rw [list_map_nil, list_map_nil]
    By list_filterMap_nil, L.filterMap realRootEntry = []
      := list_filterMap_nil realRootEntry
    By list_filterMap_nil, L.filterMap quadraticRootEntry = []
      := list_filterMap_nil quadraticRootEntry
    Then ∃ L : List ℂ,
        (∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
          (([] : List (ℝ × ℝ)).map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
        L.filterMap realRootEntry = [] ∧ L.filterMap quadraticRootEntry = []
      := ⟨L, ‹∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
        (([] : List (ℝ × ℝ)).map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod›,
        ‹L.filterMap realRootEntry = []›, this⟩
  Case cons bc Q
    Suppose ∀ de ∈ bc :: Q, de.1 ^ 2 < 4 ⋅ de.2
    By list_member_cons, bc ∈ bc :: Q
      := (list_member_cons bc bc Q).mpr (Or.inl rfl)
    We have bc.1 ^ 2 < 4 ⋅ bc.2
      := ‹∀ de ∈ bc :: Q, de.1 ^ 2 < 4 ⋅ de.2› bc this
    We claim that ∀ de ∈ Q, de.1 ^ 2 < 4 ⋅ de.2
      Let de ∈ Q
      By list_member_cons, de ∈ bc :: Q
        := (list_member_cons de bc Q).mpr (Or.inr ‹de ∈ Q›)
      Then de.1 ^ 2 < 4 ⋅ de.2
        := ‹∀ de ∈ bc :: Q, de.1 ^ 2 < 4 ⋅ de.2› de this
    By the induction hypothesis, ∃ L : List ℂ,
        (∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
          (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
        L.filterMap realRootEntry = [] ∧ L.filterMap quadraticRootEntry = Q
      := ih this
    Choose L ∈ List ℂ such that
        (∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
          (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
        L.filterMap realRootEntry = [] ∧ L.filterMap quadraticRootEntry = Q,
        and call this tail
      := this
    Choose α ∈ ℂ such that
        (∀ z : ℂ, z ^ 2 + bc.1 ⋅ z + bc.2 = (z - α) ⋅ (z - conjugate α)) ∧
        realRootEntry α = none ∧ realRootEntry (conjugate α) = none ∧
        quadraticRootEntry α = some bc ∧ quadraticRootEntry (conjugate α) = none,
        and call this pair using quadratic_root_pair
      := quadratic_root_pair ‹bc.1 ^ 2 < 4 ⋅ bc.2›
    Define R = α :: conjugate α :: L
    We claim that ∀ z : ℂ, (R.map (fun β ↦ z - β)).prod =
        ((bc :: Q).map (fun de ↦ z ^ 2 + de.1 ⋅ z + de.2)).prod
      Let z ∈ ℂ
      By list_map_cons and list_product_cons,
          (R.map (fun β ↦ z - β)).prod = (z - α) ⋅ (z - conjugate α) ⋅ (L.map (fun β ↦ z - β)).prod
        := by unfold R; rw [list_map_cons, list_map_cons, list_product_cons, list_product_cons]; ring
      By list_map_cons, list_product_cons, pair and tail,
          (R.map (fun β ↦ z - β)).prod =
            ((bc :: Q).map (fun de ↦ z ^ 2 + de.1 ⋅ z + de.2)).prod
        := by rw [this, ← pair.1 z, tail.1 z, list_map_cons, list_product_cons]
    By list_filterMap_none, pair and tail, R.filterMap realRootEntry = []
      := by unfold R; rw [list_filterMap_none (l := _) pair.2.1, list_filterMap_none (l := _) pair.2.2.1, tail.2.1]
    By list_filterMap_some, list_filterMap_none, pair and tail, R.filterMap quadraticRootEntry = bc :: Q
      := by unfold R; rw [list_filterMap_some (l := _) pair.2.2.2.1, list_filterMap_none (l := _) pair.2.2.2.2, tail.2.2]
    Then ∃ L : List ℂ,
        (∀ z : ℂ, (L.map (fun α ↦ z - α)).prod =
          ((bc :: Q).map (fun de ↦ z ^ 2 + de.1 ⋅ z + de.2)).prod) ∧
        L.filterMap realRootEntry = [] ∧ L.filterMap quadraticRootEntry = bc :: Q
      := ⟨R, ‹∀ z : ℂ, (R.map (fun β ↦ z - β)).prod =
        ((bc :: Q).map (fun de ↦ z ^ 2 + de.1 ⋅ z + de.2)).prod›,
        ‹R.filterMap realRootEntry = []›, this⟩

Theorem real_root_list_decode
  Let l ∈ List ℝ.
  Then (l.map (fun a : ℝ ↦ (a : ℂ))).filterMap realRootEntry = l ∧
    (l.map (fun a : ℝ ↦ (a : ℂ))).filterMap quadraticRootEntry = [].
Proof
  We use induction on l
  Case nil
    By list_map_nil and list_filterMap_nil,
        (([]).map (fun a : ℝ ↦ (a : ℂ))).filterMap realRootEntry = []
      := by rw [list_map_nil, list_filterMap_nil]
    By list_map_nil and list_filterMap_nil,
        (([]).map (fun a : ℝ ↦ (a : ℂ))).filterMap quadraticRootEntry = []
      := by rw [list_map_nil, list_filterMap_nil]
    Then (([]).map (fun a : ℝ ↦ (a : ℂ))).filterMap realRootEntry = [] ∧
        (([]).map (fun a : ℝ ↦ (a : ℂ))).filterMap quadraticRootEntry = []
      := ⟨‹(([] : List ℝ).map (fun a : ℝ ↦ a)).filterMap realRootEntry = []›, this⟩
  Case cons a l
    By real_root_entries, realRootEntry a = some a ∧ quadraticRootEntry a = none
      := real_root_entries a
    By list_map_cons, list_filterMap_some and the induction hypothesis,
        ((a :: l).map (fun r : ℝ ↦ (r : ℂ))).filterMap realRootEntry = a :: l
      := by rw [list_map_cons, list_filterMap_some (l := _) this.1, ih.1]
    By list_map_cons, list_filterMap_none and the induction hypothesis,
        ((a :: l).map (fun r : ℝ ↦ (r : ℂ))).filterMap quadraticRootEntry = []
      := by rw [list_map_cons, list_filterMap_none (l := _)
        ‹realRootEntry a = some a ∧ quadraticRootEntry a = none›.2, ih.2]
    Then ((a :: l).map (fun r : ℝ ↦ (r : ℂ))).filterMap realRootEntry = a :: l ∧
        ((a :: l).map (fun r : ℝ ↦ (r : ℂ))).filterMap quadraticRootEntry = []
      := ⟨‹((a :: l).map (fun r : ℝ ↦ (r : ℂ))).filterMap realRootEntry = a :: l›, this⟩

Theorem real_complex_roots
  Let l ∈ List ℝ and Q ∈ List (ℝ × ℝ).
  Suppose ∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2.
  Then ∃ L : List ℂ,
    (∀ x : ℝ, (L.map (fun α ↦ (x : ℂ) - α)).prod =
      ((l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)) ∧
    L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q.
Proof
  Choose R ∈ List ℂ such that
      (∀ z : ℂ, (R.map (fun α ↦ z - α)).prod =
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) ∧
      R.filterMap realRootEntry = [] ∧ R.filterMap quadraticRootEntry = Q,
      and call this pairs using quadratic_complex_roots
    := quadratic_complex_roots Q ‹∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2›
  Define L = l.map (fun a : ℝ ↦ (a : ℂ)) ++ R
  We claim that ∀ x : ℝ, (L.map (fun α ↦ (x : ℂ) - α)).prod =
      ((l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)
    Let x ∈ ℝ
    By list_map_append and list_product_append,
        (L.map (fun α ↦ (x : ℂ) - α)).prod =
          ((l.map (fun a : ℝ ↦ (a : ℂ))).map (fun α ↦ (x : ℂ) - α)).prod ⋅
            (R.map (fun α ↦ (x : ℂ) - α)).prod
      := by unfold L; rw [list_map_append, list_product_append]
    By list_map_compose and pairs,
        (L.map (fun α ↦ (x : ℂ) - α)).prod =
          ((l.map (fun a ↦ x - a)).prod ⋅
            (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)
      := by rw [this, pairs.1 x, list_map_compose]; identification
  By list_filterMap_append, real_root_list_decode, list_append_nil and pairs,
      L.filterMap realRootEntry = l
    := by unfold L; rw [list_filterMap_append, (real_root_list_decode l).1, pairs.2.1, list_append_nil]
  By list_filterMap_append, real_root_list_decode, list_nil_append and pairs,
      L.filterMap quadraticRootEntry = Q
    := by unfold L; rw [list_filterMap_append, (real_root_list_decode l).2, pairs.2.2, list_nil_append]
  Then ∃ L : List ℂ,
      (∀ x : ℝ, (L.map (fun α ↦ (x : ℂ) - α)).prod =
        ((l.map (fun a ↦ x - a)).prod ⋅
          (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)) ∧
      L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q
    := ⟨L, ‹∀ x : ℝ, (L.map (fun α ↦ (x : ℂ) - α)).prod =
      ((l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)›,
      ‹L.filterMap realRootEntry = l›, this⟩

Theorem real_factorization_complexification
  Let p : ℝ → ℝ and P ∈ polynomials (F := ℂ).
  Let c ∈ ℝ and l ∈ List ℝ and Q ∈ List (ℝ × ℝ).
  Suppose ∀ x : ℝ, P x = p x.
  Suppose ∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2.
  Suppose ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
    (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod.
  Then ∃ L : List ℂ,
    (∀ z : ℂ, P z = c ⋅ (L.map (fun α ↦ z - α)).prod) ∧
    L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q.
Proof
  Choose L ∈ List ℂ such that
      (∀ x : ℝ, (L.map (fun α ↦ (x : ℂ) - α)).prod =
        ((l.map (fun a ↦ x - a)).prod ⋅
          (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ)) ∧
      L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q,
      and call this roots using real_complex_roots
    := real_complex_roots l ‹∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2›
  Define f = fun z : ℂ ↦ (L.map (fun α ↦ z - α)).prod
  By linear_factors_polynomial, f ∈ polynomials (F := ℂ)
    := linear_factors_polynomial L
  Define g = fun z : ℂ ↦ c ⋅ f z
  By polynomial_scalar_mul, g ∈ polynomials (F := ℂ)
    := polynomial_scalar_mul ‹f ∈ polynomials (F := ℂ)› (c : ℂ)
  We claim that ∀ x : ℝ, P (x : ℂ) = g (x : ℂ)
    Let x ∈ ℝ
    We have (p x : ℂ) = ((c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ) : ℂ)
      := by rw [‹∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod› x]
    By real_cast_multiply, (p x : ℂ) = (c : ℂ) ⋅
        (((l.map (fun a ↦ x - a)).prod ⋅
          (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod : ℝ) : ℂ)
      := by rw [this, real_cast_multiply, real_cast_multiply, real_cast_multiply]; ring
    We have (p x : ℂ) = g (x : ℂ) using roots
      := by rw [this, ← roots.1 x]
    Then P (x : ℂ) = g (x : ℂ)
      := by rw [‹∀ x : ℝ, P x = p x› x]; exact this
  By complex_polynomials_equal_on_reals, P = g
    := complex_polynomials_equal_on_reals ‹P ∈ polynomials (F := ℂ)› ‹g ∈ polynomials (F := ℂ)› this
  We have ∀ z : ℂ, P z = c ⋅ (L.map (fun α ↦ z - α)).prod
    := congrFun this
  Then ∃ L : List ℂ,
      (∀ z : ℂ, P z = c ⋅ (L.map (fun α ↦ z - α)).prod) ∧
      L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q using roots
    := ⟨L, this, roots.2.1, roots.2.2⟩

Theorem real_factorizations_unique
  Let p ∈ polynomials (F := ℝ).
  Suppose ¬ (∃ d : ℝ, ∀ x : ℝ, p x = d).
  Let c, c' ∈ ℝ and l, l' ∈ List ℝ and Q, Q' ∈ List (ℝ × ℝ).
  Suppose ∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2.
  Suppose ∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2.
  Suppose ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
    (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod.
  Suppose ∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
    (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod.
  Then c' = c ∧ l'.Perm l ∧ Q'.Perm Q.
Proof
  Choose n ∈ ℕ such that 0 < n ∧ p has degree n using nonconstant_polynomial_degree
    := nonconstant_polynomial_degree ‹p ∈ polynomials (F := ℝ)› ‹¬ (∃ d : ℝ, ∀ x : ℝ, p x = d)›
  Choose P ∈ polynomials (F := ℂ) such that P has degree n ∧
      (∀ x : ℝ, P x = p x) ∧
      ∃ a : Fin (n + 1) → ℝ, ∀ z : ℂ, P z = ∑ i, a i ⋅ z ^ i.val,
      and call this extension using real_polynomial_extension
    := real_polynomial_extension ‹p ∈ polynomials (F := ℝ)› ‹0 < n ∧ HasDegree p n›.2
  We have P ∈ polynomials (F := ℂ) using extension
    := extension.1
  By positive_degree_nonconstant and extension, ¬ (∃ d : ℂ, ∀ z : ℂ, P z = d)
    := positive_degree_nonconstant extension.2.1 ‹0 < n ∧ HasDegree p n›.1
  Choose C ∈ ℂ such that ∃ K : List ℂ,
      (∀ z : ℂ, P z = C ⋅ (K.map (fun a ↦ z - a)).prod) ∧
      ∀ C' : ℂ, ∀ K' : List ℂ,
        (∀ z : ℂ, P z = C' ⋅ (K'.map (fun a ↦ z - a)).prod) → C' = C ∧ K'.Perm K using 4.13
    := fta2 ‹P ∈ polynomials (F := ℂ)› this
  Choose K ∈ List ℂ such that
      (∀ z : ℂ, P z = C ⋅ (K.map (fun a ↦ z - a)).prod) ∧
      ∀ C' : ℂ, ∀ K' : List ℂ,
        (∀ z : ℂ, P z = C' ⋅ (K'.map (fun a ↦ z - a)).prod) → C' = C ∧ K'.Perm K,
      and call this complex_factors
    := this
  Choose L ∈ List ℂ such that
      (∀ z : ℂ, P z = c ⋅ (L.map (fun α ↦ z - α)).prod) ∧
      L.filterMap realRootEntry = l ∧ L.filterMap quadraticRootEntry = Q,
      and call this first_roots using real_factorization_complexification and extension
    := real_factorization_complexification ‹P ∈ polynomials (F := ℂ)› extension.2.2.1
      ‹∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2›
      ‹∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod›
  We have c = C ∧ L.Perm K, and call this first_factors using complex_factors and first_roots
    := complex_factors.2 c L first_roots.1
  Choose L' ∈ List ℂ such that
      (∀ z : ℂ, P z = c' ⋅ (L'.map (fun α ↦ z - α)).prod) ∧
      L'.filterMap realRootEntry = l' ∧ L'.filterMap quadraticRootEntry = Q',
      and call this second_roots using real_factorization_complexification and extension
    := real_factorization_complexification ‹P ∈ polynomials (F := ℂ)› extension.2.2.1
      ‹∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2›
      ‹∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
        (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod›
  We have c' = C ∧ L'.Perm K, and call this second_factors using complex_factors and second_roots
    := complex_factors.2 c' L' second_roots.1
  By first_factors and second_factors, (c' : ℂ) = (c : ℂ)
    := second_factors.1.trans first_factors.1.symm
  By real_cast_injective, c' = c
    := real_cast_injective this
  By list_permutation_symmetric and first_factors, K.Perm L
    := list_permutation_symmetric first_factors.2
  By list_permutation_transitive and second_factors, L'.Perm L
    := list_permutation_transitive second_factors.2 this
  By list_permutation_filterMap,
      (L'.filterMap realRootEntry).Perm (L.filterMap realRootEntry)
    := list_permutation_filterMap realRootEntry this
  We have l'.Perm l using first_roots and second_roots
    := by rw [first_roots.2.1, second_roots.2.1] at this; exact this
  By list_permutation_filterMap,
      (L'.filterMap quadraticRootEntry).Perm (L.filterMap quadraticRootEntry)
    := list_permutation_filterMap quadraticRootEntry ‹L'.Perm L›
  We have Q'.Perm Q using first_roots and second_roots
    := by rw [first_roots.2.2, second_roots.2.2] at this; exact this
  Then c' = c ∧ l'.Perm l ∧ Q'.Perm Q
    := ⟨‹c' = c›, ‹l'.Perm l›, this⟩

Theorem 4.16 real_factorization (factorization of a polynomial over ℝ)
  Let p ∈ polynomials (F := ℝ).
  Suppose ¬ (∃ c : ℝ, ∀ x : ℝ, p x = c).
  Then ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
    (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
    (∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
      (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) ∧
    ∀ c' : ℝ, ∀ l' : List ℝ, ∀ Q' : List (ℝ × ℝ),
      (∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2) →
      (∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
        (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) →
      c' = c ∧ l'.Perm l ∧ Q'.Perm Q.
Proof
  Choose n ∈ ℕ such that 0 < n ∧ p has degree n using nonconstant_polynomial_degree
    := nonconstant_polynomial_degree ‹p ∈ polynomials (F := ℝ)› ‹¬ (∃ c : ℝ, ∀ x : ℝ, p x = c)›
  Choose c ∈ ℝ such that ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod using real_factorization_exists
    := real_factorization_exists n p ‹p ∈ polynomials (F := ℝ)› ‹0 < n ∧ HasDegree p n›.2
  Choose l ∈ List ℝ such that ∃ Q : List (ℝ × ℝ),
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
    := this
  Choose Q ∈ List (ℝ × ℝ) such that (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      ∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod, and call this factors
    := this
  We claim that ∀ c' : ℝ, ∀ l' : List ℝ, ∀ Q' : List (ℝ × ℝ),
      (∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2) →
      (∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
        (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) →
      c' = c ∧ l'.Perm l ∧ Q'.Perm Q
    Let c' ∈ ℝ
    Let l' ∈ List ℝ
    Let Q' ∈ List (ℝ × ℝ)
    Suppose ∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2
    Suppose ∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
      (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod
    By real_factorizations_unique and factors, c' = c ∧ l'.Perm l ∧ Q'.Perm Q
      := real_factorizations_unique ‹p ∈ polynomials (F := ℝ)› ‹¬ (∃ c : ℝ, ∀ x : ℝ, p x = c)›
        factors.1 ‹∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2› factors.2 this
  Then ∃ c : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
      (∀ x : ℝ, p x = c ⋅ (l.map (fun a ↦ x - a)).prod ⋅
        (Q.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) ∧
      ∀ c' : ℝ, ∀ l' : List ℝ, ∀ Q' : List (ℝ × ℝ),
        (∀ bc ∈ Q', bc.1 ^ 2 < 4 ⋅ bc.2) →
        (∀ x : ℝ, p x = c' ⋅ (l'.map (fun a ↦ x - a)).prod ⋅
          (Q'.map (fun bc ↦ x ^ 2 + bc.1 ⋅ x + bc.2)).prod) →
        c' = c ∧ l'.Perm l ∧ Q'.Perm Q, as desired using factors
    := ⟨c, l, Q, factors.1, factors.2, this⟩

end Corpus.Axler
