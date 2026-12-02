import ArtaReader.Almanac.Complex
import ArtaReader.Almanac.FiniteSums
import Mathlib.Analysis.RCLike.Basic
-- the scalar interface's concrete complex instance.
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ArtaReader.Almanac.FiniteSets

open scoped BigOperators

namespace Arta.Almanac.RealOrComplex

arta_chunk

-- Give the scoped phrase a local name that `open … hiding RCLike` can hide.
export _root_ (RCLike)

attribute [scoped phrase "K is ℝ or ℂ"] RCLike

variable {F : Type*}
Throughout, suppose F is ℝ or ℂ.

open Arta.Almanac.Field Arta.Almanac.Functions Arta.Almanac.FiniteSets
open Arta.Almanac.Sets hiding Predicate.Nonempty

Theorem scalar_field
  F, with the addition, multiplication, negation, inversion, zero and one, is a field.
Proof
  Then F, with the addition, multiplication, negation, inversion, zero and one, is a field, as desired
    := ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul,
      (fun a ↦ mul_inv_cancel₀ (a := a)), inv_zero, mul_add, exists_pair_ne F⟩

Theorem zero_mul
  Let a ∈ F.
  Then 0 ⋅ a = 0.
Proof
  Then 0 ⋅ a = 0, as desired
    := MulZeroClass.zero_mul a

Theorem conjugate_add
  Let a, b ∈ F.
  Then star (a + b) = star a + star b.
Proof
  Then star (a + b) = star a + star b, as desired
    := star_add a b



Theorem addition_commutative
  Let a, b ∈ F.
  Then a + b = b + a.
Proof
  Then a + b = b + a, as desired
    := add_comm a b

-- The field facts a field is a vector space over itself by (scope guarantee, decision 9).

Theorem addition_associative
  Let a, b, c ∈ F.
  Then (a + b) + c = a + (b + c).
Proof
  Then (a + b) + c = a + (b + c), as desired
    := add_assoc a b c

Theorem addition_zero
  Let a ∈ F.
  Then a + 0 = a.
Proof
  Then a + 0 = a, as desired
    := add_zero a

Theorem addition_negation
  Let a ∈ F.
  Then a + -a = 0.
Proof
  Then a + -a = 0, as desired
    := add_neg_cancel a

Theorem multiplication_associative
  Let a, b, c ∈ F.
  Then (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c).
Proof
  Then (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c), as desired
    := mul_assoc a b c

Theorem one_multiplication
  Let a ∈ F.
  Then 1 ⋅ a = a.
Proof
  Then 1 ⋅ a = a, as desired
    := one_mul a

Theorem multiplication_distributes
  Let a, b, c ∈ F.
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c.
Proof
  Then a ⋅ (b + c) = a ⋅ b + a ⋅ c, as desired
    := mul_add a b c

Theorem multiplication_distributes_right
  Let a, b, c ∈ F.
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c.
Proof
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c, as desired
    := add_mul a b c



Theorem real_cast_ne_zero
  Let x ∈ ℝ.
  Suppose x ≠ 0.
  Then (x : F) ≠ 0.
Proof
  Because x ≠ 0, (x : F) ≠ 0, as desired
    := RCLike.ofReal_ne_zero.mpr (‹x ≠ 0›)

variable {I : Type*}

@[junk_condition]
Theorem indexed_positive_real_cast_ne_zero
  Let s : I → ℝ.
  Suppose ∀ i, 0 < s i.
  Let i ∈ I.
  Then (s i : F) ≠ 0.
Proof
  Because ∀ i, 0 < s i, 0 < s i
    := (‹∀ i, 0 < s i›) i
  Then (s i : F) ≠ 0, as desired
    := RCLike.ofReal_ne_zero.mpr this.ne'



Theorem conjugate_zero
  star (0 : F) = 0.
Proof
  Then star (0 : F) = 0, as desired
    := star_zero F

Theorem scalar_square_nonzero
  Let a ∈ F.
  Suppose a ≠ 0.
  Then a ^ 2 ≠ 0.
Proof
  Then a ^ 2 ≠ 0, as desired
    := pow_ne_zero 2 ‹a ≠ 0›

Theorem conjugate_divide
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then star (a / b) = star a / star b.
Proof
  Then star (a / b) = star a / star b, as desired
    := RCLike.conj_div a b

Theorem conjugate_real
  Let a ∈ ℝ.
  Then star (a : F) = (a).
Proof
  Then star (a : F) = a, as desired
    := RCLike.conj_ofReal a

Theorem norm_real
  Let a ∈ ℝ.
  Then ‖(a : F)‖ = |a|.
Proof
  Then ‖(a : F)‖ = |a|, as desired
    := RCLike.norm_ofReal a

Theorem conjugate_times_self
  Let a ∈ F.
  Then star a ⋅ a = (‖a‖) ^ 2.
Proof
  Then star a ⋅ a = (‖a‖) ^ 2, as desired
    := RCLike.conj_mul a

Theorem real_square_zero
  Let a ∈ ℝ.
  Then a ^ 2 = 0 ↔ a = 0.
Proof
  Then a ^ 2 = 0 ↔ a = 0, as desired
    := sq_eq_zero_iff

Theorem scalar_norm_positive
  Let a ∈ F.
  Suppose a ≠ 0.
  Then 0 < ‖a‖.
Proof
  Because a ≠ 0, 0 < ‖a‖, as desired
    := norm_pos_iff.mpr (‹a ≠ 0›)

Theorem real_divide
  Let a, b ∈ ℝ.
  Suppose b ≠ 0.
  Then ((a / b : ℝ)) = (a : F) / (b).
Proof
  Then ((a / b : ℝ)) = (a : F) / b, as desired
    := RCLike.ofReal_div a b

Theorem quotient_square
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then (a / b) ^ 2 = a ^ 2 / b ^ 2.
Proof
  Then (a / b) ^ 2 = a ^ 2 / b ^ 2, as desired
    := div_pow a b 2

Theorem real_absolute_of_nonnegative
  Let a ∈ ℝ.
  Suppose 0 ≤ a.
  Then |a| = a.
Proof
  Then |a| = a, as desired
    := abs_of_nonneg ‹0 ≤ a›

Theorem real_positive_of_nonnegative_nonzero
  Let a ∈ ℝ.
  Suppose 0 ≤ a and a ≠ 0.
  Then 0 < a.
Proof
  Then 0 < a, as desired
    := lt_of_le_of_ne ‹0 ≤ a› ‹a ≠ 0›.symm

Theorem quotient_square_multiply
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then a / b ^ 2 ⋅ b = a / b.
Proof
  Then a / b ^ 2 ⋅ b = a / b, as desired
    := by rw [pow_two, ← div_div, div_mul_cancel₀ _ ‹b ≠ 0›]

Theorem conjugate_subtract
  Let a, b ∈ F.
  Then star (a - b) = star a - star b.
Proof
  Then star (a - b) = star a - star b, as desired
    := star_sub a b

Theorem scalar_multiply_cancel_right
  Let a, b, c ∈ F.
  Suppose c ≠ 0 and a ⋅ c = b ⋅ c.
  Then a = b.
Proof
  Then a = b, as desired
    := mul_right_cancel₀ ‹c ≠ 0› ‹a ⋅ c = b ⋅ c›

Theorem conjugate_fixed_iff_imaginary_zero
  Let a ∈ F.
  Then star a = a ↔ RCLike.im a = 0.
Proof
  Then star a = a ↔ RCLike.im a = 0, as desired
    := RCLike.conj_eq_iff_im

Theorem imaginary_unit_conjugate
  star RCLike.I = -(RCLike.I : F).
Proof
  Then star RCLike.I = -(RCLike.I : F), as desired
    := RCLike.conj_I

Theorem imaginary_unit_cases
  (RCLike.I : F) = 0 ∨ (RCLike.I : F) ⋅ RCLike.I = -1.
Proof
  Then (RCLike.I : F) = 0 ∨ (RCLike.I : F) ⋅ RCLike.I = -1, as desired
    := RCLike.I_mul_I

Theorem conjugate_of_real_case
  Let a ∈ F.
  Suppose (RCLike.I : F) = 0.
  Then star a = a.
Proof
  We have RCLike.im a = 0
    := RCLike.im_eq_zero ‹(RCLike.I : F) = 0› a
  Then star a = a, as desired
    := RCLike.conj_eq_iff_im.mpr this

Theorem complex_imaginary_square
  (RCLike.I : ℂ) ⋅ RCLike.I = -1.
Proof
  Then (RCLike.I : ℂ) ⋅ RCLike.I = -1, as desired
    := _root_.Complex.I_mul_I

Theorem real_cast_injective
  Let r, s ∈ ℝ.
  Then r = (s : F) ↔ r = s.
Proof
  Then r = (s : F) ↔ r = s, as desired
    := RCLike.ofReal_inj

Theorem scalar_product_zero
  Let n ∈ ℕ and a : Fin n → F and z ∈ F.
  Then (∏ k, (z - a k)) = 0 ↔ ∃ k, a k = z.
Proof
  Then (∏ k, (z - a k)) = 0 ↔ ∃ k, a k = z, as desired
    := by
      rw [Finset.prod_eq_zero_iff]
      simp only [Finset.mem_univ, true_and, sub_eq_zero]
      exact exists_congr (fun _ ↦ eq_comm)

Theorem complex_parts_scalars
  star (1 / 2 : ℂ) = 1 / 2 ∧
    star (-Complex.I / 2) = -(-Complex.I / 2) ∧
    Complex.I ⋅ (-Complex.I / 2) = 1 / 2.
Proof
  Then star (1 / 2 : ℂ) = 1 / 2
    := by norm_num [Complex.star_def]
  Then star (-Complex.I / 2) = Complex.I / 2
    := by norm_num [Complex.star_def, map_div₀, map_neg, Complex.conj_I]
  We have Complex.I / 2 = -(-Complex.I / 2)
    := by ring
  Hence star (-Complex.I / 2) = -(-Complex.I / 2)
    := ‹star (-Complex.I / 2) = Complex.I / 2›.trans this
  We have Complex.I ⋅ (-Complex.I / 2) = -(Complex.I ⋅ Complex.I) / 2
    := by ring
  Then Complex.I ⋅ Complex.I = -1
    := _root_.Complex.I_mul_I
  Hence Complex.I ⋅ (-Complex.I / 2) = 1 / 2
    := by rw [‹Complex.I ⋅ (-Complex.I / 2) = -(Complex.I ⋅ Complex.I) / 2›, this]; ring
  Thus star (1 / 2 : ℂ) = 1 / 2 ∧
      star (-Complex.I / 2) = -(-Complex.I / 2) ∧
      Complex.I ⋅ (-Complex.I / 2) = 1 / 2, as desired
    := ⟨‹star (1 / 2 : ℂ) = 1 / 2›, ‹star (-Complex.I / 2) = -(-Complex.I / 2)›, this⟩

Theorem conjugate_negative
  Let a ∈ F.
  Then star (-a) = -star a.
Proof
  Then star (-a) = -star a, as desired
    := star_neg a




open scoped BigOperators Classical

Theorem scalar_norm_nonnegative
  Let a ∈ F.
  Then 0 ≤ ‖a‖.
Proof
  Then 0 ≤ ‖a‖, as desired
    := norm_nonneg a

Theorem scalar_norm_product
  Let a, b ∈ F.
  Then ‖a ⋅ b‖ = ‖a‖ ⋅ ‖b‖.
Proof
  Then ‖a ⋅ b‖ = ‖a‖ ⋅ ‖b‖, as desired
    := norm_mul a b

Theorem scalar_norm_sum
  Let n ∈ ℕ and S : Finset (Fin n) and a : Fin n → F.
  Then ‖∑ k ∈ S, a k‖ ≤ ∑ k ∈ S, ‖a k‖.
Proof
  Then ‖∑ k ∈ S, a k‖ ≤ ∑ k ∈ S, ‖a k‖, as desired
    := norm_sum_le S a

Theorem nonzero_maximal_coordinate
  Let n ∈ ℕ and a : Fin n → F.
  Suppose ∃ k, a k ≠ 0.
  Then ∃ j, 0 < ‖a j‖ ∧ ∀ k, ‖a k‖ ≤ ‖a j‖.
Proof
  Because ∃ k, a k ≠ 0, choose k ∈ Fin n such that a k ≠ 0
    := (‹∃ k, a k ≠ 0›)
  We have (Finset.univ : Finset (Fin n)) is nonempty
    := ⟨k, Finset.mem_univ k⟩
  Define magnitude = fun i ↦ ‖a i‖
  Choose j ∈ Fin n such that j ∈ Finset.univ ∧ ∀ i ∈ Finset.univ, ‖a i‖ ≤ ‖a j‖
    := Finset.exists_max_image Finset.univ magnitude this
  We claim that ∀ i, ‖a i‖ ≤ ‖a j‖
    Let i ∈ Fin n
    Then ‖a i‖ ≤ ‖a j‖, as desired
      := ‹j ∈ Finset.univ ∧ ∀ i ∈ Finset.univ, ‖a i‖ ≤ ‖a j‖›.2 i (by simp)
  We have ∀ i, ‖a i‖ ≤ ‖a j‖, and call this hmax
    := this
  By scalar_norm_positive, 0 < ‖a k‖
    := scalar_norm_positive ‹a k ≠ 0›
  By hmax, 0 < ‖a j‖
    := by linarith [hmax k]
  By hmax, ∃ j, 0 < ‖a j‖ ∧ ∀ k, ‖a k‖ ≤ ‖a j‖, as desired
    := ⟨j, this, hmax⟩

Theorem scalar_sum_except_index
  Let n ∈ ℕ and a : Fin n → F and j ∈ Fin n.
  Then (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), a k) + a j = ∑ k, a k.
Proof
  Then (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), a k) + a j = ∑ k, a k, as desired
    := by rw [Finset.filter_ne']; exact Finset.sum_erase_add _ _ (by simp)

Theorem real_finite_sum_monotone
  Let n ∈ ℕ and S : Finset (Fin n) and a, b : Fin n → ℝ.
  Suppose ∀ k ∈ S, a k ≤ b k.
  Then (∑ k ∈ S, a k) ≤ ∑ k ∈ S, b k.
Proof
  Because ∀ k ∈ S, a k ≤ b k, (∑ k ∈ S, a k) ≤ ∑ k ∈ S, b k, as desired
    := Finset.sum_le_sum (‹∀ k ∈ S, a k ≤ b k›)

Theorem scalar_product_ofFn
  Let n ∈ ℕ and a : Fin n → F and z ∈ F.
  Then ((List.ofFn a).map (fun b ↦ z - b)).prod = ∏ k, (z - a k).
Proof
  Then ((List.ofFn a).map (fun b ↦ z - b)).prod = ∏ k, (z - a k), as desired
    := by rw [List.map_ofFn, List.prod_ofFn]; exact rfl



Theorem product_zero
  Let a, b ∈ F.
  Then a ⋅ b = 0 ↔ a = 0 ∨ b = 0.
Proof
  Then a ⋅ b = 0 ↔ a = 0 ∨ b = 0, as desired
    := mul_eq_zero

Theorem difference_zero
  Let a, b ∈ F.
  Then a - b = 0 ↔ a = b.
Proof
  Then a - b = 0 ↔ a = b, as desired
    := sub_eq_zero

Theorem linear_zero
  Let a, b, z ∈ F.
  Suppose b ≠ 0.
  Then a + b ⋅ z = 0 ↔ z = -a / b.
Proof
  Because b ≠ 0, a + b ⋅ z = 0 ↔ z = -a / b, as desired
    := by rw [add_comm, add_eq_zero_iff_eq_neg, eq_div_iff (‹b ≠ 0›), mul_comm b z]

Theorem outside_finite_set
  Let S : Finset F.
  Then ∃ z : F, z ∉ S.
Proof
  Then ∃ z : F, z ∉ S, as desired
    := Infinite.exists_notMem_finset S

Theorem power_product
  Let z, w ∈ F and n ∈ ℕ.
  Then (z ⋅ w) ^ n = z ^ n ⋅ w ^ n.
Proof
  Then (z ⋅ w) ^ n = z ^ n ⋅ w ^ n
    := mul_pow z w n

Theorem zero_power
  Let n ∈ ℕ.
  Suppose 0 < n.
  Then (0 : F) ^ n = 0.
Proof
  Because 0 < n, (0 : F) ^ n = 0
    := _root_.zero_pow (‹0 < n›).ne'

Theorem multiply_quotient_cancel
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then b ⋅ (a / b) = a.
Proof
  Because b ≠ 0, b ⋅ (a / b) = a
    := mul_div_cancel₀ a (‹b ≠ 0›)

Theorem quotient_multiply_cancel
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then (a / b) ⋅ b = a.
Proof
  Because b ≠ 0, (a / b) ⋅ b = a
    := div_mul_cancel₀ a (‹b ≠ 0›)

Theorem quotient_self
  Let a ∈ F.
  Suppose a ≠ 0.
  Then a / a = 1.
Proof
  Because a ≠ 0, a / a = 1
    := div_self (‹a ≠ 0›)

Theorem quotient_equation
  Let a, b, c ∈ F.
  Suppose c ≠ 0.
  Then a / c = b ↔ a = b ⋅ c.
Proof
  Because c ≠ 0, a / c = b ↔ a = b ⋅ c
    := div_eq_iff (‹c ≠ 0›)

Theorem nonzero_product_cancel
  Let a, b, c ∈ F.
  Suppose a ≠ 0 and a ⋅ b = a ⋅ c.
  Then b = c.
Proof
  Then b = c
    := mul_left_cancel₀ ‹a ≠ 0› ‹a ⋅ b = a ⋅ c›



Theorem scalar_cases
  Let K be ℝ or ℂ.
  Then Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ).
Proof
  We consider the cases (RCLike.I : K) = 0 and RCLike.im (RCLike.I : K) = 1
    := RCLike.I_eq_zero_or_im_I_eq_one
  Case (RCLike.I : K) = 0
    We have Nonempty (K ≃+* ℝ)
      := ⟨RCLike.realRingEquiv this⟩
    Then Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ), as desired
      := Or.inl this
  Case RCLike.im (RCLike.I : K) = 1
    We have Nonempty (K ≃+* ℂ)
      := ⟨RCLike.complexRingEquiv this⟩
    Then Nonempty (K ≃+* ℝ) ∨ Nonempty (K ≃+* ℂ), as desired
      := Or.inr this

section ScalarEquivalences

open scoped BigOperators

Throughout, let K be ℝ or ℂ.
Throughout, let L be ℝ or ℂ.

Theorem scalar_equiv_add
  Let e : K ≃+* L and a, b ∈ K.
  Then e (a + b) = e a + e b.
Proof
  Then e (a + b) = e a + e b, as desired
    := e.map_add a b

Theorem scalar_equiv_mul
  Let e : K ≃+* L and a, b ∈ K.
  Then e (a ⋅ b) = e a ⋅ e b.
Proof
  Then e (a ⋅ b) = e a ⋅ e b, as desired
    := e.map_mul a b

Theorem scalar_equiv_sub
  Let e : K ≃+* L and a, b ∈ K.
  Then e (a - b) = e a - e b.
Proof
  Then e (a - b) = e a - e b, as desired
    := e.map_sub a b

Theorem scalar_equiv_pow
  Let e : K ≃+* L and a ∈ K and n ∈ ℕ.
  Then e (a ^ n) = e a ^ n.
Proof
  Then e (a ^ n) = e a ^ n, as desired
    := e.map_pow a n

Theorem scalar_equiv_zero
  Let e : K ≃+* L.
  Then e 0 = 0.
Proof
  Then e 0 = 0, as desired
    := e.map_zero

Theorem scalar_equiv_one
  Let e : K ≃+* L.
  Then e 1 = 1.
Proof
  Then e 1 = 1, as desired
    := e.map_one

Theorem scalar_equiv_apply_symm
  Let e : K ≃+* L and b ∈ L.
  Then e (e.symm b) = b.
Proof
  Then e (e.symm b) = b, as desired
    := e.apply_symm_apply b

Theorem scalar_equiv_symm_apply
  Let e : K ≃+* L and a ∈ K.
  Then e.symm (e a) = a.
Proof
  Then e.symm (e a) = a, as desired
    := e.symm_apply_apply a

Theorem scalar_equiv_sum
  Let e : K ≃+* L and n ∈ ℕ and a : Fin n → K.
  Then e (∑ i, a i) = ∑ i, e (a i).
Proof
  Then e (∑ i, a i) = ∑ i, e (a i), as desired
    := map_sum e.toAddMonoidHom a Finset.univ

Theorem scalar_equiv_injective
  Let e : K ≃+* L and a, b ∈ K.
  Suppose e a = e b.
  Then a = b.
Proof
  Because e a = e b, a = b, as desired
    := e.injective (‹e a = e b›)

Theorem scalar_equiv_zero_iff
  Let e : K ≃+* L and a ∈ K.
  Then e a = 0 ↔ a = 0.
Proof
  Then e a = 0 ↔ a = 0, as desired
    := e.map_eq_zero_iff

end ScalarEquivalences



Theorem list_linear_product_nonzero
  Let l ∈ List F and a ∈ F.
  Suppose a ∉ l.
  Then (l.map (fun b ↦ a - b)).prod ≠ 0.
Proof
  We claim that 0 ∉ l.map (fun b ↦ a - b)
    Suppose 0 ∈ l.map (fun b ↦ a - b)
    Choose b ∈ F such that b ∈ l ∧ a - b = 0
      := List.mem_map.mp this
    We have a = b
      := _root_.sub_eq_zero.mp ‹b ∈ l ∧ a - b = 0›.2
    We have a ∈ l
      := by rw [this]; exact ‹b ∈ l ∧ a - b = 0›.1
    This is a contradiction
  Then (l.map (fun b ↦ a - b)).prod ≠ 0, as desired
    := List.prod_ne_zero this



open scoped BigOperators

Theorem conjugate_mul
  Let a, b ∈ F.
  Then star (a ⋅ b) = star a ⋅ star b.
Proof
  Then star (a ⋅ b) = star a ⋅ star b, as desired
    := star_mul' a b

Theorem conjugate_involution
  Let a ∈ F.
  Then star (star a) = a.
Proof
  Then star (star a) = a, as desired
    := star_star a

Theorem multiply_conjugate
  Let a ∈ F.
  Then a ⋅ star a = (‖a‖) ^ 2.
Proof
  Then a ⋅ star a = (‖a‖) ^ 2, as desired
    := RCLike.mul_conj a

Theorem real_part_cast
  Let r ∈ ℝ.
  Then RCLike.re (r : F) = r.
Proof
  Then RCLike.re (r : F) = r, as desired
    := RCLike.ofReal_re r

Theorem cast_real_part
  Let z ∈ F.
  Suppose RCLike.im z = 0.
  Then (RCLike.re z) = z.
Proof
  Then (RCLike.re z) = z, as desired
    := by rw [RCLike.ext_iff]; simp [this]

Theorem real_cast_zero
  ((0 : ℝ) : F) = 0.
Proof
  Then ((0 : ℝ) : F) = 0, as desired
    := RCLike.ofReal_zero

Theorem real_cast_eq_zero
  Let r ∈ ℝ.
  Then (r : F) = 0 ↔ r = 0.
Proof
  Then (r : F) = 0 ↔ r = 0, as desired
    := RCLike.ofReal_eq_zero

Theorem real_cast_power
  Let r ∈ ℝ and n ∈ ℕ.
  Then ((r ^ n : ℝ)) = (r : F) ^ n.
Proof
  Then ((r ^ n : ℝ)) = (r : F) ^ n, as desired
    := RCLike.ofReal_pow r n

Theorem real_cast_product
  Let r, s ∈ ℝ.
  Then ((r ⋅ s : ℝ)) = (r : F) ⋅ (s).
Proof
  Then ((r ⋅ s : ℝ)) = (r : F) ⋅ s, as desired
    := RCLike.ofReal_mul r s

Theorem real_cast_sum
  Let r, s ∈ ℝ.
  Then ((r + s : ℝ)) = (r : F) + (s).
Proof
  Then ((r + s : ℝ)) = (r : F) + s, as desired
    := RCLike.ofReal_add r s

Theorem real_cast_negation
  Let r ∈ ℝ.
  Then ((-r : ℝ)) = -(r : F).
Proof
  Then ((-r : ℝ)) = -(r : F), as desired
    := RCLike.ofReal_neg r

Theorem real_cast_subtraction
  Let r, s ∈ ℝ.
  Then ((r - s : ℝ)) = (r : F) - (s).
Proof
  Then ((r - s : ℝ)) = (r : F) - s, as desired
    := RCLike.ofReal_sub r s

Theorem real_cast_finset_sum
  Let A be a set.
  Let s : Finset A and f : A → ℝ.
  Then ((∑ i ∈ s, f i : ℝ) : F) = ∑ i ∈ s, (f i : F).
Proof
  Then ((∑ i ∈ s, f i)) = ∑ i ∈ s, (f i : F), as desired
    := RCLike.ofReal_sum s f

Theorem real_cast_finset_product
  Let A be a set.
  Let s : Finset A and f : A → ℝ.
  Then ((∏ i ∈ s, f i : ℝ) : F) = ∏ i ∈ s, (f i : F).
Proof
  Then ((∏ i ∈ s, f i)) = ∏ i ∈ s, (f i : F), as desired
    := RCLike.ofReal_prod s f

Theorem real_cast_finite_sum
  Let n ∈ ℕ and a : Fin n → ℝ.
  Then ((∑ k, a k)) = ∑ k, (a k : F).
Proof
  Then ((∑ k, a k)) = ∑ k, (a k : F), as desired
    := RCLike.ofReal_sum Finset.univ a

Theorem scalar_norm_zero
  Let a ∈ F.
  Then ‖a‖ = 0 ↔ a = 0.
Proof
  Then ‖a‖ = 0 ↔ a = 0, as desired
    := norm_eq_zero

Theorem real_part_sum
  Let n ∈ ℕ and a : Fin n → F.
  Then RCLike.re (∑ k, a k) = ∑ k, RCLike.re (a k).
Proof
  Then RCLike.re (∑ k, a k) = ∑ k, RCLike.re (a k), as desired
    := map_sum RCLike.re a Finset.univ

Theorem imaginary_part_sum
  Let n ∈ ℕ and a : Fin n → F.
  Then RCLike.im (∑ k, a k) = ∑ k, RCLike.im (a k).
Proof
  Then RCLike.im (∑ k, a k) = ∑ k, RCLike.im (a k), as desired
    := map_sum RCLike.im a Finset.univ

Theorem conjugate_sum
  Let n ∈ ℕ and a : Fin n → F.
  Then star (∑ k, a k) = ∑ k, star (a k).
Proof
  Then star (∑ k, a k) = ∑ k, star (a k), as desired
    := star_sum Finset.univ a

Theorem real_part_product_self
  Let a ∈ F.
  Then RCLike.re (a ⋅ star a) = ‖a‖ ^ 2.
Proof
  Then RCLike.re (a ⋅ star a) = ‖a‖ ^ 2, as desired
    := by rw [multiply_conjugate a, ← RCLike.ofReal_pow, RCLike.ofReal_re]

Theorem imaginary_part_product_self
  Let a ∈ F.
  Then RCLike.im (a ⋅ star a) = 0.
Proof
  Then RCLike.im (a ⋅ star a) = 0, as desired
    := by rw [multiply_conjugate a, ← RCLike.ofReal_pow, RCLike.ofReal_im]

Theorem real_part_zero
  RCLike.re (0 : F) = 0.
Proof
  Then RCLike.re (0 : F) = 0, as desired
    := RCLike.zero_re

Theorem conjugate_neg_one
  star (-1 : F) = -1.
Proof
  Then star (-1 : F) = -1, as desired
    := by rw [star_neg, star_one]

Theorem quotient_multiply_square
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then a / b ^ 2 ⋅ b ^ 2 = a.
Proof
  Then a / b ^ 2 ⋅ b ^ 2 = a, as desired
    := div_mul_cancel₀ a (by simp [this])

Theorem real_cast_two
  ((2 : ℝ) : F) = 2.
Proof
  Then ((2 : ℝ) : F) = 2, as desired
    := RCLike.ofReal_ofNat 2

Theorem scalar_norm_quotient
  Let a, b ∈ F.
  Suppose b ≠ 0.
  Then ‖a / b‖ = ‖a‖ / ‖b‖.
Proof
  Then ‖a / b‖ = ‖a‖ / ‖b‖, as desired
    := norm_div a b

Theorem scalar_norm_power
  Let a ∈ F and n ∈ ℕ.
  Then ‖a ^ n‖ = ‖a‖ ^ n.
Proof
  Then ‖a ^ n‖ = ‖a‖ ^ n, as desired
    := norm_pow a n

Theorem scalar_norm_conjugate
  Let a ∈ F.
  Then ‖star a‖ = ‖a‖.
Proof
  Then ‖star a‖ = ‖a‖, as desired
    := RCLike.norm_conj a

Theorem scalar_norm_real
  Let r ∈ ℝ.
  Suppose 0 ≤ r.
  Then ‖(r : F)‖ = r.
Proof
  Then ‖(r : F)‖ = r, as desired
    := by rw [RCLike.norm_ofReal r, abs_of_nonneg this]

Theorem real_part_le_norm
  Let a ∈ F.
  Then RCLike.re a ≤ ‖a‖.
Proof
  Then RCLike.re a ≤ ‖a‖, as desired
    := RCLike.re_le_norm a

Theorem real_part_add
  Let a, b ∈ F.
  Then RCLike.re (a + b) = RCLike.re a + RCLike.re b.
Proof
  Then RCLike.re (a + b) = RCLike.re a + RCLike.re b, as desired
    := map_add RCLike.re a b

Theorem real_part_conjugate
  Let a ∈ F.
  Then RCLike.re (star a) = RCLike.re a.
Proof
  Then RCLike.re (star a) = RCLike.re a, as desired
    := RCLike.conj_re a

Theorem nonzero_power
  Let a ∈ F and n ∈ ℕ.
  Suppose a ≠ 0.
  Then a ^ n ≠ 0.
Proof
  Then a ^ n ≠ 0, as desired
    := pow_ne_zero n this

Theorem real_part_multiply_real
  Let a ∈ F and r ∈ ℝ.
  Then RCLike.re (a ⋅ r) = RCLike.re a ⋅ r.
Proof
  Then RCLike.re (a ⋅ r) = RCLike.re a ⋅ r, as desired
    := RCLike.re_mul_ofReal a r

Theorem real_of_real_part_equals_norm
  Let a ∈ F.
  Suppose RCLike.re a = ‖a‖.
  Then (RCLike.re a) = a.
Proof
  Then (RCLike.re a) = a, as desired
    := RCLike.re_eq_self_of_le this.symm.le

Theorem real_cast_one
  ((1 : ℝ) : F) = 1.
Proof
  Then ((1 : ℝ) : F) = 1, as desired
    := RCLike.ofReal_one

Theorem normalized_scalar_product
  Let r ∈ ℝ and a ∈ F.
  Suppose r ≠ 0.
  Then (star ((r : F)⁻¹) ⋅ a) ⋅ (r : F)⁻¹ = a / r ^ 2.
Proof
  Then (star ((r : F)⁻¹) ⋅ a) ⋅ (r : F)⁻¹ = a / r ^ 2, as desired
    := by rw [RCLike.star_def, RCLike.conj_inv, RCLike.conj_ofReal]; ring

Theorem norm_inverse_real_cancel
  Let r ∈ ℝ.
  Suppose 0 ≤ r and r ≠ 0.
  Then ‖(r : F)⁻¹‖ ⋅ r = 1.
Proof
  Then ‖(r : F)⁻¹‖ ⋅ r = 1, as desired
    := by rw [norm_inv, scalar_norm_real ‹0 ≤ r›]; exact inv_mul_cancel₀ ‹r ≠ 0›



Theorem real_part_real_mul
  Let b ∈ ℝ and z ∈ F.
  Then RCLike.re (b ⋅ z) = b ⋅ RCLike.re z.
Proof
  Then RCLike.re (b ⋅ z) = b ⋅ RCLike.re z
    := RCLike.re_ofReal_mul b z

Theorem real_part_product_lower_bound
  Let b ∈ ℝ and z ∈ F.
  Then -|b| ⋅ ‖z‖ ≤ b ⋅ RCLike.re z.
Proof
  We have |b ⋅ RCLike.re z| ≤ |b| ⋅ ‖z‖
    := by rw [abs_mul]; nlinarith [RCLike.abs_re_le_norm z, abs_nonneg b]
  Then -|b| ⋅ ‖z‖ ≤ b ⋅ RCLike.re z
    := by linarith [neg_abs_le (b ⋅ RCLike.re z)]

Theorem absolute_square
  Let b ∈ ℝ.
  Then |b| ^ 2 = b ^ 2.
Proof
  Then |b| ^ 2 = b ^ 2
    := sq_abs b

Theorem zero_of_parts
  Let z ∈ F.
  Suppose RCLike.re z = 0 and RCLike.im z = 0.
  Then z = 0.
Proof
  Then z = 0
    := by
      rw [RCLike.ext_iff, RCLike.zero_re, RCLike.zero_im]
      exact ⟨‹RCLike.re z = 0›, ‹RCLike.im z = 0›⟩

Theorem norm_zero
  ‖(0 : F)‖ = 0.
Proof
  Then ‖(0 : F)‖ = 0
    := _root_.norm_zero

Theorem unit_norm_product_conjugate
  Let z ∈ F.
  Suppose ‖z‖ = 1.
  Then z ⋅ star z = 1.
Proof
  We have z ⋅ star z = (‖z‖) ^ 2
    := RCLike.mul_conj z
  Then z ⋅ star z = 1
    := by rw [this, ‹‖z‖ = 1›, RCLike.ofReal_one]; norm_num

Theorem scalar_equal_of_parts
  Let z, w ∈ F.
  Suppose RCLike.re z = RCLike.re w and RCLike.im z = RCLike.im w.
  Then z = w.
Proof
  Then z = w
    := RCLike.ext ‹RCLike.re z = RCLike.re w› ‹RCLike.im z = RCLike.im w›

Theorem conjugate_one
  star (1 : F) = 1.
Proof
  Then star (1 : F) = 1
    := star_one F

Theorem real_cast_parts
  Let a ∈ ℝ.
  Then RCLike.re (a : F) = a ∧ RCLike.im (a : F) = 0.
Proof
  Then RCLike.re (a : F) = a ∧ RCLike.im (a : F) = 0
    := ⟨RCLike.ofReal_re a, RCLike.ofReal_im a⟩

Theorem product_conjugate_square
  Let z ∈ F.
  Then z ⋅ star z = ((‖z‖ ^ 2 : ℝ)).
Proof
  Then z ⋅ star z = ((‖z‖ ^ 2 : ℝ))
    := by rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]

Theorem scalar_inverse_product
  Let a ∈ F.
  Suppose a ≠ 0.
  Then a ⋅ a⁻¹ = 1 ∧ a⁻¹ ⋅ a = 1.
Proof
  Then a ⋅ a⁻¹ = 1 ∧ a⁻¹ ⋅ a = 1
    := ⟨mul_inv_cancel₀ ‹a ≠ 0›, inv_mul_cancel₀ ‹a ≠ 0›⟩

Theorem real_part_one
  RCLike.re (1 : F) = 1.
Proof
  Then RCLike.re (1 : F) = 1
    := RCLike.one_re

Theorem real_nonnegative_factor
  Let a, b ∈ ℝ.
  Suppose 0 ≤ a ⋅ b and 0 < b.
  Then 0 ≤ a.
Proof
  Then 0 ≤ a
    := nonneg_of_mul_nonneg_left ‹0 ≤ a ⋅ b› ‹0 < b›

Theorem imaginary_part_zero
  RCLike.im (0 : F) = 0.
Proof
  Then RCLike.im (0 : F) = 0
    := RCLike.zero_im

section ScalarEquivalences

open scoped BigOperators

Throughout, let K be ℝ or ℂ.

Throughout, let L be ℝ or ℂ.

Theorem scalar_equiv_product
  Let e : K ≃+* L and n ∈ ℕ and a : Fin n → K.
  Then e (∏ i, a i) = ∏ i, e (a i).
Proof
  Then e (∏ i, a i) = ∏ i, e (a i)
    := map_prod e.toMonoidHom a Finset.univ

end ScalarEquivalences

Theorem scalar_cases_preserving_real
  Let K be ℝ or ℂ.
  Then (∃ e : K ≃+* ℝ, ∀ a : ℝ, e.symm a = (a : K)) ∨ Nonempty (K ≃+* ℂ).
Proof
  We consider the cases (RCLike.I : K) = 0 and RCLike.im (RCLike.I : K) = 1
    := RCLike.I_eq_zero_or_im_I_eq_one
  Case (RCLike.I : K) = 0
    Define e = RCLike.realRingEquiv this
    We have ∀ a : ℝ, e.symm a = a
      := fun _ ↦ rfl
    Then (∃ e : K ≃+* ℝ, ∀ a : ℝ, e.symm a = a) ∨ Nonempty (K ≃+* ℂ)
      := Or.inl ⟨e, this⟩
  Case RCLike.im (RCLike.I : K) = 1
    We have Nonempty (K ≃+* ℂ)
      := ⟨RCLike.complexRingEquiv this⟩
    Then (∃ e : K ≃+* ℝ, ∀ a : ℝ, e.symm a = a) ∨ Nonempty (K ≃+* ℂ)
      := Or.inr this

Theorem scalar_nat_power_zero
  Let a ∈ F.
  Then a ^ 0 = 1.
Proof
  Then a ^ 0 = 1
    := pow_zero a

Theorem scalar_nat_power_successor
  Let a ∈ F and n ∈ ℕ.
  Then a ^ (n + 1) = a ^ n ⋅ a.
Proof
  Then a ^ (n + 1) = a ^ n ⋅ a
    := pow_succ a n

Theorem scalar_nat_power_add
  Let a ∈ F and m, n ∈ ℕ.
  Then a ^ (m + n) = a ^ m ⋅ a ^ n.
Proof
  Then a ^ (m + n) = a ^ m ⋅ a ^ n
    := pow_add a m n

Theorem scalar_right_distributivity
  Let a, b, c ∈ F.
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c.
Proof
  Then (a + b) ⋅ c = a ⋅ c + b ⋅ c
    := add_mul a b c



Theorem nonnegative_real_square_root
  Let a ∈ F.
  Suppose RCLike.im a = 0.
  Suppose 0 ≤ RCLike.re a.
  Then (√(RCLike.re a)) ^ 2 = a.
Proof
  We have (RCLike.re a) + (RCLike.im a) ⋅ RCLike.I = a
    := RCLike.re_add_im a
  We have (RCLike.re a) = a using zero_mul
    := by
      rw [‹RCLike.im a = 0›, RCLike.ofReal_zero, zero_mul, add_zero] at this
      exact this
  We have √(RCLike.re a) ^ 2 = RCLike.re a
    := Real.sq_sqrt ‹0 ≤ RCLike.re a›
  Then (√(RCLike.re a)) ^ 2 = a, as desired
    := by rw [← RCLike.ofReal_pow, this]; exact ‹(RCLike.re a : F) = a›

Theorem nonnegative_real_square_injective
  Let x, y ∈ ℝ.
  Suppose 0 ≤ x and 0 ≤ y.
  Suppose x ^ 2 = (y : F) ^ 2.
  Then x = y.
Proof
  We have RCLike.re ((x : F) ^ 2) = RCLike.re ((y : F) ^ 2)
    := congrArg RCLike.re ‹(x : F) ^ 2 = y ^ 2›
  Hence x ^ 2 = y ^ 2
    := by rw [RCLike.re_ofReal_pow, RCLike.re_ofReal_pow] at this; exact this
  Thus x = y, as desired
    := by nlinarith

Theorem decreasing_nonnegative_square_counts_unique
  Let n ∈ ℕ and s, t : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ s k.
  Suppose ∀ k, 0 ≤ t k.
  Suppose ∀ i j, i ≤ j → s j ≤ s i.
  Suppose ∀ i j, i ≤ j → t j ≤ t i.
  Suppose ∀ a : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = a)).card =
    (Finset.univ.filter (fun k ↦ (t k) ^ 2 = a)).card.
  Then s = t.
Proof
  Define f = fun k : Fin n ↦ s k ^ 2
  Define g = fun k : Fin n ↦ t k ^ 2
  We claim that (∀ i j, i ≤ j → f j ≤ f i)
    Let i, j ∈ Fin n
    Suppose i ≤ j
    Because i ≤ j ∧ (∀ a b, a ≤ b → s b ≤ s a),
        s j ^ 2 ≤ s i ^ 2, since ∀ k, 0 ≤ s k
      := by nlinarith [(‹∀ k, 0 ≤ s k›) i, (‹∀ k, 0 ≤ s k›) j, ‹i ≤ j ∧ (∀ a b, a ≤ b → s b ≤ s a)›.2 i j ‹i ≤ j ∧ (∀ a b, a ≤ b → s b ≤ s a)›.1]
  We claim that (∀ i j, i ≤ j → g j ≤ g i)
    Let i, j ∈ Fin n
    Suppose i ≤ j
    Because i ≤ j ∧ (∀ a b, a ≤ b → t b ≤ t a),
        t j ^ 2 ≤ t i ^ 2, since ∀ k, 0 ≤ t k
      := by nlinarith [(‹∀ k, 0 ≤ t k›) i, (‹∀ k, 0 ≤ t k›) j, ‹i ≤ j ∧ (∀ a b, a ≤ b → t b ≤ t a)›.2 i j ‹i ≤ j ∧ (∀ a b, a ≤ b → t b ≤ t a)›.1]
  We claim that (∀ r : ℝ, (Finset.univ.filter (fun k ↦ f k = r)).card =
      (Finset.univ.filter (fun k ↦ g k = r)).card)
    Let r ∈ ℝ
    Because ∀ a : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = a)).card = (Finset.univ.filter (fun k ↦ (t k) ^ 2 = a)).card, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = (r : F))).card =
        (Finset.univ.filter (fun k ↦ (t k : F) ^ 2 = r)).card
      := (‹∀ a : F, (Finset.univ.filter (fun k ↦ (s k) ^ 2 = a)).card = (Finset.univ.filter (fun k ↦ (t k) ^ 2 = a)).card›) r
    Hence (Finset.univ.filter (fun k ↦ f k = r)).card =
        (Finset.univ.filter (fun k ↦ g k = r)).card, as desired
      := by simp only [← RCLike.ofReal_pow, RCLike.ofReal_inj] at this; exact this
  By Arta.Almanac.FiniteSets.descending_equal_of_fiber_cards, f = g
    := Arta.Almanac.FiniteSets.descending_equal_of_fiber_cards
      ‹∀ i j, i ≤ j → f j ≤ f i› ‹∀ i j, i ≤ j → g j ≤ g i› this
  We claim that (∀ k, s k = t k)
    Let k ∈ Fin n
    We have s k ^ 2 = t k ^ 2
      := congrFun ‹f = g› k
    Because (∀ j, 0 ≤ s j) ∧ (∀ j, 0 ≤ t j),
        s k = t k, since s k ^ 2 = t k ^ 2
      := by nlinarith [‹(∀ j, 0 ≤ s j) ∧ (∀ j, 0 ≤ t j)›.1 k, ‹(∀ j, 0 ≤ s j) ∧ (∀ j, 0 ≤ t j)›.2 k]
  Thus s = t, as desired
    := funext this

Theorem real_square_eq_zero
  Let x ∈ ℝ.
  Then (x : F) ^ 2 = 0 ↔ x = 0.
Proof
  Then (x : F) ^ 2 = 0 ↔ x = 0, as desired
    := by simp only [sq_eq_zero_iff, RCLike.ofReal_eq_zero]

Theorem real_one_squared
  ((1 : ℝ) : F) ^ 2 = 1.
Proof
  Then ((1 : ℝ) : F) ^ 2 = 1, as desired
    := by rw [RCLike.ofReal_one]; ring

Theorem nonnegative_positive_zero_counts
  Let n ∈ ℕ and s : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ s k.
  Then (Finset.univ.filter (fun k ↦ 0 < s k)).card +
    (Finset.univ.filter (fun k ↦ s k = 0)).card = n.
Proof
  Define P = fun k : Fin n ↦ 0 < s k
  Define Z = fun k : Fin n ↦ s k = 0
  Define N = fun k : Fin n ↦ ¬ P k
  We claim that (∀ k, ¬ P k ↔ Z k)
    Let k ∈ Fin n
    First suppose ¬ P k
      Because ∀ k, 0 ≤ s k, s k = 0, as desired
        := by linarith [(‹∀ k, 0 ≤ s k›) k]
    Conversely, suppose Z k
      We have s k = 0
        := ‹Z k›
      Then ¬ P k, as desired
        := by simp only [P]; linarith
  We have Finset.univ.filter N = Finset.univ.filter Z
    := Finset.filter_congr (fun k _ ↦ this k)
  We have (Finset.univ.filter P).card + (Finset.univ.filter N).card = (Finset.univ : Finset (Fin n)).card
                                                                      := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
                                                                    = n
                                                                      := Finset.card_fin n
  Then (Finset.univ.filter P).card + (Finset.univ.filter Z).card = n, as desired
    := by rw [← ‹Finset.univ.filter N = Finset.univ.filter Z›]; exact this

Theorem conjugate_real_inverse
  Let x ∈ ℝ.
  Suppose (x : F) ≠ 0.
  Then star ((x : F)⁻¹) = (x : F)⁻¹.
Proof
  Then star ((x : F)⁻¹) = (x : F)⁻¹, as desired
    := by rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal]

Theorem inverse_square_normalization
  Let a ∈ F.
  Suppose a ≠ 0.
  Then a⁻¹ ⋅ (a⁻¹ ⋅ (a ^ 2 ⋅ 1)) = 1.
Proof
  We have a⁻¹ ⋅ (a⁻¹ ⋅ (a ^ 2 ⋅ 1)) = (a ⋅ a⁻¹) ⋅ (a ⋅ a⁻¹)
    := by ring
  Because a ≠ 0, a ⋅ a⁻¹ = 1
    := mul_inv_cancel₀ (‹a ≠ 0›)
  Then a⁻¹ ⋅ (a⁻¹ ⋅ (a ^ 2 ⋅ 1)) = 1, as desired
    := by rw [‹a⁻¹ ⋅ (a⁻¹ ⋅ (a ^ 2 ⋅ 1)) = (a ⋅ a⁻¹) ⋅ (a ⋅ a⁻¹)›, this]; ring

Theorem cancel_outer_inverse
  Let a, b ∈ F.
  Suppose a ≠ 0.
  Then (a ⋅ b) ⋅ a⁻¹ = b.
Proof
  We have (a ⋅ b) ⋅ a⁻¹ = (a ⋅ a⁻¹) ⋅ b
    := by ring
  Because a ≠ 0, a ⋅ a⁻¹ = 1
    := mul_inv_cancel₀ (‹a ≠ 0›)
  Then (a ⋅ b) ⋅ a⁻¹ = b, as desired
    := by rw [‹(a ⋅ b) ⋅ a⁻¹ = (a ⋅ a⁻¹) ⋅ b›, this]; ring

Theorem nonzero_mul_eq_zero
  Let a, b ∈ F.
  Suppose a ≠ 0.
  Suppose a ⋅ b = 0.
  Then b = 0.
Proof
  Because a ⋅ b = 0, b = 0, since a ≠ 0
    := (mul_eq_zero.mp (‹a ⋅ b = 0›)).resolve_left (‹a ≠ 0›)

Theorem norm_real_mul_squared
  Let x ∈ ℝ and a ∈ F.
  Then ‖(x) ⋅ a‖ ^ 2 = x ^ 2 ⋅ ‖a‖ ^ 2.
Proof
  Then ‖(x) ⋅ a‖ ^ 2 = x ^ 2 ⋅ ‖a‖ ^ 2, as desired
    := by rw [norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

Theorem real_square_real_part
  Let x ∈ ℝ.
  Then RCLike.re ((x : F) ^ 2) = x ^ 2.
Proof
  Then RCLike.re ((x : F) ^ 2) = x ^ 2, as desired
    := RCLike.re_ofReal_pow x 2

Theorem real_square_conjugate_product
  Let x ∈ ℝ and a ∈ F.
  Then RCLike.re (x ^ 2 ⋅ (a ⋅ star a)) = x ^ 2 ⋅ ‖a‖ ^ 2.
Proof
  Then RCLike.re (x ^ 2 ⋅ (a ⋅ star a)) = x ^ 2 ⋅ ‖a‖ ^ 2, as desired
    := by rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

Theorem scaled_norm_square_divide
  Let x ∈ ℝ.
  Suppose 0 < x.
  Let a ∈ F.
  Then ‖(x) ⋅ a‖ ^ 2 / x ^ 2 = ‖a‖ ^ 2.
Proof
  Because 0 < x, x ^ 2 ≠ 0
    := pow_ne_zero 2 (‹0 < x›).ne'
  By norm_real_mul_squared, ‖(x) ⋅ a‖ ^ 2 / x ^ 2 = ‖a‖ ^ 2, as desired
    := by rw [norm_real_mul_squared]; exact mul_div_cancel_left₀ _ this

Theorem norm_divide_real_squared
  Let x ∈ ℝ.
  Suppose 0 < x.
  Let a ∈ F.
  Then ‖a / x‖ ^ 2 = ‖a‖ ^ 2 / x ^ 2.
Proof
  Because 0 < x, 0 ≤ x
    := le_of_lt (‹0 < x›)
  By scalar_norm_real, ‖a / x‖ ^ 2 = ‖a‖ ^ 2 / x ^ 2, as desired
    := by rw [norm_div, scalar_norm_real this, div_pow]



Theorem zero_of_power_zero
  Let a ∈ F and n ∈ ℕ.
  Suppose a ^ n = 0.
  Then a = 0.
Proof
  Then a = 0, as desired
    := eq_zero_of_pow_eq_zero ‹a ^ n = 0›



Theorem natural_cast_ne_zero
  Let n ∈ ℕ.
  Suppose n ≠ 0.
  Then (n : F) ≠ 0.
Proof
  Then (n : F) ≠ 0
    := Nat.cast_ne_zero.mpr ‹n ≠ 0›



Theorem equal_negative_iff_zero
  Let a ∈ F.
  Then a = -a ↔ a = 0.
Proof
  Then a = -a ↔ a = 0, as desired
    := CharZero.eq_neg_self_iff



Theorem product_real_nonnegative
  Let n ∈ ℕ and a : Fin n → F.
  Suppose ∀ k, RCLike.im (a k) = 0 ∧ 0 ≤ RCLike.re (a k).
  Then RCLike.im (∏ k, a k) = 0 ∧ 0 ≤ RCLike.re (∏ k, a k).
Proof
  Define nonnegative = fun z : F ↦ RCLike.im z = 0 ∧ 0 ≤ RCLike.re z
  We claim that (∀ z w : F, nonnegative z → nonnegative w → nonnegative (z ⋅ w))
    Let z, w ∈ F
    Suppose nonnegative z
    Suppose nonnegative w
    We have RCLike.im (z ⋅ w) = 0
      := by simp only [RCLike.mul_im, ‹nonnegative z›.1, ‹nonnegative w›.1,
        mul_zero, zero_mul, add_zero]
    We have 0 ≤ RCLike.re (z ⋅ w)
      := by
        simp only [RCLike.mul_re, ‹nonnegative z›.1, ‹nonnegative w›.1, mul_zero, sub_zero]
        exact mul_nonneg ‹nonnegative z›.2 ‹nonnegative w›.2
    Hence nonnegative (z ⋅ w)
      := ⟨‹RCLike.im (z ⋅ w) = 0›, this⟩
  We have nonnegative 1
    := ⟨RCLike.one_im, by rw [RCLike.one_re]; exact zero_le_one⟩
  We claim that (∀ m : ℕ, ∀ b : Fin m → F, (∀ k, nonnegative (b k)) → nonnegative (∏ k, b k)),
      and call this products
    Let m ∈ ℕ
    We use induction on m
    Case 0
      Let b : Fin 0 → F
      Suppose ∀ k, nonnegative (b k)
      Then nonnegative (∏ k, b k), as desired
        := by rw [Fin.prod_univ_zero]; exact ‹nonnegative (1 : F)›
    Case m + 1
      Let b : Fin (m + 1) → F
      Suppose ∀ k, nonnegative (b k), and call this each
      By each, nonnegative (b 0), and call this first
        := each 0
      By the induction hypothesis, nonnegative (∏ k : Fin m, b k.succ)
        := ‹∀ b : Fin m → F, (∀ k, nonnegative (b k)) → nonnegative (∏ k, b k)›
          (fun k ↦ b k.succ) (fun k ↦ each k.succ)
      Then nonnegative (∏ k, b k), as desired using first
        := by
          rw [Fin.prod_univ_succ]
          exact ‹∀ z w : F, nonnegative z → nonnegative w → nonnegative (z ⋅ w)› (b 0) _ first this
  The desired result follows from products
    := products n a (‹∀ k, RCLike.im (a k) = 0 ∧ 0 ≤ RCLike.re (a k)›)

Theorem conjugate_integer
  Let a ∈ ℤ.
  Then star (a : F) = a.
Proof
  We have ((a : ℝ) : F) = a, and call this realInteger
    := RCLike.ofReal_intCast a
  By conjugate_real, star ((a : ℝ) : F) = ((a : ℝ) : F)
    := conjugate_real (F := F) (a := (a : ℝ))
  The desired result follows from this and realInteger
    := by rw [realInteger] at this; exact this

Theorem finite_conjugate_sum
  Let X be a set.
  Suppose Fintype X.
  Let f : X → F.
  Then star (∑ x, f x) = ∑ x, star (f x).
Proof
  By conjugate_zero, star (0 : F) = 0
    := conjugate_zero (F := F)
  By conjugate_add, ∀ a b : F, star (a + b) = star a + star b
    := fun a b ↦ conjugate_add (a := a) (b := b)
  The desired result follows from Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map (S := Finset.univ)
      (f := fun z : F ↦ star z) (g := f) ‹star (0 : F) = 0›
      ‹∀ a b : F, star (a + b) = star a + star b›

Theorem conjugate_product
  Let n ∈ ℕ and f : Fin n → F.
  Then star (∏ k, f k) = ∏ k, star (f k).
Proof
  By conjugate_one, star (1 : F) = 1
    := conjugate_one (F := F)
  By conjugate_mul, ∀ a b : F, star (a ⋅ b) = star a ⋅ star b
    := fun a b ↦ conjugate_mul (a := a) (b := b)
  By Arta.Almanac.FiniteSums.list_product_map,
      ((List.ofFn f).map star).prod = star (List.ofFn f).prod
    := Arta.Almanac.FiniteSums.list_product_map
      (f := fun z : F ↦ star z) (l := List.ofFn f) ‹star (1 : F) = 1›
      ‹∀ a b : F, star (a ⋅ b) = star a ⋅ star b›
  Hence star (∏ k, f k) = ∏ k, star (f k)
    := by simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def] at this; exact this.symm

Theorem nonnegative_product_squares
  Let n ∈ ℕ and s : Fin n → ℝ.
  Suppose ∀ k, 0 ≤ s k.
  Then 0 ≤ ∏ k, s k ∧
    RCLike.re (∏ k, (s k : F) ^ 2) = (∏ k, s k) ^ 2.
Proof
  Because ∀ k, 0 ≤ s k, 0 ≤ ∏ k, s k
    := Finset.prod_nonneg (fun k _ ↦ (‹∀ k, 0 ≤ s k›) k)
  We have RCLike.re (∏ k, (s k : F) ^ 2) = (∏ k, s k) ^ 2
    := by rw [← Finset.prod_pow]; simp only [← RCLike.ofReal_prod, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  Hence 0 ≤ ∏ k, s k ∧ RCLike.re (∏ k, (s k : F) ^ 2) = (∏ k, s k) ^ 2
    := ⟨‹0 ≤ ∏ k, s k›, this⟩

Theorem scalar_norm_finite_product
  Let n ∈ ℕ and a : Fin n → F.
  Then ‖∏ k, a k‖ = ∏ k, ‖a k‖.
Proof
  We have ‖(1 : F)‖ = 1
    := norm_one
  By scalar_norm_product, ∀ x y : F, ‖x ⋅ y‖ = ‖x‖ ⋅ ‖y‖
    := fun x y ↦ scalar_norm_product (a := x) (b := y)
  By Arta.Almanac.FiniteSums.list_product_map,
      ((List.ofFn a).map (fun z ↦ ‖z‖)).prod = ‖(List.ofFn a).prod‖
    := Arta.Almanac.FiniteSums.list_product_map
      (f := fun z : F ↦ ‖z‖) (l := List.ofFn a) ‹‖(1 : F)‖ = 1›
      ‹∀ x y : F, ‖x ⋅ y‖ = ‖x‖ ⋅ ‖y‖›
  Hence ‖∏ k, a k‖ = ∏ k, ‖a k‖
    := by simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def] at this; exact this.symm

Theorem complex_scalar_embedding
  ∃ f : F →+* ℂ, f is injective ∧ ∀ x : ℝ, f x = (x).
Proof
  We consider the cases (RCLike.I : F) = 0 and RCLike.im (RCLike.I : F) = 1
    := RCLike.I_eq_zero_or_im_I_eq_one
  Case (RCLike.I : F) = 0
    Choose f ∈ F →+* ℂ such that ∀ a, f a = (RCLike.re a), and call this embedding
      := ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv this).toRingHom, fun _ ↦ rfl⟩
    We have f is injective
      := f.injective
    We claim that (∀ x : ℝ, f x = x)
      Let x ∈ ℝ
      By embedding, f x = x
        := by rw [embedding, RCLike.ofReal_re]
    Take f
    Hence f is injective ∧ ∀ x : ℝ, f x = x
      := ⟨‹Function.Injective f›, this⟩
  Case RCLike.im (RCLike.I : F) = 1
    Choose f ∈ F →+* ℂ such that ∀ a, f a = (RCLike.re a) + (RCLike.im a) ⋅ Complex.I,
        and call this embedding
      := ⟨(RCLike.complexRingEquiv this).toRingHom, fun _ ↦ rfl⟩
    We have f is injective
      := f.injective
    We claim that (∀ x : ℝ, f x = x)
      Let x ∈ ℝ
      By embedding, f x = x
        := by rw [embedding, RCLike.ofReal_re, RCLike.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero]
    Take f
    Hence f is injective ∧ ∀ x : ℝ, f x = x
      := ⟨‹Function.Injective f›, this⟩

Theorem scalar_embedding_zero
  Let f : F →+* ℂ.
  Then f 0 = 0.
Proof
  We have f 0 + f 0 = f 0
    := by rw [← f.map_add, add_zero]
  This implies that f 0 + f 0 = f 0 + 0
    := by rw [this, add_zero]
  Hence f 0 = 0
    := add_left_cancel this

Theorem scalar_embedding_multiply
  Let f : F →+* ℂ and a, b ∈ F.
  Then f (a ⋅ b) = f a ⋅ f b.
Proof
  Clearly f (a ⋅ b) = f a ⋅ f b
    := f.map_mul a b

Theorem scalar_embedding_subtract
  Let f : F →+* ℂ and a, b ∈ F.
  Then f (a - b) = f a - f b.
Proof
  We have f (a - b) + f b = f a
    := by rw [← f.map_add, sub_add_cancel]
  Hence f (a - b) = f a - f b
    := eq_sub_of_add_eq this

Theorem scalar_embedding_power
  Let f : F →+* ℂ and a ∈ F and n ∈ ℕ.
  Then f (a ^ n) = f a ^ n.
Proof
  We use induction on n
  Case 0
    Then f (a ^ 0) = f a ^ 0
      := by simp only [pow_zero, f.map_one]
  Case n + 1
    By scalar_embedding_multiply, f (a ^ (n + 1)) = f (a ^ n) ⋅ f a
      := by rw [pow_succ, scalar_embedding_multiply]
    The desired result follows from this and the induction hypothesis
      := by rw [this, ‹f (a ^ n) = f a ^ n›, pow_succ]

Theorem scalar_embedding_integer
  Let f : F →+* ℂ and a ∈ ℤ.
  Then f a = (a).
Proof
  We claim that ∀ n : ℕ, f (n : F) = (n : ℂ), and call this naturalValues
    Let n ∈ ℕ
    We use induction on n
    Case 0
      The desired result follows from scalar_embedding_zero
        := by simp only [Nat.cast_zero, scalar_embedding_zero]
    Case n + 1
      We have f ((n + 1 : ℕ) : F) = f (n : F) + 1
        := by simp only [Nat.cast_add, Nat.cast_one, f.map_add, f.map_one]
      The desired result follows from this and the induction hypothesis
        := by rw [this, ‹f (n : F) = (n : ℂ)›, Nat.cast_add, Nat.cast_one]
  We consider the cases of 0 ≤ a
  Case 0 ≤ a
    Choose k ∈ ℕ such that a = (k : ℤ)
      := Int.eq_ofNat_of_zero_le ‹0 ≤ a›
    Substituting (k : ℤ) for a
    The desired result follows from naturalValues
      := by simp only [Int.cast_natCast]; exact naturalValues k
  Case ¬ 0 ≤ a
    We have a < 0
      := lt_of_not_ge ‹¬ 0 ≤ a›
    Choose k ∈ ℕ such that a = -((k + 1 : ℕ) : ℤ)
      := Int.eq_negSucc_of_lt_zero this
    We have (a : F) = 0 - ((k + 1 : ℕ) : F)
      := by rw [‹a = -((k + 1 : ℕ) : ℤ)›, Int.cast_neg, Int.cast_natCast, zero_sub]
    We have f (a : F) = 0 - f ((k + 1 : ℕ) : F) using scalar_embedding_subtract and scalar_embedding_zero
      := by rw [this, scalar_embedding_subtract, scalar_embedding_zero]
    The desired result follows from this and naturalValues
      := by rw [this, naturalValues, ‹a = -((k + 1 : ℕ) : ℤ)›, Int.cast_neg, Int.cast_natCast, zero_sub]

Theorem scalar_embedding_sum
  Let I be a set.
  Suppose Fintype I.
  Let f : F →+* ℂ and a : I → F.
  Then f (∑ i, a i) = ∑ i, f (a i).
Proof
  By scalar_embedding_zero, f 0 = 0
    := scalar_embedding_zero (f := f)
  We have ∀ x y : F, f (x + y) = f x + f y
    := f.map_add
  The desired result follows from Arta.Almanac.FiniteSums.sum_map
    := Arta.Almanac.FiniteSums.sum_map (S := Finset.univ)
      (f := fun z : F ↦ f z) (g := a) ‹f 0 = 0›
      ‹∀ x y : F, f (x + y) = f x + f y›

Theorem scalar_embedding_product
  Let I be a set.
  Suppose Fintype I.
  Let f : F →+* ℂ and a : I → F.
  Then f (∏ i, a i) = ∏ i, f (a i).
Proof
  Let e = (Fintype.equivFin I).symm
  By Arta.Almanac.FiniteSums.product_reindex, (∏ k, a (e k)) = ∏ i, a i, and call this sourceProducts
    := Arta.Almanac.FiniteSums.product_reindex e a
  By Arta.Almanac.FiniteSums.product_reindex, (∏ k, f (a (e k))) = ∏ i, f (a i), and call this imageProducts
    := Arta.Almanac.FiniteSums.product_reindex e (fun i ↦ f (a i))
  By Arta.Almanac.FiniteSums.list_product_map and scalar_embedding_multiply,
      ((List.ofFn (fun k ↦ a (e k))).map f).prod = f (List.ofFn (fun k ↦ a (e k))).prod
    := Arta.Almanac.FiniteSums.list_product_map
      (f := fun z : F ↦ f z) (l := List.ofFn (fun k ↦ a (e k))) f.map_one
      (fun x y ↦ scalar_embedding_multiply (f := f) (a := x) (b := y))
  The desired result follows from this, sourceProducts and imageProducts
    := by
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def] at this
      rw [sourceProducts, imageProducts] at this
      exact this.symm

Theorem scalar_embedding_combination
  Let f : F →+* ℂ and m, n ∈ ℕ and a : Fin m → F and v : Fin m → Fin n → F and j ∈ Fin n.
  Then f ((∑ i, a i • v i) j) = ∑ i, f (a i) ⋅ f (v i j).
Proof
  We have (∑ i, a i • v i) j = ∑ i, a i ⋅ v i j
    := Finset.sum_apply j Finset.univ (fun i ↦ a i • v i)
  We have f ((∑ i, a i • v i) j) = ∑ i, f (a i ⋅ v i j)
    := by rw [this]; exact map_sum f _ Finset.univ
  We claim that (∀ i, f (a i ⋅ v i j) = f (a i) ⋅ f (v i j))
    Let i ∈ Fin m
    The desired result follows from scalar_embedding_multiply
      := scalar_embedding_multiply f _ _
  Hence f ((∑ i, a i • v i) j) = ∑ i, f (a i) ⋅ f (v i j)
    := by
      rw [‹f ((∑ i, a i • v i) j) = ∑ i, f (a i ⋅ v i j)›]
      exact Finset.sum_congr rfl (fun i _ ↦ this i)

-- BEGIN scope plumbing (generated by scripts/c2/scope_migrate.py; edit there)
arta_plumbing "the classes of Mathlib.Analysis.Normed.Field.Basic"
  classes in Mathlib.Analysis.Normed.Field.Basic
arta_plumbing "the classes of Mathlib.Analysis.Normed.Ring.Basic"
  classes in Mathlib.Analysis.Normed.Ring.Basic
arta_plumbing "the classes of Mathlib.Analysis.RCLike.Basic"
  classes in Mathlib.Analysis.RCLike.Basic
arta_plumbing "Prop-valued instances"
  NormMulClass.toNoZeroDivisors, NormedDivisionRing.toNormMulClass, RCLike.charZero_rclike
arta_plumbing "data that holds proofs"
  RingEquiv.symm
arta_plumbing "decision procedures"
  RCLike.toDecidableEq
-- END scope plumbing

end Arta.Almanac.RealOrComplex
