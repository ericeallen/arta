import ArtaReader.Almanac.PolynomialFunctions.Degree

/-!
Coefficient constructions for monic polynomial functions over an infinite field.
Products use finite convolution, and cancellation of equal leading coefficients
lowers degree. No factorization theorem is assumed.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree
attribute [local phrase "p is a polynomial"] PolynomialFunction
attribute [local phrase "p is monic"] monic

variable {F : Type*}
Throughout, suppose _root_.Field F.

Theorem scalar_convolution
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Let κ : (Fin (m + 1) × Fin (n + 1)) → Fin (m + n + 1).
  Suppose ∀ ij, (κ ij).val = ij.1.val + ij.2.val.
  Let z ∈ F.
  Then (∑ k, (∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2) ⋅ z ^ k.val) =
    (∑ i, a i ⋅ z ^ i.val) ⋅ (∑ j, b j ⋅ z ^ j.val).
Proof
  Define h = fun k : Fin (m + n + 1) ↦ fun r : F ↦ r ⋅ z ^ k.val
  We have ∀ k r, h k r = r ⋅ z ^ k.val
    := fun _ _ ↦ rfl
  We claim that (∀ k : Fin (m + n + 1), h k 0 = 0)
    Let k ∈ Fin (m + n + 1)
    Then h k 0 = 0
      := by
        rw [‹∀ k r, h k r = r ⋅ z ^ k.val›, zero_mul]
  We claim that (∀ k : Fin (m + n + 1), ∀ r s : F, h k (r + s) = h k r + h k s)
    Let k ∈ Fin (m + n + 1)
    Let r, s ∈ F
    Then h k (r + s) = h k r + h k s
      := by
        simp only [‹∀ k r, h k r = r ⋅ z ^ k.val›, add_mul]
  We claim that (∀ ij : Fin (m + 1) × Fin (n + 1),
      (a ij.1 ⋅ b ij.2) ⋅ z ^ (κ ij).val =
      (a ij.1 ⋅ z ^ ij.1.val) ⋅ (b ij.2 ⋅ z ^ ij.2.val))
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    Because ∀ ij, (κ ij).val = ij.1.val + ij.2.val, (a ij.1 ⋅ b ij.2) ⋅ z ^ (κ ij).val =
        (a ij.1 ⋅ z ^ ij.1.val) ⋅ (b ij.2 ⋅ z ^ ij.2.val)
      := by
        rw [(‹∀ ij, (κ ij).val = ij.1.val + ij.2.val›) ij, pow_add]; ring
  By sum_mapped_fibers,
      (∑ k, (∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2) ⋅ z ^ k.val)
      = ∑ ij : Fin (m + 1) × Fin (n + 1), (a ij.1 ⋅ b ij.2) ⋅ z ^ (κ ij).val
        := sum_mapped_fibers Finset.univ κ (fun ij ↦ a ij.1 ⋅ b ij.2) (h := h)
          ‹∀ k : Fin (m + n + 1), h k 0 = 0›
          ‹∀ k : Fin (m + n + 1), ∀ r s : F, h k (r + s) = h k r + h k s›
      = ∑ ij : Fin (m + 1) × Fin (n + 1),
          (a ij.1 ⋅ z ^ ij.1.val) ⋅ (b ij.2 ⋅ z ^ ij.2.val) using sum_equal
        := sum_equal (S := Finset.univ) (fun ij _ ↦ ‹∀ ij : Fin (m + 1) × Fin (n + 1),
          (a ij.1 ⋅ b ij.2) ⋅ z ^ (κ ij).val =
          (a ij.1 ⋅ z ^ ij.1.val) ⋅ (b ij.2 ⋅ z ^ ij.2.val)› ij)
      = ∑ i, ∑ j, (a i ⋅ z ^ i.val) ⋅ (b j ⋅ z ^ j.val) using sum_over_product
        := sum_over_product _
      = (∑ i, a i ⋅ z ^ i.val) ⋅ (∑ j, b j ⋅ z ^ j.val), as desired using product_of_sums
        := (product_of_sums _ _).symm

Theorem polynomial_representation_has_degree
  Let p ∈ F → F and n ∈ ℕ and a ∈ Fin (n + 1) → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Suppose ∃ i, a i ≠ 0.
  Then ∃ m : ℕ, p has degree m.
Proof
  Define nonzero = fun j : Fin (n + 1) ↦ a j ≠ 0
  Choose t ∈ Fin (n + 1) such that a t ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ t using greatest_finite_index
    := greatest_finite_index (P := nonzero) ‹∃ i, a i ≠ 0›
  Define embed = fun i : Fin (t.val + 1) ↦
    (⟨i.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) t.isLt⟩ : Fin (n + 1))
  Define b = fun i : Fin (t.val + 1) ↦ a (embed i)
  We have embed (Fin.last t.val) = t
    := Fin.ext rfl
  Hence b (Fin.last t.val) ≠ 0
    := by
      simp only [b, this]
      exact ‹a t ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ t›.1
  We claim that ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val
    Let z ∈ F
    Define f = fun i : Fin (n + 1) ↦ a i ⋅ z ^ i.val
    Define g = fun j : Fin (t.val + 1) ↦ b j ⋅ z ^ j.val
    We claim that ∀ i : Fin (n + 1), t.val + 1 ≤ i.val → f i = 0
      Let i ∈ Fin (n + 1)
      Suppose t.val + 1 ≤ i.val
      We claim that a i = 0
        Suppose not
        We have i ≤ t
          := ‹a t ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ t›.2 i ‹a i ≠ 0›
        This is a contradiction
      Then f i = 0
        := by simp only [f, this, zero_mul]
    We claim that ∀ j : Fin (t.val + 1), n + 1 ≤ j.val → g j = 0
      Let j ∈ Fin (t.val + 1)
      Suppose n + 1 ≤ j.val
      We have j.val < t.val + 1
        := j.isLt
      We have t.val < n + 1
        := t.isLt
      Hence t.val + 1 ≤ n + 1
        := Nat.succ_le_of_lt this
      Hence j.val < n + 1
        := Nat.lt_of_lt_of_le ‹j.val < t.val + 1› this
      Then ¬ (n + 1 ≤ j.val), a contradiction
        := Nat.not_le.mpr this
    We claim that ∀ i : Fin (n + 1), ∀ j : Fin (t.val + 1), i.val = j.val → f i = g j
      Let i ∈ Fin (n + 1)
      Let j ∈ Fin (t.val + 1)
      Suppose i.val = j.val
      We have i = embed j
        := Fin.ext this
      Then f i = g j
        := by simp only [f, g, b, this]; exact rfl
    By sum_equal_of_zero_padding, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := sum_equal_of_zero_padding (f := f) (g := g)
        ‹∀ i : Fin (n + 1), t.val + 1 ≤ i.val → f i = 0›
        ‹∀ j : Fin (t.val + 1), n + 1 ≤ j.val → g j = 0› this
    Thus p z = ∑ j, b j ⋅ z ^ j.val
      := by rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, this]
  Take t.val
  Then p has degree t.val, as desired
    := ⟨b, ‹b (Fin.last t.val) ≠ 0›, this⟩

Theorem polynomial_ne_zero_has_degree
  Let p ∈ F → F.
  Suppose p is a polynomial and p ≠ 0.
  Then ∃ m : ℕ, p has degree m.
Proof
  By polynomial_degree_exists, the desired result holds
    := polynomial_degree_exists ‹PolynomialFunction p› ‹p ≠ 0›

Theorem monic_has_degree
  Let p ∈ F → F.
  Suppose p is monic.
  Then ∃ m : ℕ, p has degree m.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹monic p›
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := this
  We have a (Fin.last m) ≠ 0
    := by rw [this.1]; norm_num
  Take m
  Then p has degree m, as desired
    := ⟨a, this, ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2⟩

Theorem monic_polynomial
  Let p ∈ F → F.
  Suppose p is monic.
  Then p is a polynomial.
Proof
  Choose m ∈ ℕ such that p has degree m using monic_has_degree
    := monic_has_degree (p := p) ‹monic p›
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := this
  Thus p is a polynomial, as desired
    := ⟨m, a, this.2⟩

Theorem polynomial_scaled_representation
  Let p : F → F and m ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Let c ∈ F.
  Then ∀ z : F, c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val.
Proof
  Let z ∈ F
  We have c ⋅ p z = c ⋅ ∑ i, a i ⋅ z ^ i.val
    := by rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z]
  We have c ⋅ p z = ∑ i, c ⋅ (a i ⋅ z ^ i.val) using mul_sum
    := by rw [this]; exact Arta.Almanac.FiniteSums.mul_sum Finset.univ _ c
  We claim that ∀ i : Fin (m + 1), c ⋅ (a i ⋅ z ^ i.val) = (c ⋅ a i) ⋅ z ^ i.val
    Let i ∈ Fin (m + 1)
    Then c ⋅ (a i ⋅ z ^ i.val) = (c ⋅ a i) ⋅ z ^ i.val
      := (mul_assoc c (a i) (z ^ i.val)).symm
  Then c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val using sum_equal
    := by rw [‹c ⋅ p z = ∑ i, c ⋅ (a i ⋅ z ^ i.val)›,
      sum_equal (S := Finset.univ) (fun i _ ↦ this i)]

Theorem polynomial_smul
  Let p : F → F and c ∈ F.
  Suppose p is a polynomial.
  Then (fun z : F ↦ c ⋅ p z) is a polynomial.
Proof
  By polynomial_scalar_mul, the desired result holds
    := polynomial_scalar_mul ‹PolynomialFunction p› c

Theorem polynomial_representation_extend
  Let p : F → F and m, n ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Suppose m ≤ n.
  Then ∃ b : Fin (n + 1) → F, ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val.
Proof
  Define b = fun j : Fin (n + 1) ↦ if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else 0
  We claim that ∀ j : Fin (n + 1), m + 1 ≤ j.val → b j = 0
    Let j ∈ Fin (n + 1)
    Suppose m + 1 ≤ j.val
    We have ¬ j.val < m + 1
      := by omega
    Then b j = 0
      := dite_eq_right this
  We claim that ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j
    Let i ∈ Fin (m + 1)
    Let j ∈ Fin (n + 1)
    Suppose i.val = j.val
    We have j.val < m + 1
      := by omega
    Define t = (⟨j.val, ‹j.val < m + 1›⟩ : Fin (m + 1))
    We have b j = a t
      := dite_eq_left ‹j.val < m + 1›
    We have t = i
      := Fin.ext ‹i.val = j.val›.symm
    Then a i = b j
      := by rw [‹b j = a t›, this]
  We claim that ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val
    Let z ∈ F
    Define f = fun i : Fin (m + 1) ↦ a i ⋅ z ^ i.val
    Define g = fun j : Fin (n + 1) ↦ b j ⋅ z ^ j.val
    We claim that ∀ i : Fin (m + 1), n + 1 ≤ i.val → f i = 0
      Let i ∈ Fin (m + 1)
      Suppose n + 1 ≤ i.val
      We have i.val
          < m + 1
            := i.isLt
          ≤ n + 1
            := Nat.add_le_add_right ‹m ≤ n› 1
      Hence ¬ (n + 1 ≤ i.val), a contradiction
        := Nat.not_le_of_gt this
    We claim that ∀ j : Fin (n + 1), m + 1 ≤ j.val → g j = 0
      Let j ∈ Fin (n + 1)
      Suppose m + 1 ≤ j.val
      We have b j = 0
        := ‹∀ j : Fin (n + 1), m + 1 ≤ j.val → b j = 0› j this
      Then g j = 0
        := by simp only [g, this, zero_mul]
    We claim that ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → f i = g j
      Let i ∈ Fin (m + 1)
      Let j ∈ Fin (n + 1)
      Suppose i.val = j.val
      We have a i = b j
        := ‹∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j› i j this
      Then f i = g j
        := by
          simp only [f, g, this, ‹i.val = j.val›]
    By sum_equal_of_zero_padding, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := sum_equal_of_zero_padding (f := f) (g := g)
        ‹∀ i : Fin (m + 1), n + 1 ≤ i.val → f i = 0›
        ‹∀ j : Fin (n + 1), m + 1 ≤ j.val → g j = 0› this
    Thus p z = ∑ j, b j ⋅ z ^ j.val
      := by rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, this]
  Then ∃ b : Fin (n + 1) → F, ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val, as desired
    := ⟨b, this⟩

Theorem polynomial_common_representation
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then ∃ n : ℕ, ∃ a b : Fin (n + 1) → F,
    (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧
    (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val).
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F, ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := ‹PolynomialFunction q›
  Choose b ∈ Fin (n + 1) → F such that ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := this
  We have m ≤ max m n
    := Nat.le_max_left m n
  Choose c ∈ Fin (max m n + 1) → F such that ∀ z : F, p z = ∑ i, c i ⋅ z ^ i.val
      using polynomial_representation_extend
    := polynomial_representation_extend (p := p) (a := a) (n := max m n)
      ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› this
  We have n ≤ max m n
    := Nat.le_max_right m n
  Choose d ∈ Fin (max m n + 1) → F such that ∀ z : F, q z = ∑ i, d i ⋅ z ^ i.val
      using polynomial_representation_extend
    := polynomial_representation_extend (p := q) (a := b) (n := max m n)
      ‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val› this
  Hence ∃ n : ℕ, ∃ a b : Fin (n + 1) → F,
    (∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val) ∧
    (∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val)
    := ⟨max m n, c, d, ‹∀ z : F, p z = ∑ i, c i ⋅ z ^ i.val›, this⟩

Theorem polynomial_added_representation
  Let p, q : F → F and n ∈ ℕ and a, b : Fin (n + 1) → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Suppose ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val.
  Then ∀ z : F, p z + q z = ∑ i, (a i + b i) ⋅ z ^ i.val.
Proof
  Let z ∈ F
  We claim that ∀ i : Fin (n + 1), (a i + b i) ⋅ z ^ i.val = a i ⋅ z ^ i.val + b i ⋅ z ^ i.val
    Let i ∈ Fin (n + 1)
    By add_mul, (a i + b i) ⋅ z ^ i.val = a i ⋅ z ^ i.val + b i ⋅ z ^ i.val
      := add_mul _ _ _
  By sum_equal, (∑ i, (a i + b i) ⋅ z ^ i.val) = ∑ i, (a i ⋅ z ^ i.val + b i ⋅ z ^ i.val)
    := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Hence (∑ i, (a i + b i) ⋅ z ^ i.val) = (∑ i, a i ⋅ z ^ i.val) + ∑ i, b i ⋅ z ^ i.val
      using sum_add_distrib
    := by rw [this]; exact sum_add_distrib _ _ _
  Thus p z + q z = ∑ i, (a i + b i) ⋅ z ^ i.val
    := by
      rw [this, ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z,
        ‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val› z]

Theorem polynomial_sub
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (fun z : F ↦ p z - q z) is a polynomial.
Proof
  Define negative = fun z : F ↦ (-1) ⋅ q z
  We have negative is a polynomial using polynomial_smul
    := polynomial_smul (p := q) (c := -1) ‹PolynomialFunction q›
  We have (fun z : F ↦ p z + negative z) is a polynomial, and call this hpoly using polynomial_add
    := polynomial_add (p := p) (q := negative) ‹PolynomialFunction p› this
  We claim that ∀ z : F, p z - q z = p z + negative z
    Let z ∈ F
    Then p z - q z = p z + negative z
      := by simp only [negative]; ring
  We have (fun z : F ↦ p z - q z) = (fun z : F ↦ p z + negative z), and call this hdifference
    := funext this
  Then (fun z : F ↦ p z - q z) is a polynomial, as desired using hdifference and hpoly
    := by rw [hdifference]; exact hpoly

Theorem monic_scale_of_hasDegree
  Let p : F → F and m ∈ ℕ.
  Suppose p has degree m.
  Then ∃ c : F, c ≠ 0 ∧ ∃ q : F → F,
    q is monic ∧ q has degree m ∧ (∀ z : F, q z = c ⋅ p z).
Proof
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹HasDegree p m›
  Define c = (a (Fin.last m))⁻¹
  By inv_ne_zero, c ≠ 0
    := inv_ne_zero ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
  Define q = fun z : F ↦ c ⋅ p z
  Define b = fun i : Fin (m + 1) ↦ c ⋅ a i
  We have b (Fin.last m) = 1
    := inv_mul_cancel₀
        ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
  By polynomial_scaled_representation, ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := polynomial_scaled_representation (p := p) (a := a)
      ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 (c := c)
  We have q is monic
    := ⟨m, b, ‹b (Fin.last m) = 1›, this⟩
  By mul_ne_zero, b (Fin.last m) ≠ 0
    := mul_ne_zero ‹c ≠ 0›
      ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
  We have q has degree m
    := ⟨b, this, ‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val›⟩
  Hence ∃ c : F, c ≠ 0 ∧ ∃ q : F → F,
    q is monic ∧ q has degree m ∧ (∀ z : F, q z = c ⋅ p z)
    := ⟨c, ‹c ≠ 0›, q, ‹monic q›, this, fun _ ↦ rfl⟩

Theorem monic_one
  (fun _ : F ↦ 1) is monic ∧ (fun _ : F ↦ 1) has degree 0.
Proof
  Define a = fun _ : Fin 1 ↦ (1 : F)
  We have a (Fin.last 0) = 1
    := rfl
  We have a (Fin.last 0) ≠ 0
    := by rw [this]; norm_num
  We claim that ∀ z : F, 1 = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    We have (∑ i, a i ⋅ z ^ i.val) = 1 ⋅ z ^ 0 using sum_one
      := sum_one _
    Thus 1 = ∑ i, a i ⋅ z ^ i.val using pow_zero
      := by rw [this, pow_zero]; ring
  Then (fun _ : F ↦ 1) is monic ∧ (fun _ : F ↦ 1) has degree 0, as desired
    := ⟨⟨0, a, ‹a (Fin.last 0) = 1›, this⟩,
      ⟨a, ‹a (Fin.last 0) ≠ 0›, this⟩⟩

Theorem polynomial_product_degree
  Let p, q : F → F.
  Let m, n ∈ ℕ.
  Suppose p has degree m.
  Suppose q has degree n.
  Then (polynomial_product p q) has degree (m + n).
Proof
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹HasDegree p m›
  Choose b ∈ Fin (n + 1) → F such that
      b (Fin.last n) ≠ 0 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹HasDegree q n›
  We have ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2
  We have ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹b (Fin.last n) ≠ 0 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.2
  We claim that ∀ ij : Fin (m + 1) × Fin (n + 1), ij.1.val + ij.2.val < m + n + 1
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    We have ij.1.val < m + 1 ∧ ij.2.val < n + 1
      := ⟨ij.1.isLt, ij.2.isLt⟩
    Then ij.1.val + ij.2.val < m + n + 1
      := by omega
  Choose κ ∈ (Fin (m + 1) × Fin (n + 1)) → Fin (m + n + 1) such that
      ∀ ij, (κ ij).val = ij.1.val + ij.2.val
    := ⟨fun ij ↦ ⟨ij.1.val + ij.2.val, this ij⟩, fun _ ↦ rfl⟩
  Define c = fun k : Fin (m + n + 1) ↦
    ∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2
  We claim that ∀ z : F, polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val
    Let z ∈ F
    By scalar_convolution, (∑ k, c k ⋅ z ^ k.val) =
        (∑ i, a i ⋅ z ^ i.val) ⋅ (∑ j, b j ⋅ z ^ j.val)
      := scalar_convolution (a := a) (b := b) (κ := κ)
        ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› (z := z)
    Then polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val
      := by
        rw [this, ← ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z,
          ← ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val› z]
        exact rfl
  We claim that ∀ ij : Fin (m + 1) × Fin (n + 1),
      κ ij = Fin.last (m + n) ↔ ij = (Fin.last m, Fin.last n)
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    First suppose κ ij = Fin.last (m + n)
      We have (κ ij).val = m + n
        := congrArg Fin.val this
      We have ij.1.val + ij.2.val = m + n
        := by rw [← ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› ij]; exact this
      We have ij.1.val = m ∧ ij.2.val = n
        := by omega
      We have ij.1 = Fin.last m ∧ ij.2 = Fin.last n
        := ⟨Fin.ext this.1, Fin.ext this.2⟩
      Then ij = (Fin.last m, Fin.last n)
        := Prod.ext this.1 this.2
    Conversely, suppose ij = (Fin.last m, Fin.last n)
      We have (κ ij).val = m + n
        := by
          rw [‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› ij, this]
          exact rfl
      Then κ ij = Fin.last (m + n)
        := Fin.ext this
  Define weights = fun ij : Fin (m + 1) × Fin (n + 1) ↦ a ij.1 ⋅ b ij.2
  By sum_unique_fiber, c (Fin.last (m + n)) = a (Fin.last m) ⋅ b (Fin.last n)
    := sum_unique_fiber (κ := κ) (f := weights) (k := Fin.last (m + n))
      (j := (Fin.last m, Fin.last n)) this
  By mul_ne_zero, c (Fin.last (m + n)) ≠ 0
    := by
      rw [this]
      exact mul_ne_zero
        ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
        ‹b (Fin.last n) ≠ 0 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1
  Then (polynomial_product p q) has degree (m + n), as desired
    := ⟨c, this, ‹∀ z : F, polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val›⟩

Theorem list_polynomial_product
  Let l ∈ List (F → F).
  Then (∀ p ∈ l, p is a polynomial) →
    (fun z : F ↦ (l.map (fun p ↦ p z)).prod) is a polynomial.
Proof
  Define product = fun (l : List (F → F)) (z : F) ↦ (l.map (fun p ↦ p z)).prod
  We use induction on l
  Case nil
    Suppose ∀ p ∈ ([] : List (F → F)), p is a polynomial
    By monic_one and monic_polynomial, (fun z : F ↦ (([] : List (F → F)).map (fun p ↦ p z)).prod) is a polynomial, as desired
      := monic_polynomial (p := fun _ : F ↦ 1) monic_one.1
  Case cons p l
    Suppose ∀ q ∈ p :: l, q is a polynomial, and call this h
    By h, p is a polynomial
      := h p List.mem_cons_self
    We claim that ∀ q ∈ l, q is a polynomial
      Let q ∈ F → F
      Suppose q ∈ l
      Then q ∈ p :: l
        := List.mem_cons_of_mem p this
      By h, q is a polynomial
        := h q this
    By the induction hypothesis for l, (product l) is a polynomial
      := ‹(∀ q ∈ l, PolynomialFunction q) → PolynomialFunction (product l)› this
    By polynomial_multiply, (fun z : F ↦ ((p :: l).map (fun q ↦ q z)).prod) is a polynomial, as desired
      := polynomial_multiply (p := p) (q := product l)
        ‹PolynomialFunction p› ‹PolynomialFunction (product l)›

Theorem monic_linear_factor
  Let μ ∈ F.
  Then (fun z : F ↦ z - μ) is monic.
Proof
  Define a = fun i : Fin 2 ↦ if i = 0 then -μ else 1
  We have a (Fin.last 1) = 1
    := rfl
  We claim that ∀ z : F, z - μ = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    By sum_two, (∑ i, a i ⋅ z ^ i.val) = a 0 ⋅ z ^ 0 + a 1 ⋅ z ^ 1
      := sum_two _
    We have a 0 = -μ ∧ a 1 = 1
      := ⟨rfl, rfl⟩
    Then z - μ = ∑ i, a i ⋅ z ^ i.val using pow_zero and pow_succ
      := by
        rw [‹(∑ i, a i ⋅ z ^ i.val) = a 0 ⋅ z ^ 0 + a 1 ⋅ z ^ 1›,
          this.1, this.2, pow_succ z 0, pow_zero]
        ring
  Then (fun z : F ↦ z - μ) is monic, as desired
    := ⟨1, a, ‹a (Fin.last 1) = 1›, this⟩

Theorem quadratic_polynomial_representation
  Let b, c ∈ F.
  Then ∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i : Fin 3, (![c, b, 1] : Fin 3 → F) i ⋅ z ^ i.val.
Proof
  Define a = (![c, b, 1] : Fin 3 → F)
  We have a 0 = c ∧ a 1 = b ∧ a 2 = 1
    := ⟨rfl, rfl, rfl⟩
  We have (2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1
    := ⟨rfl, rfl⟩
  We claim that ∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    By sum_remove_index, (∑ i, a i ⋅ z ^ i.val) =
        a 2 ⋅ z ^ 2 + ∑ i : Fin 2, a ((2 : Fin 3).succAbove i) ⋅ z ^ ((2 : Fin 3).succAbove i).val
      := sum_remove_index _ 2
    By sum_two, (∑ i : Fin 2, a ((2 : Fin 3).succAbove i) ⋅ z ^ ((2 : Fin 3).succAbove i).val) =
        a ((2 : Fin 3).succAbove 0) ⋅ z ^ ((2 : Fin 3).succAbove 0).val +
        a ((2 : Fin 3).succAbove 1) ⋅ z ^ ((2 : Fin 3).succAbove 1).val
      := sum_two _
    We have (∑ i, a i ⋅ z ^ i.val) = a 2 ⋅ z ^ 2 + (a 0 ⋅ z ^ 0 + a 1 ⋅ z ^ 1)
      := by
        rw [‹(∑ i, a i ⋅ z ^ i.val) =
          a 2 ⋅ z ^ 2 + ∑ i : Fin 2, a ((2 : Fin 3).succAbove i) ⋅ z ^ ((2 : Fin 3).succAbove i).val›,
          this, ‹(2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1›.1,
          ‹(2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1›.2]
        exact rfl
    Then z ^ 2 + b ⋅ z + c = ∑ i, a i ⋅ z ^ i.val using pow_zero and pow_succ
      := by
        rw [this, ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.1,
          ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.2.1, ‹a 0 = c ∧ a 1 = b ∧ a 2 = 1›.2.2,
          pow_succ z 0, pow_zero]
        ring
  Then ∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i : Fin 3, (![c, b, 1] : Fin 3 → F) i ⋅ z ^ i.val,
      as desired
    := ‹∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i, a i ⋅ z ^ i.val›

Theorem quadratic_polynomial_degree
  Let b, c ∈ F.
  Then (fun z : F ↦ z ^ 2 + b ⋅ z + c) has degree 2.
Proof
  Define a = (![c, b, 1] : Fin 3 → F)
  We have a (Fin.last 2) = 1
    := rfl
  We have a (Fin.last 2) ≠ 0
    := by rw [this]; norm_num
  By quadratic_polynomial_representation,
      ∀ z : F, z ^ 2 + b ⋅ z + c = ∑ i : Fin 3, (![c, b, 1] : Fin 3 → F) i ⋅ z ^ i.val
    := quadratic_polynomial_representation b c
  Then (fun z : F ↦ z ^ 2 + b ⋅ z + c) has degree 2, as desired
    := ⟨a, ‹a (Fin.last 2) ≠ 0›, this⟩

section InfiniteField

Throughout, suppose Infinite F.

Theorem monic_ne_zero
  Let p ∈ F → F.
  Suppose p is monic.
  Then p ≠ 0.
Proof
  Choose m ∈ ℕ such that p has degree m using monic_has_degree
    := monic_has_degree (p := p) ‹monic p›
  By hasDegree_ne_zero, p ≠ 0, as desired
    := hasDegree_ne_zero (p := p) (m := m) this

Theorem polynomial_normalize
  Let p : F → F.
  Suppose p is a polynomial.
  Suppose p ≠ 0.
  Then ∃ c : F, c ≠ 0 ∧ ∃ q : F → F,
    q is monic ∧ (∀ z : F, q z = c ⋅ p z) ∧ degree q = degree p.
Proof
  Choose m ∈ ℕ such that p has degree m using polynomial_ne_zero_has_degree
    := polynomial_ne_zero_has_degree (p := p) ‹PolynomialFunction p› ‹p ≠ 0›
  Choose c ∈ F such that c ≠ 0 ∧ ∃ q : F → F,
      q is monic ∧ q has degree m ∧ (∀ z : F, q z = c ⋅ p z) using monic_scale_of_hasDegree
    := monic_scale_of_hasDegree (p := p) (m := m) this
  Choose q ∈ F → F such that q is monic ∧ q has degree m ∧ (∀ z : F, q z = c ⋅ p z)
    := ‹c ≠ 0 ∧ ∃ q : F → F, monic q ∧ HasDegree q m ∧ (∀ z : F, q z = c ⋅ p z)›.2
  We have degree q = m
    := by
      rw [← (degree_spec q).2.1 m]
      exact ‹monic q ∧ HasDegree q m ∧ (∀ z : F, q z = c ⋅ p z)›.2.1
  We have degree p = m
    := by rw [← (degree_spec p).2.1 m]; exact ‹HasDegree p m›
  Hence degree q = degree p
    := ‹degree q = (m : WithBot ℕ)›.trans this.symm
  Hence ∃ c : F, c ≠ 0 ∧ ∃ q : F → F,
    q is monic ∧ (∀ z : F, q z = c ⋅ p z) ∧ degree q = degree p
    := ⟨c, ‹c ≠ 0 ∧ ∃ q : F → F, monic q ∧ HasDegree q m ∧ (∀ z : F, q z = c ⋅ p z)›.1,
      q, ‹monic q ∧ HasDegree q m ∧ (∀ z : F, q z = c ⋅ p z)›.1,
      ‹monic q ∧ HasDegree q m ∧ (∀ z : F, q z = c ⋅ p z)›.2.2, this⟩

Theorem monic_product
  Let p, q : F → F.
  Suppose p is monic.
  Suppose q is monic.
  Then (polynomial_product p q) is monic ∧
    degree (polynomial_product p q) = degree p + degree q.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹monic p›
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F,
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹monic q›
  Choose b ∈ Fin (n + 1) → F such that
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := this
  We have ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2
  We have ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.2
  We claim that ∀ ij : Fin (m + 1) × Fin (n + 1), ij.1.val + ij.2.val < m + n + 1
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    We have ij.1.val < m + 1 ∧ ij.2.val < n + 1
      := ⟨ij.1.isLt, ij.2.isLt⟩
    Then ij.1.val + ij.2.val < m + n + 1
      := by omega
  Choose κ ∈ (Fin (m + 1) × Fin (n + 1)) → Fin (m + n + 1) such that
      ∀ ij, (κ ij).val = ij.1.val + ij.2.val
    := ⟨fun ij ↦ ⟨ij.1.val + ij.2.val, this ij⟩, fun _ ↦ rfl⟩
  Define c = fun k : Fin (m + n + 1) ↦
    ∑ ij ∈ Finset.univ.filter (fun ij ↦ κ ij = k), a ij.1 ⋅ b ij.2
  We claim that ∀ z : F, polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val
    Let z ∈ F
    By scalar_convolution, (∑ k, c k ⋅ z ^ k.val) =
        (∑ i, a i ⋅ z ^ i.val) ⋅ (∑ j, b j ⋅ z ^ j.val)
      := scalar_convolution (a := a) (b := b) (κ := κ)
        ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› (z := z)
    Then polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val
      := by
        rw [this, ← ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z,
          ← ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val› z]
        exact rfl
  We claim that ∀ ij : Fin (m + 1) × Fin (n + 1),
      κ ij = Fin.last (m + n) ↔ ij = (Fin.last m, Fin.last n)
    Let ij ∈ Fin (m + 1) × Fin (n + 1)
    First suppose κ ij = Fin.last (m + n)
      We have (κ ij).val = m + n
        := congrArg Fin.val this
      We have ij.1.val + ij.2.val = m + n
        := by rw [← ‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› ij]; exact this
      We have ij.1.val = m ∧ ij.2.val = n
        := by omega
      We have ij.1 = Fin.last m ∧ ij.2 = Fin.last n
        := ⟨Fin.ext this.1, Fin.ext this.2⟩
      Then ij = (Fin.last m, Fin.last n)
        := Prod.ext this.1 this.2
    Conversely, suppose ij = (Fin.last m, Fin.last n)
      We have (κ ij).val = m + n
        := by
          rw [‹∀ ij, (κ ij).val = ij.1.val + ij.2.val› ij, this]
          exact rfl
      Then κ ij = Fin.last (m + n)
        := Fin.ext this
  Define weights = fun ij : Fin (m + 1) × Fin (n + 1) ↦ a ij.1 ⋅ b ij.2
  By sum_unique_fiber, c (Fin.last (m + n)) = a (Fin.last m) ⋅ b (Fin.last n)
    := sum_unique_fiber (κ := κ) (f := weights) (k := Fin.last (m + n))
      (j := (Fin.last m, Fin.last n)) this
  Hence c (Fin.last (m + n)) = 1
    := by
      rw [this, ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1,
        ‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1]
      ring
  We have (polynomial_product p q) is monic
    := ⟨m + n, c, this, ‹∀ z : F, polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val›⟩
  We have a (Fin.last m) ≠ 0
    := by
      rw [‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1]
      norm_num
  We have p has degree m
    := ⟨a, this, ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›⟩
  We have degree p = m
    := by rw [← (degree_spec p).2.1 m]; exact this
  We have b (Fin.last n) ≠ 0
    := by
      rw [‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1]
      norm_num
  We have q has degree n
    := ⟨b, this, ‹∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›⟩
  We have degree q = n
    := by rw [← (degree_spec q).2.1 n]; exact this
  We have c (Fin.last (m + n)) ≠ 0
    := by rw [‹c (Fin.last (m + n)) = 1›]; norm_num
  We have (polynomial_product p q) has degree (m + n)
    := ⟨c, this, ‹∀ z : F, polynomial_product p q z = ∑ k, c k ⋅ z ^ k.val›⟩
  We have degree (polynomial_product p q) = ((m + n : ℕ))
    := by rw [← (degree_spec (polynomial_product p q)).2.1 (m + n)]; exact this
  Hence degree (polynomial_product p q) = degree p + degree q
    := by
      rw [this, ‹degree p = m›, ‹degree q = (n : WithBot ℕ)›]
      exact rfl
  Hence (polynomial_product p q) is monic ∧
    degree (polynomial_product p q) = degree p + degree q
    := ⟨‹monic (polynomial_product p q)›, this⟩

Theorem monic_difference_degree
  Let p, q : F → F.
  Suppose p is monic.
  Suppose q is monic.
  Suppose degree p = degree q.
  Then degree (fun z : F ↦ p z - q z) < degree p.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹monic p›
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F,
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹monic q›
  Choose b ∈ Fin (n + 1) → F such that
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := this
  We have a (Fin.last m) ≠ 0
    := by
      rw [‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1]
      norm_num
  We have p has degree m
    := ⟨a, this, ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2⟩
  We have degree p = m
    := by rw [← (degree_spec p).2.1 m]; exact this
  We have b (Fin.last n) ≠ 0
    := by
      rw [‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1]
      norm_num
  We have q has degree n
    := ⟨b, this, ‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.2⟩
  We have degree q = n
    := by rw [← (degree_spec q).2.1 n]; exact this
  We have n = (m : WithBot ℕ)
    := by rw [← this, ← ‹degree p = degree q›, ‹degree p = m›]
  By withBot_coe_injective, n = m
    := withBot_coe_injective this
  Substituting m for n
  Define r = fun z : F ↦ p z - q z
  Define c = fun i : Fin (m + 1) ↦ a i - b i
  We have c (Fin.last m) = 0
    := by
      simp only [c, ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1,
        ‹b (Fin.last m) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1]
      ring
  We claim that ∀ z : F, r z = ∑ i, c i ⋅ z ^ i.val
    Let z ∈ F
    We claim that ∀ i : Fin (m + 1), c i ⋅ z ^ i.val = a i ⋅ z ^ i.val - b i ⋅ z ^ i.val
      Let i ∈ Fin (m + 1)
      Then c i ⋅ z ^ i.val = a i ⋅ z ^ i.val - b i ⋅ z ^ i.val
        := by simp only [c]; ring
    By sum_equal, (∑ i, c i ⋅ z ^ i.val) = ∑ i, (a i ⋅ z ^ i.val - b i ⋅ z ^ i.val)
      := sum_equal (S := Finset.univ) (fun i _ ↦ this i)
    Hence (∑ i, c i ⋅ z ^ i.val) = (∑ i, a i ⋅ z ^ i.val) - ∑ i, b i ⋅ z ^ i.val
        using sum_subtract
      := by rw [this]; exact sum_subtract _ _ _
    Thus r z = ∑ i, c i ⋅ z ^ i.val
      := by
        rw [this, ← ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z,
          ← ‹b (Fin.last m) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.2 z]
  We have r is a polynomial
    := ⟨m, c, this⟩
  We consider the cases r = 0 and r ≠ 0
    := Classical.em (r = 0)
  Case r = 0
    We have degree r = ⊥
      := (degree_spec r).1 this
    By withBot_bottom_less, degree r < degree p
      := by
        rw [this, ‹degree p = m›]
        exact withBot_bottom_less m
  Case r ≠ 0
    Choose k ∈ ℕ such that r has degree k using polynomial_ne_zero_has_degree
      := polynomial_ne_zero_has_degree (p := r) ‹PolynomialFunction r› ‹r ≠ 0›
    Choose e ∈ Fin (k + 1) → F such that
        e (Fin.last k) ≠ 0 ∧ ∀ z : F, r z = ∑ j, e j ⋅ z ^ j.val
      := this
    We claim that ∀ z : F, (∑ i, c i ⋅ z ^ i.val) = ∑ j, e j ⋅ z ^ j.val
      Let z ∈ F
      Then (∑ i, c i ⋅ z ^ i.val) = ∑ j, e j ⋅ z ^ j.val
        := by
          rw [← ‹∀ z : F, r z = ∑ i, c i ⋅ z ^ i.val› z]
          exact ‹e (Fin.last k) ≠ 0 ∧ ∀ z : F, r z = ∑ j, e j ⋅ z ^ j.val›.2 z
    By polynomial_coefficients_unique, (∀ i : Fin (m + 1), k < i.val → c i = 0) ∧
        (∀ j : Fin (k + 1), m < j.val → e j = 0) ∧
        (∀ i : Fin (m + 1), ∀ j : Fin (k + 1), i.val = j.val → c i = e j),
        and call this coefficients
      := polynomial_coefficients_unique (F := F) (a := c) (b := e) this
    We claim that k < m
      Suppose not
      We claim that ¬ m < k
        Suppose m < k
        By coefficients, e (Fin.last k) = 0
          := coefficients.2.1 (Fin.last k) this
        This is a contradiction
      We have k = m
        := by omega
      Substituting m for k
      By coefficients, c (Fin.last m) = e (Fin.last m)
        := coefficients.2.2 (Fin.last m) (Fin.last m) rfl
      Hence e (Fin.last m) = 0
        := this.symm.trans ‹c (Fin.last m) = 0›
      This is a contradiction
    We have degree r = k
      := by rw [← (degree_spec r).2.1 k]; exact ‹HasDegree r k›
    By withBot_coe_less, degree r < degree p
      := by
        rw [this, ‹degree p = m›]
        exact withBot_coe_less ‹k < m›

Theorem degree_le_polynomial_representation
  Let p ∈ F → F and m, n ∈ ℕ and a ∈ Fin (n + 1) → F.
  Suppose p has degree m.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Then m ≤ n.
Proof
  Choose b ∈ Fin (m + 1) → F such that
      b (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, b i ⋅ z ^ i.val
    := ‹HasDegree p m›
  We claim that ∀ z : F, (∑ i, b i ⋅ z ^ i.val) = ∑ j, a j ⋅ z ^ j.val
    Let z ∈ F
    Then (∑ i, b i ⋅ z ^ i.val) = ∑ j, a j ⋅ z ^ j.val
      := by
        rw [← ‹b (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, b i ⋅ z ^ i.val›.2 z]
        exact ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z
  By polynomial_coefficients_unique, ∀ i : Fin (m + 1), n < i.val → b i = 0
    := (polynomial_coefficients_unique this).1
  Suppose not
  We have (Fin.last m).val = m
    := rfl
  We have n < (Fin.last m).val
    := by omega
  Then b (Fin.last m) = 0, a contradiction
    := ‹∀ i : Fin (m + 1), n < i.val → b i = 0› (Fin.last m) this

Theorem list_monic_product
  Let l ∈ List (F → F).
  Then (∀ p ∈ l, p is monic) →
    (fun z : F ↦ (l.map (fun p ↦ p z)).prod) is monic.
Proof
  Define product = fun (l : List (F → F)) (z : F) ↦ (l.map (fun p ↦ p z)).prod
  We use induction on l
  Case nil
    Suppose ∀ p ∈ ([] : List (F → F)), p is monic
    By monic_one, (fun z : F ↦ (([] : List (F → F)).map (fun p ↦ p z)).prod) is monic, as desired
      := monic_one.1
  Case cons p l
    Suppose ∀ q ∈ p :: l, q is monic, and call this h
    By h, p is monic
      := h p List.mem_cons_self
    We claim that ∀ q ∈ l, q is monic
      Let q ∈ F → F
      Suppose q ∈ l
      Then q ∈ p :: l
        := List.mem_cons_of_mem p this
      By h, q is monic
        := h q this
    By the induction hypothesis for l, (product l) is monic
      := ‹(∀ q ∈ l, monic q) → monic (product l)› this
    By monic_product, (fun z : F ↦ ((p :: l).map (fun q ↦ q z)).prod) is monic, as desired
      := (monic_product (p := p) (q := product l)
        ‹monic p› ‹monic (product l)›).1

Theorem monic_scalar_factor
  Let p, q : F → F and c ∈ F.
  Suppose p is monic.
  Suppose q is monic.
  Suppose ∀ z, p z = c ⋅ q z.
  Then c = 1.
Proof
  By monic_ne_zero, p ≠ 0
    := monic_ne_zero (p := p) ‹monic p›
  We claim that c ≠ 0
    Suppose c = 0
    We claim that ∀ z : F, p z = 0
      Let z ∈ F
      Then p z = 0 using zero_mul
        := by rw [‹∀ z, p z = c ⋅ q z› z, ‹c = 0›]; exact zero_mul _
    We have p = 0
      := funext this
    This is a contradiction
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹monic p›
  Choose a ∈ Fin (m + 1) → F such that
      a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F,
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := ‹monic q›
  Choose b ∈ Fin (n + 1) → F such that
      b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val
    := this
  Define d = fun j : Fin (n + 1) ↦ c ⋅ b j
  We have d (Fin.last n) = c
    := by simp only [d, ‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.1]; ring
  By polynomial_scaled_representation, ∀ z : F, c ⋅ q z = ∑ j, d j ⋅ z ^ j.val
    := polynomial_scaled_representation (p := q) (m := n) (a := b)
      ‹b (Fin.last n) = 1 ∧ ∀ z : F, q z = ∑ j, b j ⋅ z ^ j.val›.2 (c := c)
  We claim that ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, d j ⋅ z ^ j.val
    Let z ∈ F
    Then (∑ i, a i ⋅ z ^ i.val) = ∑ j, d j ⋅ z ^ j.val
      := by
        rw [← ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z,
          ‹∀ z, p z = c ⋅ q z› z]
        exact ‹∀ z : F, c ⋅ q z = ∑ j, d j ⋅ z ^ j.val› z
  By polynomial_coefficients_unique, (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → d j = 0) ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = d j), and call this coefficients
    := polynomial_coefficients_unique (F := F) (a := a) (b := d) this
  We claim that ¬ n < m
    Suppose n < m
    By coefficients, a (Fin.last m) = 0
      := coefficients.1 (Fin.last m) this
    We have (1 : F) = 0
      := ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1.symm.trans this
    Then (1 : F) ≠ 0, a contradiction
      := one_ne_zero
  We claim that ¬ m < n
    Suppose m < n
    By coefficients, d (Fin.last n) = 0
      := coefficients.2.1 (Fin.last n) this
    We have c = 0
      := ‹d (Fin.last n) = c›.symm.trans this
    This is a contradiction
  We have m = n
    := by omega
  By coefficients, a (Fin.last m) = d (Fin.last n)
    := coefficients.2.2 (Fin.last m) (Fin.last n) this
  Thus c = 1, as desired
    := by
      rw [← ‹d (Fin.last n) = c›, ← this,
        ‹a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1]

end InfiniteField

end Arta.Almanac.PolynomialFunctions
