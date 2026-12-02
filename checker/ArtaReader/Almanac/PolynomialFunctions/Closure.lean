import ArtaReader.Almanac.PolynomialFunctions
import ArtaReader.Almanac.FiniteSums

/-!
Closure of finite-coefficient polynomial functions under the elementary pointwise
operations. These constructions work over every field; no root bound or coefficient
uniqueness theorem is needed.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

variable {F : Type*}
Throughout, suppose _root_.Field F.

Definition polynomials
  Define polynomials = {p : F → F | p is a polynomial function}.

Definition polynomial_product
  Let p, q : F → F.
  Define polynomial_product p q = fun z : F ↦ p z ⋅ q z.

Theorem polynomial_zero
  (0 : F → F) ∈ polynomials.
Proof
  We claim that (∀ z : F, (0 : F → F) z = ∑ i : Fin 1, 0 ⋅ z ^ i.val)
    Let z ∈ F
    By sum_one and zero_mul, (0 : F → F) z = ∑ i : Fin 1, 0 ⋅ z ^ i.val
      := by rw [sum_one, zero_mul]; exact rfl
  Thus (0 : F → F) ∈ polynomials
    := ⟨0, fun _ ↦ 0, this⟩

Theorem polynomial_constant
  Let c ∈ F.
  Then (fun _ : F ↦ c) ∈ polynomials.
Proof
  We claim that (∀ z : F, c = ∑ i : Fin 1, c ⋅ z ^ i.val)
    Let z ∈ F
    By sum_one, c = ∑ i : Fin 1, c ⋅ z ^ i.val
      := by rw [sum_one]; simp only [Fin.val_zero]; ring
  Thus (fun _ : F ↦ c) ∈ polynomials
    := ⟨0, fun _ ↦ c, this⟩

Theorem polynomial_scalar_mul
  Let p ∈ polynomials (F := F) and c ∈ F.
  Then (fun z ↦ c ⋅ p z) ∈ polynomials.
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → F,
      ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials›
  Choose a ∈ Fin (n + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  We claim that (∀ z : F, c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val)
    Let z ∈ F
    We claim that (∀ i : Fin (n + 1), c ⋅ (a i ⋅ z ^ i.val) = (c ⋅ a i) ⋅ z ^ i.val)
      Let i ∈ Fin (n + 1)
      Then c ⋅ (a i ⋅ z ^ i.val) = (c ⋅ a i) ⋅ z ^ i.val
        := by ring
    By mul_sum and sum_equal, c ⋅ p z = ∑ i, (c ⋅ a i) ⋅ z ^ i.val
      := by
        rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, Arta.Almanac.FiniteSums.mul_sum]
        exact sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  Thus (fun z ↦ c ⋅ p z) ∈ polynomials
    := ⟨n, fun i ↦ c ⋅ a i, this⟩

Theorem polynomial_add
  Let p, q ∈ polynomials (F := F).
  Then p + q ∈ polynomials.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F,
      ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Choose n ∈ ℕ such that ∃ b : Fin (n + 1) → F,
      ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := ‹q ∈ polynomials›
  Choose b ∈ Fin (n + 1) → F such that ∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val
    := this
  Define a' = padFinite a (m + n + 1)
  Define b' = padFinite b (m + n + 1)
  We claim that (∀ z : F, (p + q) z = ∑ i, (a' i + b' i) ⋅ z ^ i.val)
    Let z ∈ F
    By sum_padFinite, p z = ∑ i, a' i ⋅ z ^ i.val
      := by
        rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z]
        exact (sum_padFinite (a := a) (n := m + n + 1) (f := fun j ↦ z ^ j) (by omega)).symm
    By sum_padFinite, q z = ∑ i, b' i ⋅ z ^ i.val
      := by
        rw [‹∀ z : F, q z = ∑ i, b i ⋅ z ^ i.val› z]
        exact (sum_padFinite (a := b) (n := m + n + 1) (f := fun j ↦ z ^ j) (by omega)).symm
    We claim that (∀ i : Fin (m + n + 1), (a' i + b' i) ⋅ z ^ i.val =
        a' i ⋅ z ^ i.val + b' i ⋅ z ^ i.val)
      Let i ∈ Fin (m + n + 1)
      Then (a' i + b' i) ⋅ z ^ i.val = a' i ⋅ z ^ i.val + b' i ⋅ z ^ i.val
        := by ring
    By sum_add_distrib and sum_equal, p z + q z = ∑ i, (a' i + b' i) ⋅ z ^ i.val
      := by
        rw [‹p z = ∑ i, a' i ⋅ z ^ i.val›, ‹q z = ∑ i, b' i ⋅ z ^ i.val›,
          ← sum_add_distrib]
        exact sum_equal (S := Finset.univ) (fun i _ ↦ (this i).symm)
    Then (p + q) z = ∑ i, (a' i + b' i) ⋅ z ^ i.val
      := this
  Thus p + q ∈ polynomials
    := ⟨m + n, fun i ↦ a' i + b' i, this⟩

Theorem shifted_polynomial_coefficients
  Let n, k ∈ ℕ and a ∈ Fin (n + 1) → F.
  Let p ∈ F → F.
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val.
  Then ∀ z : F, z ^ k ⋅ p z =
    ∑ i : Fin (k + n + 1), Fin.append (fun _ : Fin k ↦ 0) a i ⋅ z ^ i.val.
Proof
  Let z ∈ F
  We claim that (∀ i : Fin (n + 1), z ^ k ⋅ (a i ⋅ z ^ i.val) = a i ⋅ z ^ (k + i.val))
    Let i ∈ Fin (n + 1)
    By power_add, z ^ k ⋅ (a i ⋅ z ^ i.val) = a i ⋅ z ^ (k + i.val)
      := by rw [power_add]; ring
  We have z ^ k ⋅ p z = ∑ i : Fin (n + 1), a i ⋅ z ^ (k + i.val)
      using Arta.Almanac.FiniteSums.mul_sum and sum_equal
    := by
      rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, Arta.Almanac.FiniteSums.mul_sum]
      exact sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  By sum_shifted_coefficients, z ^ k ⋅ p z =
      ∑ i : Fin (k + n + 1), Fin.append (fun _ : Fin k ↦ 0) a i ⋅ z ^ i.val
    := by rw [this]; exact (sum_shifted_coefficients (k := k) (a := a) (f := fun j ↦ z ^ j)).symm

Theorem polynomial_mul_monomial
  Let p ∈ polynomials (F := F) and k ∈ ℕ.
  Then (fun z ↦ z ^ k ⋅ p z) ∈ polynomials.
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → F,
      ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials›
  Choose a ∈ Fin (n + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  By shifted_polynomial_coefficients, ∀ z : F, z ^ k ⋅ p z =
      ∑ i : Fin (k + n + 1), Fin.append (fun _ : Fin k ↦ 0) a i ⋅ z ^ i.val
    := shifted_polynomial_coefficients (a := a) (p := p) (k := k) this
  Thus (fun z ↦ z ^ k ⋅ p z) ∈ polynomials
    := ⟨k + n, Fin.append (m := k) (n := n + 1) (fun _ : Fin k ↦ (0 : F)) a, this⟩

Theorem monomial_mul_hasDegree
  Let p ∈ F → F and n, k ∈ ℕ.
  Suppose HasDegree p n.
  Then HasDegree (fun z ↦ z ^ k ⋅ p z) (k + n).
Proof
  Choose a ∈ Fin (n + 1) → F such that
      a (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Define b = Fin.append (fun _ : Fin k ↦ 0) a
  By append_right, b (Fin.last (k + n)) = a (Fin.last n)
    := append_right (fun _ : Fin k ↦ 0) a (Fin.last n)
  Hence b (Fin.last (k + n)) ≠ 0
    := by rw [this]; exact ‹a (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
  By shifted_polynomial_coefficients, ∀ z : F, z ^ k ⋅ p z = ∑ i, b i ⋅ z ^ i.val
    := shifted_polynomial_coefficients (a := a) (p := p) (k := k)
      ‹a (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2
  Thus HasDegree (fun z ↦ z ^ k ⋅ p z) (k + n)
    := ⟨b, ‹b (Fin.last (k + n)) ≠ 0›, this⟩

Theorem finite_polynomial_sum
  Let m ∈ ℕ and a : Fin m → F.
  Then (fun z : F ↦ ∑ i, a i ⋅ z ^ i.val) ∈ polynomials.
Proof
  We claim that ∀ z : F, (∑ i, a i ⋅ z ^ i.val) =
      ∑ i : Fin (m + 1), padFinite a (m + 1) i ⋅ z ^ i.val
    Let z ∈ F
    By sum_padFinite, (∑ i, a i ⋅ z ^ i.val) =
        ∑ i : Fin (m + 1), padFinite a (m + 1) i ⋅ z ^ i.val
      := (sum_padFinite (a := a) (n := m + 1) (f := fun k ↦ z ^ k) (by omega)).symm
  Then (fun z : F ↦ ∑ i, a i ⋅ z ^ i.val) ∈ polynomials
    := ⟨m, padFinite a (m + 1), this⟩

Theorem polynomial_sum
  Let n ∈ ℕ.
  Then ∀ v : Fin n → (F → F), (∀ i, v i ∈ polynomials) →
    (fun z ↦ ∑ i, v i z) ∈ polynomials.
Proof
  We use induction on n
  Case zero
    Let v ∈ Fin 0 → (F → F)
    Suppose ∀ i, v i ∈ polynomials
    We claim that ∀ z : F, (∑ i, v i z) = 0
      Let z ∈ F
      By sum_fin_zero, (∑ i, v i z) = 0
        := sum_fin_zero (fun i ↦ v i z)
    We have (fun z ↦ ∑ i, v i z) = (0 : F → F)
      := funext this
    By polynomial_zero, (fun z ↦ ∑ i, v i z) ∈ polynomials
      := by rw [this]; exact polynomial_zero
  Case succ n
    Let v ∈ Fin (n + 1) → (F → F)
    Suppose ∀ i, v i ∈ polynomials
    Define tail = fun i : Fin n ↦ v i.succ
    Define w = fun z ↦ ∑ i, tail i z
    We have ∀ i : Fin n, tail i ∈ polynomials
      := fun i ↦ ‹∀ i, v i ∈ polynomials› i.succ
    By the induction hypothesis, w ∈ polynomials
      := ih tail this
    We have v 0 ∈ polynomials
      := ‹∀ i, v i ∈ polynomials› 0
    By polynomial_add, v 0 + w ∈ polynomials
      := polynomial_add this ‹w ∈ polynomials›
    We claim that ∀ z : F, (∑ i, v i z) = v 0 z + ∑ i, tail i z
      Let z ∈ F
      By sum_fin_successor, (∑ i, v i z) = v 0 z + ∑ i, tail i z
        := sum_fin_successor (fun i ↦ v i z)
    We have (fun z ↦ ∑ i, v i z) = v 0 + w
      := funext this
    Then (fun z ↦ ∑ i, v i z) ∈ polynomials
      := by rw [this]; exact ‹v 0 + w ∈ polynomials›

Theorem polynomial_multiply
  Let p, q ∈ polynomials (F := F).
  Then (fun z ↦ p z ⋅ q z) ∈ polynomials.
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → F, ∀ z : F, q z = ∑ i, a i ⋅ z ^ i.val
    := ‹q ∈ polynomials›
  Choose a : Fin (n + 1) → F such that ∀ z : F, q z = ∑ i, a i ⋅ z ^ i.val
    := this
  Define v = fun i : Fin (n + 1) ↦ fun z : F ↦ a i ⋅ (z ^ i.val ⋅ p z)
  We claim that ∀ i : Fin (n + 1), v i ∈ polynomials
    Let i ∈ Fin (n + 1)
    By polynomial_mul_monomial, (fun z : F ↦ z ^ i.val ⋅ p z) ∈ polynomials
      := polynomial_mul_monomial ‹p ∈ polynomials› i.val
    By polynomial_scalar_mul, v i ∈ polynomials
      := polynomial_scalar_mul this (a i)
  Define r = fun z ↦ ∑ i, v i z
  By polynomial_sum, r ∈ polynomials
    := polynomial_sum (n + 1) v this
  We claim that ∀ z : F, p z ⋅ q z = ∑ i, v i z
    Let z ∈ F
    We claim that ∀ i : Fin (n + 1), p z ⋅ (a i ⋅ z ^ i.val) = v i z
      Let i ∈ Fin (n + 1)
      Then p z ⋅ (a i ⋅ z ^ i.val) = v i z
        := by unfold v; ring
    By Arta.Almanac.FiniteSums.mul_sum and sum_equal, p z ⋅ q z = ∑ i, v i z
      := by
        rw [‹∀ z : F, q z = ∑ i, a i ⋅ z ^ i.val› z, Arta.Almanac.FiniteSums.mul_sum]
        exact sum_equal (S := Finset.univ) (fun i _ ↦ this i)
  We have (fun z ↦ p z ⋅ q z) = fun z ↦ ∑ i, v i z
    := funext this
  Then (fun z ↦ p z ⋅ q z) ∈ polynomials
    := by rw [this]; exact ‹r ∈ polynomials›

Theorem polynomial_power
  Let p ∈ polynomials (F := F) and n ∈ ℕ.
  Then (fun z ↦ p z ^ n) ∈ polynomials.
Proof
  We use induction on n
  Case zero
    We claim that ∀ z : F, p z ^ 0 = 1
      Let z ∈ F
      Then p z ^ 0 = 1
        := by ring
    We have (fun z ↦ p z ^ 0) = fun _ ↦ 1
      := funext this
    By polynomial_constant, (fun z ↦ p z ^ 0) ∈ polynomials
      := by rw [this]; exact polynomial_constant 1
  Case succ n
    By polynomial_multiply and the induction hypothesis,
        (fun z ↦ p z ^ n ⋅ p z) ∈ polynomials
      := polynomial_multiply ih ‹p ∈ polynomials›
    We claim that ∀ z : F, p z ^ (n + 1) = p z ^ n ⋅ p z
      Let z ∈ F
      Then p z ^ (n + 1) = p z ^ n ⋅ p z
        := by ring
    We have (fun z ↦ p z ^ (n + 1)) = fun z ↦ p z ^ n ⋅ p z
      := funext this
    Then (fun z ↦ p z ^ (n + 1)) ∈ polynomials
      := by rw [this]; exact ‹(fun z ↦ p z ^ n ⋅ p z) ∈ polynomials›

Theorem polynomial_compose
  Let p, q ∈ polynomials (F := F).
  Then (fun z ↦ p (q z)) ∈ polynomials.
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials›
  Choose a : Fin (n + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  Define v = fun i : Fin (n + 1) ↦ fun z : F ↦ a i ⋅ q z ^ i.val
  We claim that ∀ i : Fin (n + 1), v i ∈ polynomials
    Let i ∈ Fin (n + 1)
    By polynomial_power, (fun z ↦ q z ^ i.val) ∈ polynomials
      := polynomial_power ‹q ∈ polynomials› i.val
    By polynomial_scalar_mul, v i ∈ polynomials
      := polynomial_scalar_mul this (a i)
  Define r = fun z ↦ ∑ i, v i z
  By polynomial_sum, r ∈ polynomials
    := polynomial_sum (n + 1) v this
  We claim that ∀ z : F, p (q z) = ∑ i, v i z
    Let z ∈ F
    Then p (q z) = ∑ i, v i z
      := ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› (q z)
  We have (fun z ↦ p (q z)) = fun z ↦ ∑ i, v i z
    := funext this
  Then (fun z ↦ p (q z)) ∈ polynomials
    := by rw [this]; exact ‹r ∈ polynomials›

Theorem polynomial_identity
  (fun z : F ↦ z) ∈ polynomials.
Proof
  By polynomial_constant, (fun _ : F ↦ 1) ∈ polynomials
    := polynomial_constant 1
  By polynomial_mul_monomial, (fun z : F ↦ z ^ 1 ⋅ 1) ∈ polynomials
    := polynomial_mul_monomial this 1
  We claim that ∀ z : F, z ^ 1 ⋅ 1 = z
    Let z ∈ F
    Then z ^ 1 ⋅ 1 = z
      := by ring
  We have (fun z : F ↦ z ^ 1 ⋅ 1) = fun z : F ↦ z
    := funext this
  Then (fun z : F ↦ z) ∈ polynomials
    := by rw [← this]; exact ‹(fun z : F ↦ z ^ 1 ⋅ 1) ∈ polynomials›

Theorem polynomial_at_zero
  Let n ∈ ℕ and a : Fin (n + 1) → F.
  Then (∑ i, a i ⋅ 0 ^ i.val) = a 0.
Proof
  We claim that ∀ i : Fin (n + 1), i ≠ 0 → a i ⋅ 0 ^ i.val = 0
    Let i ∈ Fin (n + 1)
    Suppose i ≠ 0
    By finite_index_positive, 0 < i.val
      := finite_index_positive ‹i ≠ 0›
    Then i.val ≠ 0
      := Nat.ne_of_gt this
    By zero_pow, a i ⋅ 0 ^ i.val = 0
      := by rw [_root_.zero_pow this]; ring
  By sum_at_single, (∑ i, a i ⋅ 0 ^ i.val) = a 0 ⋅ 0 ^ (0 : Fin (n + 1)).val
    := sum_at_single (f := fun i ↦ a i ⋅ (0 : F) ^ i.val) (k := 0) this
  Then (∑ i, a i ⋅ 0 ^ i.val) = a 0
    := by rw [this]; simp only [Fin.val_zero]; ring

end Arta.Almanac.PolynomialFunctions
