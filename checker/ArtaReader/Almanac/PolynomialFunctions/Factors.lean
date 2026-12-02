import ArtaReader.Almanac.PolynomialFunctions.Roots
import ArtaReader.Almanac.Field
import Mathlib.Algebra.Polynomial.Div

/-!
Factors of polynomial functions. The public statements use functions and finite
lists; cancellation and monic divisors require an infinite field. The zero-factor
lemma uses formal-polynomial division and is a library prerequisite for results
after Axler's factor theorem, not a proof of that numbered result.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums Arta.Almanac.Field
open Arta.Almanac.Functions
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree
attribute [local phrase "p is a polynomial"] PolynomialFunction
attribute [local phrase "p is monic"] monic

variable {F : Type*}
Throughout, suppose _root_.Field F.

Theorem constant_polynomial (constant functions are polynomials)
  Let a ∈ F.
  Then (fun _ : F ↦ a) is a polynomial.
Proof
  By polynomial_constant, the desired result holds
    := polynomial_constant a

Theorem linear_factor_polynomial (a linear factor is a polynomial)
  Let a ∈ F.
  Then (fun z : F ↦ z - a) is a polynomial.
Proof
  By monic_linear_factor, (fun z : F ↦ z - a) is monic
    := monic_linear_factor a
  By monic_polynomial, the desired result holds
    := monic_polynomial this

Theorem polynomial_degree_zero_constant (a degree-zero polynomial is constant)
  Let p : F → F.
  Suppose p has degree 0.
  Then ∃ c : F, c ≠ 0 ∧ ∀ z : F, p z = c.
Proof
  Choose a : Fin 1 → F such that a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹HasDegree p 0›
  We claim that ∀ z : F, p z = a 0
    Let z ∈ F
    Then p z = a 0 using Arta.Almanac.FiniteSums.sum_one
      := by rw [‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z,
        Arta.Almanac.FiniteSums.sum_one]; exact (show a 0 ⋅ z ^ 0 = a 0 from by ring)
  Then ∃ c : F, c ≠ 0 ∧ ∀ z : F, p z = c, as desired
    := ⟨a 0, ‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1, this⟩

Theorem polynomial_product_polynomial
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Then (polynomial_product p q) is a polynomial.
Proof
  By polynomial_multiply, the desired result holds
    := polynomial_multiply ‹PolynomialFunction p› ‹PolynomialFunction q›

Theorem power_polynomial
  Let p : F → F.
  Suppose p is a polynomial.
  Let n ∈ ℕ.
  Then (fun z : F ↦ p z ^ n) is a polynomial.
Proof
  By polynomial_power, the desired result holds
    := polynomial_power ‹PolynomialFunction p› n

Theorem monomial_polynomial
  Let n ∈ ℕ.
  Then (fun z : F ↦ z ^ n) is a polynomial.
Proof
  By polynomial_identity, (fun z : F ↦ z) is a polynomial
    := polynomial_identity
  By power_polynomial, the desired result holds
    := power_polynomial this n

Theorem linear_factors_ofFn
  Let n ∈ ℕ and a : Fin n → F and z ∈ F.
  Then ((List.ofFn a).map (fun b ↦ z - b)).prod = ∏ k, (z - a k).
Proof
  We have (List.ofFn a).length = n
    := List.length_ofFn
  Choose e ∈ Fin (List.ofFn a).length ≃ Fin n such that ∀ i, (e i).val = i.val
    := ⟨finCongr ‹(List.ofFn a).length = n›, fun _ ↦ rfl⟩
  We claim that ∀ i : Fin (List.ofFn a).length, (List.ofFn a).get i = a (e i)
    Let i ∈ Fin (List.ofFn a).length
    We have (e i).val = i.val
      := ‹∀ i, (e i).val = i.val› i
    Choose j ∈ Fin n such that j.val = i.val ∧ (List.ofFn a).get i = a j
      := ⟨Fin.cast ‹(List.ofFn a).length = n› i, rfl, List.get_ofFn a i⟩
    We have j.val = (e i).val
      := by rw [‹j.val = i.val ∧ (List.ofFn a).get i = a j›.1, ‹(e i).val = i.val›]
    We have j = e i
      := Fin.ext this
    Then (List.ofFn a).get i = a (e i)
      := by rw [← this]; exact ‹j.val = i.val ∧ (List.ofFn a).get i = a j›.2
  Then ((List.ofFn a).map (fun b ↦ z - b)).prod
      = ∏ i : Fin (List.ofFn a).length, (z - (List.ofFn a).get i) using list_product_indexed
        := list_product_indexed (List.ofFn a) (fun b ↦ z - b)
      = ∏ i : Fin (List.ofFn a).length, (z - a (e i))
        := by simp only [‹∀ i : Fin (List.ofFn a).length, (List.ofFn a).get i = a (e i)›]
      = ∏ k, (z - a k), as desired using product_reindex
        := product_reindex e (fun j : Fin n ↦ z - a j)

Theorem polynomial_factor_at_zero
  Let p : F → F and a ∈ F.
  Suppose p is a polynomial.
  Suppose p ≠ 0.
  Suppose p a = 0.
  Then ∃ q : F → F, q is a polynomial ∧ ∀ z : F, p z = (z - a) ⋅ q z.
Proof
  By toPolynomial_eval, (toPolynomial p).eval a = 0
    := by rw [toPolynomial_eval ‹PolynomialFunction p› a, ‹p a = 0›]
  We have _root_.Polynomial.IsRoot (toPolynomial p) a
    := this
  We have _root_.Polynomial.X - _root_.Polynomial.C a ∣ toPolynomial p
    := _root_.Polynomial.dvd_iff_isRoot.mpr this
  Choose Q : _root_.Polynomial F such that
      toPolynomial p = (_root_.Polynomial.X - _root_.Polynomial.C a) ⋅ Q
    := this
  Define q = fun z : F ↦ Q.eval z
  By evaluation_is_polynomial, q is a polynomial
    := evaluation_is_polynomial Q
  We claim that ∀ z : F, p z = (z - a) ⋅ q z
    Let z ∈ F
    By toPolynomial_eval, the desired result holds
      := by rw [← toPolynomial_eval ‹PolynomialFunction p› z,
        ‹toPolynomial p = (_root_.Polynomial.X - _root_.Polynomial.C a) ⋅ Q›,
        _root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
        _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
  Hence ∃ q : F → F, q is a polynomial ∧ ∀ z : F, p z = (z - a) ⋅ q z
    := ⟨q, ‹PolynomialFunction q›, this⟩

Theorem linear_factor_degree
  Let a ∈ F.
  Then (fun z : F ↦ z - a) has degree 1.
Proof
  Define c = (![-a, 1] : Fin 2 → F)
  We have c (Fin.last 1) ≠ 0
    := (show (1 : F) ≠ 0 from by norm_num)
  We claim that ∀ z : F, z - a = ∑ k : Fin 2, c k ⋅ z ^ k.val
    Let z ∈ F
    By Arta.Almanac.FiniteSums.sum_two, z - a = ∑ k : Fin 2, c k ⋅ z ^ k.val, as desired
      := by rw [Arta.Almanac.FiniteSums.sum_two]; exact (show z - a = (-a) ⋅ z ^ 0 + 1 ⋅ z ^ 1 from by ring)
  Then (fun z : F ↦ z - a) has degree 1, as desired
    := ⟨c, ‹c (Fin.last 1) ≠ 0›, this⟩

Theorem power_degree
  Let p ∈ F → F and d ∈ ℕ.
  Suppose p has degree d.
  Let n ∈ ℕ.
  Then (fun z : F ↦ p z ^ n) has degree (d ⋅ n).
Proof
  We use induction on n
  Case zero
    By monic_one and scalar_power_zero, (fun z : F ↦ p z ^ 0) has degree (d ⋅ 0), as desired
      := by simp only [scalar_power_zero, Nat.mul_zero]; exact monic_one.2
  Case succ n
    By polynomial_product_degree and the induction hypothesis,
        (polynomial_product (fun z : F ↦ p z ^ n) p) has degree (d ⋅ n + d)
      := polynomial_product_degree ih ‹HasDegree p d›
    We claim that ∀ z : F, polynomial_product (fun z : F ↦ p z ^ n) p z = p z ^ (n + 1)
      Let z ∈ F
      By scalar_power_successor, polynomial_product (fun z : F ↦ p z ^ n) p z = p z ^ (n + 1), as desired
        := (scalar_power_successor (p z) n).symm
    Then polynomial_product (fun z : F ↦ p z ^ n) p = (fun z : F ↦ p z ^ (n + 1))
      := funext this
    We have d ⋅ n + d = d ⋅ (n + 1)
      := by ring
    Then (fun z : F ↦ p z ^ (n + 1)) has degree (d ⋅ (n + 1)), as desired
      := by rw [← this, ← ‹polynomial_product (fun z : F ↦ p z ^ n) p = (fun z : F ↦ p z ^ (n + 1))›]; exact
        ‹HasDegree (polynomial_product (fun z : F ↦ p z ^ n) p) (d ⋅ n + d)›

Theorem indexed_product_degree
  Let m ∈ ℕ.
  Then ∀ p : Fin m → F → F, ∀ d : Fin m → ℕ, (∀ k, (p k) has degree (d k)) →
    (fun z : F ↦ ∏ k, p k z) has degree (∑ k, d k).
Proof
  We use induction on m
  Case zero
    Let p ∈ Fin 0 → F → F
    Let d ∈ Fin 0 → ℕ
    Suppose ∀ k, (p k) has degree (d k)
    By Arta.Almanac.FiniteSums.product_empty, Arta.Almanac.FiniteSums.sum_fin_zero and monic_one,
        (fun z : F ↦ ∏ k, p k z) has degree (∑ k, d k), as desired
      := by simp only [Arta.Almanac.FiniteSums.product_empty, Arta.Almanac.FiniteSums.sum_fin_zero]; exact monic_one.2
  Case succ m
    Let p ∈ Fin (m + 1) → F → F
    Let d ∈ Fin (m + 1) → ℕ
    Suppose ∀ k, (p k) has degree (d k)
    Define q = fun z : F ↦ ∏ k : Fin m, p k.succ z
    Define f = fun z : F ↦ ∏ k, p k z
    We claim that ∀ k : Fin m, (p k.succ) has degree (d k.succ)
      Let k ∈ Fin m
      Then (p k.succ) has degree (d k.succ), as desired
        := ‹∀ k, HasDegree (p k) (d k)› k.succ
    By the induction hypothesis, q has degree (∑ k : Fin m, d k.succ)
      := ih (fun k ↦ p k.succ) (fun k ↦ d k.succ) this
    We have (p 0) has degree (d 0)
      := ‹∀ k, HasDegree (p k) (d k)› 0
    By polynomial_product_degree,
        (polynomial_product (p 0) q) has degree (d 0 + ∑ k : Fin m, d k.succ)
      := polynomial_product_degree this ‹HasDegree q (∑ k : Fin m, d k.succ)›
    We claim that ∀ z : F, (∏ k, p k z) = polynomial_product (p 0) q z
      Let z ∈ F
      By Arta.Almanac.FiniteSums.product_successor,
          (∏ k, p k z) = polynomial_product (p 0) q z, as desired
        := Arta.Almanac.FiniteSums.product_successor _
    Then f = polynomial_product (p 0) q
      := funext this
    By Arta.Almanac.FiniteSums.sum_fin_successor, f has degree (∑ k, d k), as desired
      := by rw [this, Arta.Almanac.FiniteSums.sum_fin_successor]; exact
        ‹HasDegree (polynomial_product (p 0) q)
          (d 0 + ∑ k : Fin m, d k.succ)›

section InfiniteField

Throughout, suppose Infinite F.

Theorem polynomial_product_ne_zero (a product of nonzero polynomials is nonzero)
  Let p, q : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Suppose p ≠ 0.
  Suppose q ≠ 0.
  Then polynomial_product p q ≠ 0.
Proof
  Choose m ∈ ℕ such that p has degree m using polynomial_ne_zero_has_degree
    := polynomial_ne_zero_has_degree ‹PolynomialFunction p› ‹p ≠ 0›
  Choose n ∈ ℕ such that q has degree n using polynomial_ne_zero_has_degree
    := polynomial_ne_zero_has_degree ‹PolynomialFunction q› ‹q ≠ 0›
  By polynomial_product_degree, (polynomial_product p q) has degree (m + n)
    := polynomial_product_degree ‹HasDegree p m› ‹HasDegree q n›
  By hasDegree_ne_zero, polynomial_product p q ≠ 0, as desired
    := hasDegree_ne_zero this

Theorem polynomial_cancel (cancelling a nonzero polynomial factor)
  Let p, q, r : F → F.
  Suppose p is a polynomial.
  Suppose q is a polynomial.
  Suppose r is a polynomial.
  Suppose p ≠ 0.
  Suppose ∀ z : F, p z ⋅ q z = p z ⋅ r z.
  Then q = r.
Proof
  Define d = fun z : F ↦ q z - r z
  By polynomial_sub, d is a polynomial
    := polynomial_sub ‹PolynomialFunction q› ‹PolynomialFunction r›
  We claim that ∀ z : F, polynomial_product p d z = 0
    Let z ∈ F
    We have p z ⋅ q z = p z ⋅ r z
      := ‹∀ z : F, p z ⋅ q z = p z ⋅ r z› z
    Then polynomial_product p d z = 0
      := by rw [show polynomial_product p d z = p z ⋅ q z - p z ⋅ r z from by simp only [polynomial_product, d]; ring, this]; ring
  We have polynomial_product p d = 0
    := funext this
  We claim that d = 0
    Suppose for a contradiction that d ≠ 0
    By polynomial_product_ne_zero, polynomial_product p d ≠ 0
      := polynomial_product_ne_zero ‹PolynomialFunction p› ‹PolynomialFunction d› ‹p ≠ 0› this
    This is a contradiction
  We claim that ∀ z : F, q z = r z
    Let z ∈ F
    We have d z = 0
      := congrFun ‹d = 0› z
    Then q z = r z using scalar_difference_zero
      := scalar_difference_zero this
  Then q = r, as desired
    := funext this

Theorem monic_factor_at_zero (removing a linear factor preserves monicity)
  Let p : F → F and a ∈ F.
  Suppose p is monic.
  Suppose p a = 0.
  Then ∃ q : F → F, q is monic ∧ ∀ z : F, p z = (z - a) ⋅ q z.
Proof
  By monic_polynomial, p is a polynomial
    := monic_polynomial ‹monic p›
  By monic_ne_zero, p ≠ 0
    := monic_ne_zero ‹monic p›
  Choose r ∈ F → F such that r is a polynomial ∧ ∀ z : F, p z = (z - a) ⋅ r z using polynomial_factor_at_zero
    := polynomial_factor_at_zero ‹PolynomialFunction p› ‹p ≠ 0› ‹p a = 0›
  We claim that r ≠ 0
    Suppose r = 0
    We claim that ∀ z : F, p z = 0
      Let z ∈ F
      We have r z = 0
        := congrFun ‹r = 0› z
      Then p z = 0
        := by rw [‹PolynomialFunction r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.2 z, this]; ring
    We have p = 0
      := funext this
    This is a contradiction
  Choose c ∈ F such that c ≠ 0 ∧ ∃ q : F → F,
      q is monic ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r using polynomial_normalize
    := polynomial_normalize ‹PolynomialFunction r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.1 ‹r ≠ 0›
  Choose q ∈ F → F such that q is monic ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r
    := ‹c ≠ 0 ∧ ∃ q : F → F, monic q ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r›.2
  Define s = polynomial_product (fun z : F ↦ z - a) q
  By monic_linear_factor, (fun z : F ↦ z - a) is monic
    := monic_linear_factor a
  By monic_product and this, s is monic
    := (monic_product this ‹monic q ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r›.1).1
  We claim that ∀ z : F, s z = c ⋅ p z
    Let z ∈ F
    Then s z = c ⋅ p z
      := by simp only [s, polynomial_product, ‹monic q ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r›.2.1 z,
        ‹PolynomialFunction r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.2 z]; ring
  By monic_scalar_factor, c = 1
    := monic_scalar_factor ‹monic s› ‹monic p› this
  We claim that ∀ z : F, p z = (z - a) ⋅ q z
    Let z ∈ F
    Then p z = (z - a) ⋅ q z
      := by rw [‹monic q ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r›.2.1 z,
        ‹c = 1›, ‹PolynomialFunction r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.2 z]; ring
  Then ∃ q : F → F, q is monic ∧ ∀ z : F, p z = (z - a) ⋅ q z, as desired
    := ⟨q, ‹monic q ∧ (∀ z : F, q z = c ⋅ r z) ∧ degree q = degree r›.1, this⟩

Theorem monic_divisor_one (a monic divisor of one equals one)
  Let p, q : F → F.
  Suppose p is monic.
  Suppose q is a polynomial.
  Suppose ∀ z : F, p z ⋅ q z = 1.
  Then ∀ z : F, p z = 1.
Proof
  Choose m ∈ ℕ such that p has degree m using monic_has_degree
    := monic_has_degree ‹monic p›
  We claim that q ≠ 0
    Suppose q = 0
    We have p 0 ⋅ q 0 = 1
      := ‹∀ z : F, p z ⋅ q z = 1› 0
    We have q 0 = 0
      := congrFun ‹q = 0› 0
    We have p 0 ⋅ 0 = 1
      := by rw [← ‹p 0 ⋅ q 0 = 1›, this]
    We have (0 : F) = 1
      := by rw [← this]; ring
    Then (0 : F) ≠ 1, a contradiction
      := zero_ne_one
  Choose n ∈ ℕ such that q has degree n using polynomial_ne_zero_has_degree
    := polynomial_ne_zero_has_degree ‹PolynomialFunction q› ‹q ≠ 0›
  By polynomial_product_degree, (polynomial_product p q) has degree (m + n)
    := polynomial_product_degree ‹HasDegree p m› ‹HasDegree q n›
  We have polynomial_product p q = (fun _ : F ↦ 1)
    := funext ‹∀ z : F, p z ⋅ q z = 1›
  We have (fun _ : F ↦ 1) has degree (m + n)
    := by rw [← ‹polynomial_product p q = (fun _ : F ↦ 1)›]; exact ‹HasDegree (polynomial_product p q) (m + n)›
  By hasDegree_unique and monic_one, m + n = 0
    := hasDegree_unique this monic_one.2
  We have m = 0
    := by omega
  We have p has degree 0
    := by rw [← this]; exact ‹HasDegree p m›
  Choose c ∈ F such that c ≠ 0 ∧ ∀ z : F, p z = c using polynomial_degree_zero_constant
    := polynomial_degree_zero_constant this
  We claim that ∀ z : F, p z = c ⋅ 1
    Let z ∈ F
    Then p z = c ⋅ 1
      := by rw [‹c ≠ 0 ∧ ∀ z : F, p z = c›.2 z]; ring
  By monic_scalar_factor and monic_one, c = 1
    := monic_scalar_factor ‹monic p› monic_one.1 this
  Let z ∈ F
  Then p z = 1, as desired
    := by rw [‹c ≠ 0 ∧ ∀ z : F, p z = c›.2 z, ‹c = 1›]

Theorem linear_factors_monic (a product of linear factors is monic)
  Let l ∈ List F.
  Then (fun z : F ↦ (l.map (fun a ↦ z - a)).prod) is monic.
Proof
  We use induction on l
  Case nil
    By monic_one, (fun z : F ↦ (([] : List F).map (fun a ↦ z - a)).prod) is monic, as desired
      := monic_one.1
  Case cons a l
    By monic_linear_factor, (fun z : F ↦ z - a) is monic
      := monic_linear_factor a
    By monic_product, this and the induction hypothesis,
        (fun z : F ↦ ((a :: l).map (fun b ↦ z - b)).prod) is monic, as desired
      := (monic_product this ih).1

Theorem monic_divisor_linear_factors (a monic divisor retains a sublist of the linear factors)
  Let l ∈ List F.
  Then ∀ p q : F → F, p is monic → q is a polynomial →
    (∀ z : F, (l.map (fun a ↦ z - a)).prod = p z ⋅ q z) →
    ∃ s : List F, s.Sublist l ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod.
Proof
  Define product = fun (s : List F) (z : F) ↦ (s.map (fun a ↦ z - a)).prod
  We use induction on l
  Case nil
    Let p, q ∈ F → F
    Suppose p is monic
    Suppose q is a polynomial
    Suppose ∀ z : F, product [] z = p z ⋅ q z
    We claim that ∀ z : F, p z ⋅ q z = 1
      Let z ∈ F
      Then p z ⋅ q z = 1
        := (‹∀ z : F, product [] z = p z ⋅ q z› z).symm
    By monic_divisor_one, ∀ z : F, p z = 1
      := monic_divisor_one ‹monic p› ‹PolynomialFunction q› this
    Define s = ([] : List F)
    We have s.Sublist []
      := List.Sublist.refl s
    Then ∃ s : List F, s.Sublist [] ∧ ∀ z : F, p z = product s z, as desired
      := ⟨s, this, ‹∀ z : F, p z = 1›⟩
  Case cons a l
    Let p, q ∈ F → F
    Suppose p is monic
    Suppose q is a polynomial
    Suppose ∀ z : F, product (a :: l) z = p z ⋅ q z, and call this factorization
    We have (fun z : F ↦ z - a) is a polynomial using linear_factor_polynomial
      := linear_factor_polynomial a
    By monic_linear_factor, (fun z : F ↦ z - a) is monic
      := monic_linear_factor a
    We have (fun z : F ↦ z - a) ≠ 0 using monic_ne_zero
      := monic_ne_zero this
    By linear_factors_polynomial, (product l) is a polynomial
      := linear_factors_polynomial l
    We consider the cases of p a = 0
    Case p a = 0
      Choose r ∈ F → F such that r is monic ∧ ∀ z : F, p z = (z - a) ⋅ r z using monic_factor_at_zero
        := monic_factor_at_zero ‹monic p› ‹p a = 0›
      By monic_polynomial, r is a polynomial
        := monic_polynomial ‹monic r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.1
      By polynomial_product_polynomial, (polynomial_product r q) is a polynomial
        := polynomial_product_polynomial ‹PolynomialFunction r› ‹PolynomialFunction q›
      We claim that ∀ z : F, (z - a) ⋅ product l z = (z - a) ⋅ polynomial_product r q z
        Let z ∈ F
        By factorization, (z - a) ⋅ product l z = p z ⋅ q z
          := factorization z
        Then (z - a) ⋅ product l z = (z - a) ⋅ polynomial_product r q z
          := by rw [this, ‹monic r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.2 z]; simp only [polynomial_product]; ring
      By polynomial_cancel, product l = polynomial_product r q
        := polynomial_cancel ‹PolynomialFunction (fun z : F ↦ z - a)› ‹PolynomialFunction (product l)›
          ‹PolynomialFunction (polynomial_product r q)› ‹(fun z : F ↦ z - a) ≠ 0› this
      We have ∀ z : F, product l z = r z ⋅ q z
        := congrFun this
      By the induction hypothesis, choose s ∈ List F such that s.Sublist l ∧ ∀ z : F, r z = product s z
        := ih r q ‹monic r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.1 ‹PolynomialFunction q› this
      We claim that ∀ z : F, p z = product (a :: s) z
        Let z ∈ F
        Then p z = product (a :: s) z
          := by rw [‹monic r ∧ ∀ z : F, p z = (z - a) ⋅ r z›.2 z,
            ‹s.Sublist l ∧ ∀ z : F, r z = product s z›.2 z]; exact rfl
      Then ∃ t : List F, t.Sublist (a :: l) ∧ ∀ z : F, p z = product t z, as desired
        := ⟨a :: s, List.Sublist.cons_cons a ‹s.Sublist l ∧ ∀ z : F, r z = product s z›.1, this⟩
    Case ¬ p a = 0
      By factorization, p a ⋅ q a = 0
        := by rw [← factorization a]; simp only [product, List.map_cons, List.prod_cons]; ring
      We have q a = 0 using scalar_zero_product
        := (scalar_zero_product this).resolve_left ‹¬ p a = 0›
      We claim that q ≠ 0
        Suppose q = 0
        We claim that ∀ z : F, product (a :: l) z = 0
          Let z ∈ F
          We have q z = 0
            := congrFun ‹q = 0› z
          By factorization, product (a :: l) z = 0
            := by rw [factorization z, this]; ring
        We have product (a :: l) = 0
          := funext this
        By linear_factors_monic, (product (a :: l)) is monic
          := linear_factors_monic (a :: l)
        By monic_ne_zero, product (a :: l) ≠ 0
          := monic_ne_zero this
        This is a contradiction
      Choose r ∈ F → F such that r is a polynomial ∧ ∀ z : F, q z = (z - a) ⋅ r z using polynomial_factor_at_zero
        := polynomial_factor_at_zero ‹PolynomialFunction q› ‹q ≠ 0› ‹q a = 0›
      By monic_polynomial, p is a polynomial
        := monic_polynomial ‹monic p›
      By polynomial_product_polynomial, (polynomial_product p r) is a polynomial
        := polynomial_product_polynomial ‹PolynomialFunction p› ‹PolynomialFunction r ∧ ∀ z : F, q z = (z - a) ⋅ r z›.1
      We claim that ∀ z : F, (z - a) ⋅ product l z = (z - a) ⋅ polynomial_product p r z
        Let z ∈ F
        By factorization, (z - a) ⋅ product l z = p z ⋅ q z
          := factorization z
        Then (z - a) ⋅ product l z = (z - a) ⋅ polynomial_product p r z
          := by rw [this, ‹PolynomialFunction r ∧ ∀ z : F, q z = (z - a) ⋅ r z›.2 z]; simp only [polynomial_product]; ring
      By polynomial_cancel, product l = polynomial_product p r
        := polynomial_cancel ‹PolynomialFunction (fun z : F ↦ z - a)› ‹PolynomialFunction (product l)›
          ‹PolynomialFunction (polynomial_product p r)› ‹(fun z : F ↦ z - a) ≠ 0› this
      We have ∀ z : F, product l z = p z ⋅ r z
        := congrFun this
      By the induction hypothesis, choose s ∈ List F such that s.Sublist l ∧ ∀ z : F, p z = product s z
        := ih p r ‹monic p› ‹PolynomialFunction r ∧ ∀ z : F, q z = (z - a) ⋅ r z›.1 this
      Then ∃ t : List F, t.Sublist (a :: l) ∧ ∀ z : F, p z = product t z, as desired
        := ⟨s, List.Sublist.cons a ‹s.Sublist l ∧ ∀ z : F, p z = product s z›.1,
          ‹s.Sublist l ∧ ∀ z : F, p z = product s z›.2⟩

Theorem monic_divisor_distinct_linear_factors (a monic divisor retains distinct linear factors)
  Let n ∈ ℕ and μ : Fin n → F and p, q : F → F.
  Suppose μ is injective.
  Suppose p is monic.
  Suppose q is a polynomial.
  Suppose ∀ z : F, (∏ k, (z - μ k)) = p z ⋅ q z.
  Then ∃ m : ℕ, ∃ ν : Fin m → F,
    ν is injective ∧ ∀ z : F, p z = ∏ k, (z - ν k).
Proof
  We claim that ∀ z : F, ((List.ofFn μ).map (fun a ↦ z - a)).prod = p z ⋅ q z
    Let z ∈ F
    By linear_factors_ofFn, ((List.ofFn μ).map (fun a ↦ z - a)).prod = p z ⋅ q z
      := by rw [linear_factors_ofFn μ z]; exact ‹∀ z : F, (∏ k, (z - μ k)) = p z ⋅ q z› z
  Choose s ∈ List F such that s.Sublist (List.ofFn μ) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod
      using monic_divisor_linear_factors
    := monic_divisor_linear_factors (List.ofFn μ) p q ‹monic p› ‹PolynomialFunction q› this
  By Arta.Almanac.FiniteSets.sublist_distinct, s.get is injective
    := Arta.Almanac.FiniteSets.sublist_distinct ‹Function.Injective μ›
      ‹s.Sublist (List.ofFn μ) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod›.1
  We claim that ∀ z : F, p z = ∏ k, (z - s.get k)
    Let z ∈ F
    By linear_factors_ofFn and Arta.Almanac.FiniteSets.list_enumeration,
        (s.map (fun a ↦ z - a)).prod = ∏ k, (z - s.get k)
      := by rw [← linear_factors_ofFn s.get z, Arta.Almanac.FiniteSets.list_enumeration]
    Then p z = ∏ k, (z - s.get k)
      := by rw [‹s.Sublist (List.ofFn μ) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod›.2 z]; exact this
  Then ∃ m : ℕ, ∃ ν : Fin m → F,
      ν is injective ∧ ∀ z : F, p z = ∏ k, (z - ν k), as desired
    := ⟨s.length, s.get, ‹Function.Injective s.get›, this⟩

Theorem monic_divisor_monomial
  Let p, q ∈ F → F and n ∈ ℕ.
  Suppose p is monic.
  Suppose q is a polynomial.
  Suppose ∀ z : F, z ^ n = p z ⋅ q z.
  Then ∃ m : ℕ, ∀ z : F, p z = z ^ m.
Proof
  We claim that ∀ z : F, ((List.replicate n 0).map (fun a ↦ z - a)).prod = p z ⋅ q z
    Let z ∈ F
    We have z - 0 = z
      := by ring
    By Arta.Almanac.FiniteSums.list_product_replicate,
        ((List.replicate n 0).map (fun a ↦ z - a)).prod = p z ⋅ q z, as desired
      := by rw [List.map_replicate, Arta.Almanac.FiniteSums.list_product_replicate, this]; exact
        ‹∀ z : F, z ^ n = p z ⋅ q z› z
  By monic_divisor_linear_factors, choose s ∈ List F such that
      s.Sublist (List.replicate n 0) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod
    := monic_divisor_linear_factors (List.replicate n 0) p q ‹monic p› ‹PolynomialFunction q› this
  By Arta.Almanac.FiniteSets.sublist_constant, choose m ∈ ℕ such that m ≤ n ∧ s = List.replicate m 0
    := Arta.Almanac.FiniteSets.sublist_constant
      ‹s.Sublist (List.replicate n 0) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod›.1
  We claim that ∀ z : F, p z = z ^ m
    Let z ∈ F
    We have z - 0 = z
      := by ring
    By Arta.Almanac.FiniteSums.list_product_replicate, p z = z ^ m, as desired
      := by rw [‹s.Sublist (List.replicate n 0) ∧ ∀ z : F, p z = (s.map (fun a ↦ z - a)).prod›.2 z,
        ‹m ≤ n ∧ s = List.replicate m 0›.2, List.map_replicate,
        Arta.Almanac.FiniteSums.list_product_replicate, this]
  Then ∃ m : ℕ, ∀ z : F, p z = z ^ m, as desired
    := ⟨m, this⟩

Theorem quadratic_factors_monic
  Let Q ∈ List (F × F).
  Then (fun z : F ↦ (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) is monic.
Proof
  Define f = fun (bc : F × F) (z : F) ↦ z ^ 2 + bc.1 ⋅ z + bc.2
  Define ps = Q.map f
  We claim that (∀ p ∈ ps, p is monic)
    Let p ∈ F → F
    Suppose p ∈ ps
    Choose bc ∈ F × F such that bc ∈ Q ∧ f bc = p
      := List.mem_map.mp this
    Define a = (![bc.2, bc.1, 1] : Fin 3 → F)
    We have (f bc) is monic using quadratic_polynomial_representation
      := ⟨2, a, rfl, quadratic_polynomial_representation bc.1 bc.2⟩
    Then p is monic
      := by rw [← ‹bc ∈ Q ∧ f bc = p›.2]; exact this
  We have (fun z : F ↦ (ps.map (fun p ↦ p z)).prod) is monic using list_monic_product
    := list_monic_product (l := ps) this
  Then (fun z : F ↦ (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod) is monic
    := by simp only [ps, f, List.map_map, Function.comp_def] at this; exact this

Theorem monic_constant_one
  Let p ∈ F → F and c ∈ F.
  Suppose p is monic.
  Suppose ∀ z, p z = c.
  Then ∀ z, p z = 1.
Proof
  Define q = fun _ : F ↦ (1 : F)
  We claim that (∀ z, p z = c ⋅ q z)
    Let z ∈ F
    Then p z = c ⋅ q z
      := by rw [‹∀ z, p z = c› z]; ring
  We have c = 1 using monic_scalar_factor and monic_one
    := monic_scalar_factor (p := p) (q := q) (c := c) ‹monic p› monic_one.1 this
  Let z ∈ F
  Then p z = 1
    := by rw [‹∀ z, p z = c› z, this]

end InfiniteField

end Arta.Almanac.PolynomialFunctions
