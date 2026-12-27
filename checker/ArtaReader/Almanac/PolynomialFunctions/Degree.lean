import ArtaReader.Almanac.PolynomialFunctions.Closure

/-!
The degree of a polynomial function over an infinite field. The definition uses
finite coefficient lists and has values in `WithBot ℕ`: zero and non-polynomial
functions have degree `⊥`. All representation and degree proofs stay at the
function level.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree
attribute [local phrase "p is a polynomial"] PolynomialFunction

variable {F : Type*}
Throughout, suppose _root_.Field F

Theorem represented_polynomial_degree
  Let n ∈ ℕ and a ∈ Fin (n + 1) → F
  Let p ∈ F → F
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
  Then p = 0 ∨ ∃ m : ℕ, m ≤ n ∧ p has degree m
Proof
  We consider the cases ∃ i : Fin (n + 1), a i ≠ 0 and ¬ ∃ i : Fin (n + 1), a i ≠ 0
  Case ∃ i : Fin (n + 1), a i ≠ 0
    Define nonzero = fun i : Fin (n + 1) ↦ a i ≠ 0
    Choose k ∈ Fin (n + 1) such that a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k
        using greatest_finite_index
      := greatest_finite_index (P := nonzero) ‹∃ i : Fin (n + 1), a i ≠ 0›
    Define b = padFinite a (k.val + 1)
    We claim that (∀ j : Fin (n + 1), k.val < j.val → a j = 0)
      Let j ∈ Fin (n + 1)
      Suppose k.val < j.val
      We consider the cases a j = 0 and ¬ a j = 0
      Case a j = 0
        Then a j = 0
          := this
      Case ¬ a j = 0
        We have j ≤ k
          := ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.2 j this
        Thus a j = 0
          := by omega
    We claim that (∀ z : F, p z = ∑ i, b i ⋅ z ^ i.val)
      Let z ∈ F
      By sum_prefix_zero_tail, p z = ∑ i, b i ⋅ z ^ i.val
        := by
          rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z]
          exact sum_prefix_zero_tail (a := a) (k := k) (f := fun j ↦ z ^ j)
            ‹∀ j : Fin (n + 1), k.val < j.val → a j = 0›
    By padFinite_value, b (Fin.last k.val) = a k
      := padFinite_value (a := a) (i := Fin.last k.val) (j := k) rfl
    Hence b (Fin.last k.val) ≠ 0
      := by rw [this]; exact ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.1
    We have p has degree k.val
      := ⟨b, this, ‹∀ z : F, p z = ∑ i, b i ⋅ z ^ i.val›⟩
    We have k.val ≤ n
      := by omega
    Thus p = 0 ∨ ∃ m : ℕ, m ≤ n ∧ p has degree m
      := Or.inr ⟨k.val, this, ‹HasDegree p k.val›⟩
  Case ¬ ∃ i : Fin (n + 1), a i ≠ 0
    We claim that (∀ i : Fin (n + 1), a i = 0)
      Let i ∈ Fin (n + 1)
      Suppose for a contradiction that a i ≠ 0
      We have ∃ j : Fin (n + 1), a j ≠ 0
        := ⟨i, this⟩
      This is a contradiction
    We claim that (∀ z : F, p z = 0)
      Let z ∈ F
      We claim that (∀ i : Fin (n + 1), a i ⋅ z ^ i.val = 0)
        Let i ∈ Fin (n + 1)
        By zero_mul, a i ⋅ z ^ i.val = 0
          := by rw [‹∀ i : Fin (n + 1), a i = 0› i, zero_mul]
      By sum_equal and sum_zero, p z = 0
        := by
          rw [‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val› z, sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
          exact sum_zero (A := F) Finset.univ
    We have p = 0
      := funext this
    Thus p = 0 ∨ ∃ m : ℕ, m ≤ n ∧ p has degree m
      := Or.inl this

Theorem polynomial_degree_exists
  Let p ∈ polynomials (F := F)
  Suppose p ≠ 0
  Then ∃ m : ℕ, p has degree m
Proof
  Choose n ∈ ℕ such that ∃ a : Fin (n + 1) → F,
      ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := ‹p ∈ polynomials›
  Choose a ∈ Fin (n + 1) → F such that ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
    := this
  By represented_polynomial_degree, p = 0 ∨ ∃ m : ℕ, m ≤ n ∧ p has degree m
    := represented_polynomial_degree (a := a) (p := p) this
  We consider the cases p = 0 and ∃ m : ℕ, m ≤ n ∧ p has degree m
    := this
  Case p = 0
    Thus ∃ m : ℕ, p has degree m
      := (‹p ≠ 0› this).elim
  Case ∃ m : ℕ, m ≤ n ∧ p has degree m
    Choose m ∈ ℕ such that m ≤ n ∧ p has degree m
      := this
    Thus ∃ m : ℕ, p has degree m
      := ⟨m, this.2⟩

Theorem constant_hasDegree
  Let c ∈ F
  Suppose c ≠ 0
  Then (fun _ : F ↦ c) has degree 0
Proof
  We claim that ∀ z : F, c = ∑ i : Fin 1, c ⋅ z ^ i.val
    Let z ∈ F
    By sum_one, c = ∑ i : Fin 1, c ⋅ z ^ i.val
      := by rw [sum_one]; simp only [Fin.val_zero]; ring
  Then (fun _ : F ↦ c) has degree 0
    := ⟨fun _ ↦ c, ‹c ≠ 0›, this⟩

Theorem monomial_hasDegree
  Let n ∈ ℕ
  Then (fun z : F ↦ z ^ n) has degree n
Proof
  By constant_hasDegree, (fun _ : F ↦ 1) has degree 0
    := constant_hasDegree (c := (1 : F)) (by norm_num)
  By monomial_mul_hasDegree, (fun z : F ↦ z ^ n ⋅ 1) has degree (n + 0)
    := monomial_mul_hasDegree (p := fun _ : F ↦ (1 : F)) (n := 0) (k := n) this
  We claim that ∀ z : F, z ^ n ⋅ 1 = z ^ n
    Let z ∈ F
    Then z ^ n ⋅ 1 = z ^ n
      := by ring
  We have (fun z : F ↦ z ^ n ⋅ 1) = (fun z : F ↦ z ^ n)
    := funext this
  Then (fun z : F ↦ z ^ n) has degree n
    := by rw [← this]; exact ‹HasDegree (fun z : F ↦ z ^ n ⋅ 1) (n + 0)›

section InfiniteField

Throughout, suppose Infinite F

Theorem hasDegree_ne_zero
  Let p : F → F and m ∈ ℕ
  Suppose p has degree m
  Then p ≠ 0
Proof
  Suppose for a contradiction that p = 0
  Choose a : Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹HasDegree p m›
  We claim that ∀ z : F, (∑ k, a k ⋅ z ^ k.val) = ∑ k : Fin (m + 1), 0 ⋅ z ^ k.val
    Let z ∈ F
    We have (∑ k, a k ⋅ z ^ k.val) = 0
      := by rw [← ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2 z, ‹p = 0›]; exact rfl
    We claim that (∀ k : Fin (m + 1), 0 ⋅ z ^ k.val = 0)
      Let k ∈ Fin (m + 1)
      Then 0 ⋅ z ^ k.val = 0
        := zero_mul (z ^ k.val)
    We have (∑ k : Fin (m + 1), 0 ⋅ z ^ k.val) = 0 using sum_equal and sum_zero
      := by rw [sum_equal (S := Finset.univ) (fun k _ ↦ this k), sum_zero (A := F) Finset.univ]
    Thus (∑ k, a k ⋅ z ^ k.val) = ∑ k : Fin (m + 1), 0 ⋅ z ^ k.val
      := ‹(∑ k, a k ⋅ z ^ k.val) = 0›.trans this.symm
  By polynomial_coefficients_unique, a (Fin.last m) = 0
    := (polynomial_coefficients_unique (F := F) (m := m) (n := m) (a := a) (b := fun _ ↦ 0) this).2.2 (Fin.last m) (Fin.last m) rfl
  This is a contradiction

Theorem hasDegree_unique
  Let p : F → F and m, n ∈ ℕ
  Suppose p has degree m and p has degree n
  Then m = n
Proof
  Choose a : Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹HasDegree p m›
  Choose b : Fin (n + 1) → F such that
      b (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ k, b k ⋅ z ^ k.val
    := ‹HasDegree p n›
  We claim that (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val)
    Let z ∈ F
    We have (∑ i, a i ⋅ z ^ i.val) = p z
      := (‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2 z).symm
    Thus (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := by rw [this]; exact ‹b (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ k, b k ⋅ z ^ k.val›.2 z
  By polynomial_coefficients_unique, (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0)
    := ⟨(polynomial_coefficients_unique (F := F) (m := m) (n := n) (a := a) (b := b) this).1,
      (polynomial_coefficients_unique (F := F) (m := m) (n := n) (a := a) (b := b) this).2.1⟩
  We claim that m ≤ n
    Suppose for a contradiction that ¬ m ≤ n
    We have n < (Fin.last m).val
      := by simp only [Fin.val_last]; omega
    We have a (Fin.last m) = 0
      := ‹(∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
        (∀ j : Fin (n + 1), m < j.val → b j = 0)›.1 (Fin.last m) this
    This is a contradiction
  We claim that n ≤ m
    Suppose for a contradiction that ¬ n ≤ m
    We have m < (Fin.last n).val
      := by simp only [Fin.val_last]; omega
    We have b (Fin.last n) = 0
      := ‹(∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
        (∀ j : Fin (n + 1), m < j.val → b j = 0)›.2 (Fin.last n) this
    This is a contradiction
  Thus m = n, as desired
    := by omega

Definition degree (deg p)
  Let p : F → F
  Define degree p to be the unique d ∈ WithBot ℕ such that
    (p = 0 → d = ⊥) ∧
    (∀ m : ℕ, p has degree m ↔ d = m) ∧
    (¬ (p is a polynomial) → d = ⊥)
Proof of existence and uniqueness
  We consider the cases ∃ m : ℕ, p has degree m and ¬ ∃ m : ℕ, p has degree m
  Case ∃ m : ℕ, p has degree m
    Choose m ∈ ℕ such that p has degree m
      := this
    Take m
    We claim that p = 0 → (m : WithBot ℕ) = ⊥
      Suppose p = 0
      By hasDegree_ne_zero, p ≠ 0
        := hasDegree_ne_zero (p := p) (m := m) ‹HasDegree p m›
      Thus (m : WithBot ℕ) = ⊥
        := (this ‹p = 0›).elim
    We claim that ∀ n : ℕ, p has degree n ↔ m = (n : WithBot ℕ)
      Let n ∈ ℕ
      First suppose p has degree n
        By hasDegree_unique, m = n
          := hasDegree_unique (p := p) (m := m) (n := n) ‹HasDegree p m› this
        Thus m = (n : WithBot ℕ)
          := congrArg (fun k : ℕ ↦ (k : WithBot ℕ)) this
      Conversely, suppose m = (n : WithBot ℕ)
        By withBot_coe_injective, m = n
          := withBot_coe_injective this
        Thus p has degree n
          := by rw [← this]; exact ‹HasDegree p m›
    We claim that ¬ (p is a polynomial) → (m : WithBot ℕ) = ⊥
      Suppose ¬ (p is a polynomial)
      Choose a : Fin (m + 1) → F such that
          a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
        := ‹HasDegree p m›
      We have p is a polynomial
        := ⟨m, a, ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2⟩
      Thus (m : WithBot ℕ) = ⊥
        := (‹¬ PolynomialFunction p› this).elim
    Then (p = 0 → (m : WithBot ℕ) = ⊥) ∧
        (∀ n : ℕ, p has degree n ↔ (m : WithBot ℕ) = n) ∧
        (¬ (p is a polynomial) → (m : WithBot ℕ) = ⊥), as desired
      := ⟨‹p = 0 → (m : WithBot ℕ) = ⊥›,
        ‹∀ n : ℕ, HasDegree p n ↔ (m : WithBot ℕ) = (n : WithBot ℕ)›, this⟩
    Let d ∈ WithBot ℕ
      Suppose (p = 0 → d = ⊥) ∧
        (∀ n : ℕ, p has degree n ↔ d = n) ∧
        (¬ (p is a polynomial) → d = ⊥)
      Thus d = m, as desired
        := (this.2.1 m).mp ‹HasDegree p m›
  Case ¬ ∃ m : ℕ, p has degree m
    Take (⊥)
    We claim that ∀ n : ℕ, p has degree n ↔ (⊥) = (n : WithBot ℕ)
      Let n ∈ ℕ
      First suppose p has degree n
        We have ∃ m : ℕ, p has degree m
          := ⟨n, this⟩
        Thus (⊥) = (n : WithBot ℕ)
          := (‹¬ ∃ m : ℕ, HasDegree p m› this).elim
      Conversely, suppose (⊥) = (n : WithBot ℕ)
        By withBot_coe_ne_bot, (n : WithBot ℕ) ≠ ⊥
          := withBot_coe_ne_bot n
        Thus p has degree n
          := (this ‹(⊥) = (n : WithBot ℕ)›.symm).elim
    Then (p = 0 → (⊥ : WithBot ℕ) = ⊥) ∧
        (∀ n : ℕ, p has degree n ↔ (⊥ : WithBot ℕ) = n) ∧
        (¬ (p is a polynomial) → (⊥ : WithBot ℕ) = ⊥), as desired
      := ⟨fun _ ↦ rfl, this, fun _ ↦ rfl⟩
    Let d ∈ WithBot ℕ
      Suppose (p = 0 → d = ⊥) ∧
        (∀ n : ℕ, p has degree n ↔ d = n) ∧
        (¬ (p is a polynomial) → d = ⊥)
      We consider the cases d = ⊥ and ∃ n : ℕ, d = n using withBot_cases
        := withBot_cases d
      Case d = ⊥
        Thus d = ⊥, as desired
          := this
      Case ∃ n : ℕ, d = n
        Choose n ∈ ℕ such that d = n
          := this
        We have p has degree n
          := (‹(p = 0 → d = ⊥) ∧
            (∀ n : ℕ, HasDegree p n ↔ d = (n : WithBot ℕ)) ∧
            (¬ PolynomialFunction p → d = ⊥)›.2.1 n).mpr ‹d = (n : WithBot ℕ)›
        We have ∃ m : ℕ, p has degree m
          := ⟨n, this⟩
        Thus d = ⊥, as desired
          := (‹¬ ∃ m : ℕ, HasDegree p m› this).elim

Definition polyLE (polynomial functions of bounded degree)
  Let m ∈ ℕ
  Define polyLE m = {p : F → F | p is a polynomial ∧ degree p ≤ (m : WithBot ℕ)}

Theorem represented_polynomial_mem_polyLE
  Let n ∈ ℕ and a ∈ Fin (n + 1) → F
  Let p ∈ F → F
  Suppose ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
  Then p ∈ polyLE n
Proof
  We have p ∈ polynomials
    := ⟨n, a, ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›⟩
  By represented_polynomial_degree, p = 0 ∨ ∃ m : ℕ, m ≤ n ∧ p has degree m
    := represented_polynomial_degree (a := a) (p := p) ‹∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›
  We consider the cases p = 0 and ∃ m : ℕ, m ≤ n ∧ p has degree m
    := this
  Case p = 0
    By degree, degree p = ⊥
      := (degree_spec p).1 this
    We have degree p ≤ n using withBot_bot_le
      := by rw [‹degree p = ⊥›]; exact withBot_bot_le n
    Thus p ∈ polyLE n
      := ⟨‹p ∈ polynomials›, this⟩
  Case ∃ m : ℕ, m ≤ n ∧ p has degree m
    Choose m ∈ ℕ such that m ≤ n ∧ p has degree m
      := this
    By degree, degree p = m
      := by rw [← (degree_spec p).2.1 m]; exact ‹m ≤ n ∧ HasDegree p m›.2
    By withBot_coe_le_iff, m ≤ (n : WithBot ℕ)
      := (withBot_coe_le_iff m n).mpr ‹m ≤ n ∧ HasDegree p m›.1
    Hence degree p ≤ n
      := by rw [‹degree p = (m : WithBot ℕ)›]; exact this
    Thus p ∈ polyLE n
      := ⟨‹p ∈ polynomials›, this⟩

Theorem polyLE_coefficients
  Let n ∈ ℕ and p ∈ polyLE (F := F) n
  Then ∃ a : Fin (n + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
Proof
  We consider the cases p = 0 and ¬ p = 0
  Case p = 0
    We claim that (∀ z : F, p z = ∑ i : Fin (n + 1), 0 ⋅ z ^ i.val)
      Let z ∈ F
      We claim that (∀ i : Fin (n + 1), 0 ⋅ z ^ i.val = 0)
        Let i ∈ Fin (n + 1)
        By zero_mul, 0 ⋅ z ^ i.val = 0
          := zero_mul (z ^ i.val)
      By sum_equal and sum_zero, p z = ∑ i : Fin (n + 1), 0 ⋅ z ^ i.val
        := by
          rw [‹p = 0›, sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
          exact (sum_zero (A := F) Finset.univ).symm
    Thus ∃ a : Fin (n + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := ⟨fun _ ↦ 0, this⟩
  Case ¬ p = 0
    By polynomial_degree_exists, ∃ m : ℕ, p has degree m
      := polynomial_degree_exists (p := p) ‹p ∈ polyLE n›.1 this
    Choose m ∈ ℕ such that p has degree m
      := this
    Choose a ∈ Fin (m + 1) → F such that
        a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    By degree, degree p = m
      := by rw [← (degree_spec p).2.1 m]; exact ‹HasDegree p m›
    We have m ≤ (n : WithBot ℕ)
      := by rw [← ‹degree p = (m : WithBot ℕ)›]; exact ‹p ∈ polyLE n›.2
    By withBot_coe_le_iff, m ≤ n
      := (withBot_coe_le_iff m n).mp this
    We claim that (∀ z : F, p z = ∑ i : Fin (n + 1), padFinite a (n + 1) i ⋅ z ^ i.val)
      Let z ∈ F
      By sum_padFinite, p z = ∑ i : Fin (n + 1), padFinite a (n + 1) i ⋅ z ^ i.val
        := by
          rw [‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z]
          exact (sum_padFinite (a := a) (f := fun j ↦ z ^ j) (by omega)).symm
    Thus ∃ a : Fin (n + 1) → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := ⟨padFinite a (n + 1), this⟩

Theorem finite_polynomial_degree
  Let m ∈ ℕ and a : Fin m → F
  Then degree (fun z : F ↦ ∑ i, a i ⋅ z ^ i.val) < (m)
Proof
  We consider the cases m = 0 and ¬ m = 0
  Case m = 0
    Substituting 0 for m
    Define p = fun z : F ↦ ∑ i, a i ⋅ z ^ i.val
    We claim that ∀ z : F, p z = 0
      Let z ∈ F
      By sum_fin_zero, p z = 0
        := sum_fin_zero (fun i ↦ a i ⋅ z ^ i.val)
    We have p = 0
      := funext this
    By degree, degree p = ⊥
      := (degree_spec p).1 this
    By withBot_bottom_less, degree p < ((0 : ℕ))
      := by rw [this]; exact withBot_bottom_less 0
  Case ¬ m = 0
    Choose n ∈ ℕ such that m = n + 1
      := ⟨m - 1, by omega⟩
    Substituting (n + 1) for m
    Define p = fun z : F ↦ ∑ i, a i ⋅ z ^ i.val
    By represented_polynomial_degree, p = 0 ∨ ∃ k : ℕ, k ≤ n ∧ p has degree k
      := represented_polynomial_degree (a := a) (p := p) (fun _ ↦ rfl)
    We consider the cases p = 0 and (∃ k : ℕ, k ≤ n ∧ p has degree k)
      := this
    Case p = 0
      By degree, degree p = ⊥
        := (degree_spec p).1 this
      By withBot_bottom_less, degree p < ((n + 1 : ℕ))
        := by rw [this]; exact withBot_bottom_less (n + 1)
    Case ∃ k : ℕ, k ≤ n ∧ p has degree k
      Choose k ∈ ℕ such that k ≤ n ∧ p has degree k
        := this
      By degree, degree p = k
        := by rw [← (degree_spec p).2.1 k]; exact ‹k ≤ n ∧ HasDegree p k›.2
      By withBot_coe_lt_iff, degree p < ((n + 1 : ℕ) : WithBot ℕ)
        := by rw [this]; exact (withBot_coe_lt_iff k (n + 1)).mpr (by omega)

Theorem polynomial_degree_lt_coefficients
  Let m ∈ ℕ and p ∈ polynomials (F := F)
  Suppose degree p < (m)
  Then ∃ a : Fin m → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
Proof
  We consider the cases p = 0 and ¬ p = 0
  Case p = 0
    We claim that ∀ z : F, p z = ∑ i : Fin m, 0 ⋅ z ^ i.val
      Let z ∈ F
      We claim that ∀ i : Fin m, 0 ⋅ z ^ i.val = 0
        Let i ∈ Fin m
        Then 0 ⋅ z ^ i.val = 0
          := by ring
      By sum_equal and sum_zero, p z = ∑ i : Fin m, 0 ⋅ z ^ i.val
        := by
          rw [‹p = 0›, sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
          exact (sum_zero (A := F) Finset.univ).symm
    Then ∃ a : Fin m → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := ⟨fun _ ↦ 0, this⟩
  Case ¬ p = 0
    Choose n ∈ ℕ such that p has degree n using polynomial_degree_exists
      := polynomial_degree_exists ‹p ∈ polynomials› this
    Choose a : Fin (n + 1) → F such that a (Fin.last n) ≠ 0 ∧
        ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    By degree, degree p = n
      := by rw [← (degree_spec p).2.1 n]; exact ‹HasDegree p n›
    We have n < (m : WithBot ℕ)
      := by rw [← ‹degree p = n›]; exact ‹degree p < m›
    By withBot_coe_lt_iff, n < m
      := (withBot_coe_lt_iff n m).mp this
    We claim that ∀ z : F, p z = ∑ i : Fin m, padFinite a m i ⋅ z ^ i.val
      Let z ∈ F
      By sum_padFinite, p z = ∑ i : Fin m, padFinite a m i ⋅ z ^ i.val
        := by
          rw [‹a (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z]
          exact (sum_padFinite (a := a) (n := m) (f := fun k ↦ z ^ k) (by omega)).symm
    Then ∃ a : Fin m → F, ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := ⟨padFinite a m, this⟩

end InfiniteField

end Arta.Almanac.PolynomialFunctions
