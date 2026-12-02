import ArtaReader.Almanac.PolynomialFunctions.Factors
import ArtaReader.Almanac.PolynomialFunctions.RealOrComplex

/-!
Consequences of factorizations supplied by a book. These theorems do not establish
complex or real factorization: their hypotheses retain that mathematical input
explicitly, so the corresponding numbered results remain in the book.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree
attribute [local phrase "p is a polynomial"] PolynomialFunction
attribute [local phrase "p is monic"] monic

section Factorization

Theorem monic_complex_factors_of_factorization
  Let p : ℂ → ℂ.
  Suppose p is monic.
  Suppose (¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)) →
    ∃ c : ℂ, ∃ l : List ℂ,
      ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod.
  Then ∃ m : ℕ, ∃ μ : Fin m → ℂ, ∀ z : ℂ, p z = ∏ i, (z - μ i).
Proof
  We consider the cases (∃ c : ℂ, ∀ z : ℂ, p z = c) and ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)
    := Classical.em (∃ c : ℂ, ∀ z : ℂ, p z = c)
  Case ∃ c : ℂ, ∀ z : ℂ, p z = c
    Choose c ∈ ℂ such that ∀ z : ℂ, p z = c
      := this
    By monic_constant_one, ∀ z : ℂ, p z = 1
      := monic_constant_one ‹monic p› this
    Define μ = fun i : Fin 0 ↦ (Fin.elim0 i : ℂ)
    We claim that ∀ z : ℂ, p z = ∏ i, (z - μ i)
      Let z ∈ ℂ
      By product_empty, the desired result holds
        := by rw [‹∀ z : ℂ, p z = 1› z, product_empty]
    Hence ∃ m : ℕ, ∃ μ : Fin m → ℂ, ∀ z : ℂ, p z = ∏ i, (z - μ i)
      := ⟨0, μ, this⟩
  Case ¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)
    Because (¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)) → ∃ c : ℂ, ∃ l : List ℂ, ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod, choose c ∈ ℂ such that ∃ l : List ℂ,
        ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod
      := (‹(¬ (∃ c : ℂ, ∀ z : ℂ, p z = c)) → ∃ c : ℂ, ∃ l : List ℂ, ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod›) this
    Choose l ∈ List ℂ such that ∀ z : ℂ, p z = c ⋅ (l.map (fun a ↦ z - a)).prod,
        and call this representation
      := this
    Define q = fun z : ℂ ↦ (l.map (fun a ↦ z - a)).prod
    By linear_factors_monic, q is monic
      := linear_factors_monic l
    By monic_scalar_factor, c = 1
      := monic_scalar_factor (p := p) (q := q) (c := c) ‹monic p› this representation
    We claim that ∀ z : ℂ, p z = ∏ i, (z - l.get i)
      Let z ∈ ℂ
      By representation, p z = (l.map (fun a ↦ z - a)).prod
        := by rw [representation z, ‹c = 1›, one_mul]
      By list_product_indexed, the desired result holds
        := by rw [this]; exact list_product_indexed l (fun a ↦ z - a)
    Hence ∃ m : ℕ, ∃ μ : Fin m → ℂ, ∀ z : ℂ, p z = ∏ i, (z - μ i)
      := ⟨l.length, l.get, this⟩

Theorem real_polynomial_root_or_quadratic_of_factorization
  Let p : ℝ → ℝ.
  Suppose ¬ (∃ c : ℝ, ∀ z : ℝ, p z = c).
  Suppose ∃ a : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
    (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧
    ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
      (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod.
  Then (∃ μ : ℝ, p μ = 0) ∨
    ∃ b c : ℝ, b ^ 2 < 4 ⋅ c ∧ ∃ q : ℝ → ℝ,
      q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
      ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c).
Proof
  Define irreducible = fun Q : List (ℝ × ℝ) ↦ ∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2
  Because ∃ a : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ), (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅ (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod, choose a ∈ ℝ such that ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ),
      irreducible Q ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
    := (‹∃ a : ℝ, ∃ l : List ℝ, ∃ Q : List (ℝ × ℝ), (∀ bc ∈ Q, bc.1 ^ 2 < 4 ⋅ bc.2) ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅ (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod›)
  Choose l ∈ List ℝ such that ∃ Q : List (ℝ × ℝ),
      irreducible Q ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
    := this
  Choose Q ∈ List (ℝ × ℝ) such that
      irreducible Q ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
        (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod
    := this
  We have irreducible Q, and call this irreducibleQ
    := this.1
  We have ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
      (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod, and call this representation
    := ‹irreducible Q ∧ ∀ z : ℝ, p z = a ⋅ (l.map (fun μ ↦ z - μ)).prod ⋅
      (Q.map (fun bc ↦ z ^ 2 + bc.1 ⋅ z + bc.2)).prod›.2
  We consider the cases of l
  Case cons μ l
    We have ((μ :: l).map (fun x ↦ μ - x)).prod = (μ - μ) ⋅ (l.map (fun x ↦ μ - x)).prod
      := rfl
    By representation, p μ = 0
      := by rw [representation μ, this]; ring
    Hence (∃ μ : ℝ, p μ = 0) ∨
      ∃ b c : ℝ, b ^ 2 < 4 ⋅ c ∧ ∃ q : ℝ → ℝ,
        q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
        ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
      := Or.inl ⟨μ, this⟩
  Case nil
    We consider the cases of Q
    Case nil
      We claim that ∀ z : ℝ, p z = a
        Let z ∈ ℝ
        By representation, p z = a ⋅ 1 ⋅ 1
          := representation z
        Thus p z = a
          := by rw [this]; ring
      We have ∃ c : ℝ, ∀ z : ℝ, p z = c
        := ⟨a, this⟩
      This is a contradiction
    Case cons bc Q
      By irreducibleQ, bc.1 ^ 2 < 4 ⋅ bc.2
        := irreducibleQ bc List.mem_cons_self
      Define r = fun z : ℝ ↦ (Q.map (fun de ↦ z ^ 2 + de.1 ⋅ z + de.2)).prod
      Define q = fun z : ℝ ↦ a ⋅ r z
      By quadratic_factors_monic, r is monic
        := quadratic_factors_monic Q
      By monic_polynomial, r is a polynomial
        := monic_polynomial this
      By polynomial_smul, q is a polynomial
        := polynomial_smul (p := r) (c := a) this
      We claim that ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + bc.1 ⋅ z + bc.2)
        Let z ∈ ℝ
        By representation, p z = a ⋅ 1 ⋅ ((z ^ 2 + bc.1 ⋅ z + bc.2) ⋅ r z)
          := representation z
        Then p z = q z ⋅ (z ^ 2 + bc.1 ⋅ z + bc.2)
          := by rw [this]; simp only [q]; ring
      We claim that q ≠ 0
        Suppose q = 0
        We claim that ∀ z : ℝ, p z = 0
          Let z ∈ ℝ
          We have q z = 0
            := congrArg (fun q : ℝ → ℝ ↦ q z) ‹q = 0›
          Then p z = 0
            := by rw [‹∀ z : ℝ, p z = q z ⋅ (z ^ 2 + bc.1 ⋅ z + bc.2)› z, this]; ring
        We have ∃ c : ℝ, ∀ z : ℝ, p z = c
          := ⟨0, this⟩
        This is a contradiction
      Choose m ∈ ℕ such that q has degree m using polynomial_ne_zero_has_degree
        := polynomial_ne_zero_has_degree (p := q) ‹PolynomialFunction q› this
      Define d = fun z : ℝ ↦ z ^ 2 + bc.1 ⋅ z + bc.2
      By quadratic_polynomial_degree, d has degree 2
        := quadratic_polynomial_degree (b := bc.1) (c := bc.2)
      By polynomial_product_degree, (polynomial_product q d) has degree (m + 2)
        := polynomial_product_degree (p := q) (q := d) (m := m) (n := 2) ‹HasDegree q m› this
      We have p = polynomial_product q d
        := funext ‹∀ z : ℝ, p z = q z ⋅ (z ^ 2 + bc.1 ⋅ z + bc.2)›
      We have p has degree (m + 2)
        := by rw [this]; exact ‹HasDegree (polynomial_product q d) (m + 2)›
      We have degree p = ((m + 2 : ℕ))
        := by rw [← (degree_spec p).2.1 (m + 2)]; exact this
      We have degree q = m
        := by rw [← (degree_spec q).2.1 m]; exact ‹HasDegree q m›
      We have m < m + 2
        := by omega
      By withBot_coe_less, degree q < degree p
        := by rw [‹degree q = m›, ‹degree p = ((m + 2 : ℕ) : WithBot ℕ)›]; exact withBot_coe_less this
      Hence (∃ μ : ℝ, p μ = 0) ∨
        ∃ b c : ℝ, b ^ 2 < 4 ⋅ c ∧ ∃ q : ℝ → ℝ,
          q is a polynomial ∧ q ≠ 0 ∧ degree q < degree p ∧
          ∀ z : ℝ, p z = q z ⋅ (z ^ 2 + b ⋅ z + c)
        := Or.inr ⟨bc.1, bc.2, ‹bc.1 ^ 2 < 4 ⋅ bc.2›, q, ‹PolynomialFunction q›, ‹q ≠ 0›, this,
          ‹∀ z : ℝ, p z = q z ⋅ (z ^ 2 + bc.1 ⋅ z + bc.2)›⟩

end Factorization

end Arta.Almanac.PolynomialFunctions
