import ArtaReader.Almanac.PolynomialFunctions.Monic
import ArtaReader.Almanac.PolynomialFunctions.Representation

/-!
Finite roots and linear-factor representations of polynomial functions. The
root bound is a library theorem; a book proving its own root bound must retain
that proof and use the conditional coefficient API for earlier cited uses.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

attribute [local phrase "p has degree m"] HasDegree

variable {F : Type*}
Throughout, suppose _root_.Field F.

Theorem nonconstant_polynomial_degree
  Let p ∈ polynomials (F := F).
  Suppose ¬ (∃ c : F, ∀ z : F, p z = c).
  Then ∃ m : ℕ, 0 < m ∧ p has degree m.
Proof
  We claim that p ≠ 0
    Suppose p = 0
    We have ∀ z : F, p z = 0
      := congrFun this
    We have ∃ c : F, ∀ z : F, p z = c
      := ⟨0, this⟩
    This is a contradiction
  Choose m ∈ ℕ such that p has degree m using polynomial_degree_exists
    := polynomial_degree_exists ‹p ∈ polynomials› this
  We claim that m ≠ 0
    Suppose m = 0
    We have p has degree 0
      := by rw [← this]; exact ‹HasDegree p m›
    Choose a : Fin 1 → F such that a (Fin.last 0) ≠ 0 ∧
        ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    We claim that ∀ z : F, p z = a 0
      Let z ∈ F
      By sum_one, p z = a 0
        := by rw [‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 z,
          sum_one]; simp only [Fin.val_zero]; ring
    We have ∃ c : F, ∀ z : F, p z = c
      := ⟨a 0, this⟩
    This is a contradiction
  We have 0 < m
    := by omega
  Then ∃ m : ℕ, 0 < m ∧ p has degree m
    := ⟨m, this, ‹HasDegree p m›⟩

Theorem polynomial_root_positive_degree
  Let p : F → F and n ∈ ℕ and α ∈ F.
  Suppose p has degree n and p α = 0.
  Then 0 < n.
Proof
  We claim that n ≠ 0
    Suppose n = 0
    We have p has degree 0
      := by rw [← this]; exact ‹HasDegree p n›
    Choose a : Fin 1 → F such that a (Fin.last 0) ≠ 0 ∧
        ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val
      := this
    By sum_one, p α = a 0
      := by rw [‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.2 α,
        sum_one]; simp only [Fin.val_zero]; ring
    We have a 0 = 0
      := this.symm.trans ‹p α = 0›
    Then a 0 ≠ 0, a contradiction
      := ‹a (Fin.last 0) ≠ 0 ∧ ∀ z : F, p z = ∑ i, a i ⋅ z ^ i.val›.1
  Then 0 < n
    := by omega

Theorem linear_product_coefficients
  Let n ∈ ℕ and a : Fin (n + 1) → F and α ∈ F.
  Then ∃ b : Fin (n + 2) → F, b (Fin.last (n + 1)) = a (Fin.last n) ∧
    ∀ z : F, (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val.
Proof
  Define A = padFinite a (n + 2)
  Define b = fun i : Fin (n + 2) ↦ Fin.cons (α := fun _ : Fin (n + 2) ↦ F) 0 a i - α ⋅ A i
  By padFinite_zero, A (Fin.last (n + 1)) = 0
    := padFinite_zero (a := a) (i := Fin.last (n + 1)) (by simp only [Fin.val_last]; omega)
  By cons_last, b (Fin.last (n + 1)) = a (Fin.last n)
    := by unfold b; rw [this, cons_last]; ring
  We claim that ∀ z : F, (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
    Let z ∈ F
    We claim that ∀ i : Fin (n + 2), b i ⋅ z ^ i.val =
        Fin.cons (α := fun _ : Fin (n + 2) ↦ F) 0 a i ⋅ z ^ i.val - α ⋅ (A i ⋅ z ^ i.val)
      Let i ∈ Fin (n + 2)
      Then b i ⋅ z ^ i.val = Fin.cons (α := fun _ : Fin (n + 2) ↦ F) 0 a i ⋅ z ^ i.val - α ⋅ (A i ⋅ z ^ i.val)
        := by unfold b; ring
    By sum_equal and sum_subtract, (∑ i, b i ⋅ z ^ i.val) =
        (∑ i, Fin.cons (α := fun _ : Fin (n + 2) ↦ F) 0 a i ⋅ z ^ i.val) - ∑ i, α ⋅ (A i ⋅ z ^ i.val)
      := by rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i)]; exact sum_subtract Finset.univ _ _
    By sum_cons_powers, sum_padFinite and Arta.Almanac.FiniteSums.mul_sum,
        (∑ i, b i ⋅ z ^ i.val) =
          z ⋅ (∑ i, a i ⋅ z ^ i.val) - α ⋅ ∑ i, a i ⋅ z ^ i.val
      := by rw [this, sum_cons_powers, ← Arta.Almanac.FiniteSums.mul_sum,
        sum_padFinite (a := a) (n := n + 2) (f := fun j ↦ z ^ j) (by omega)]
    Then (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := by rw [this]; ring
  Then ∃ b : Fin (n + 2) → F, b (Fin.last (n + 1)) = a (Fin.last n) ∧
      ∀ z : F, (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
    := ⟨b, ‹b (Fin.last (n + 1)) = a (Fin.last n)›, this⟩

Theorem factor_list_coefficients
  Let l : List F and c ∈ F.
  Then ∃ a : Fin (l.length + 1) → F, a (Fin.last l.length) = c ∧
    ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val.
Proof
  We use induction on l
  Case nil
    We claim that ∀ z : F, c ⋅ (([]).map (fun α ↦ z - α)).prod =
        ∑ i : Fin 1, c ⋅ z ^ i.val
      Let z ∈ F
      By list_map_nil, list_product_nil and sum_one,
          c ⋅ (([]).map (fun α ↦ z - α)).prod = ∑ i : Fin 1, c ⋅ z ^ i.val
        := by rw [list_map_nil, list_product_nil, sum_one]; simp only [Fin.val_zero]; ring
    Then ∃ a : Fin (([]).length + 1) → F, a (Fin.last ([] : List F).length) = c ∧
        ∀ z : F, c ⋅ (([]).map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      := ⟨fun _ ↦ c, rfl, this⟩
  Case cons α l
    By the induction hypothesis, ∃ a : Fin (l.length + 1) → F, a (Fin.last l.length) = c ∧
        ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      := ih
    Choose a : Fin (l.length + 1) → F such that a (Fin.last l.length) = c ∧
        ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      := this
    Choose b : Fin (l.length + 2) → F such that b (Fin.last (l.length + 1)) = a (Fin.last l.length) ∧
        ∀ z : F, (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
        using linear_product_coefficients
      := linear_product_coefficients a α
    We have b (Fin.last (l.length + 1)) = c
      := this.1.trans ‹a (Fin.last l.length) = c ∧
        ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.1
    We claim that ∀ z : F, c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod = ∑ j, b j ⋅ z ^ j.val
      Let z ∈ F
      By list_map_cons and list_product_cons,
          c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod = (z - α) ⋅ (c ⋅ (l.map (fun τ ↦ z - τ)).prod)
        := by rw [list_map_cons, list_product_cons]; ring
      Then c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod = ∑ j, b j ⋅ z ^ j.val
        := by
          rw [this, ‹a (Fin.last l.length) = c ∧
            ∀ z : F, c ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.2 z]
          exact ‹b (Fin.last (l.length + 1)) = a (Fin.last l.length) ∧
            ∀ z : F, (z - α) ⋅ (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val›.2 z
    Then ∃ a : Fin ((α :: l).length + 1) → F, a (Fin.last (α :: l).length) = c ∧
        ∀ z : F, c ⋅ ((α :: l).map (fun τ ↦ z - τ)).prod = ∑ i, a i ⋅ z ^ i.val
      := ⟨b, ‹b (Fin.last (l.length + 1)) = c›, this⟩

Theorem factorization_scalar_nonzero
  Let p : F → F and c ∈ F and l : List F.
  Suppose ¬ (∃ d : F, ∀ z : F, p z = d).
  Suppose ∀ z : F, p z = c ⋅ (l.map (fun α ↦ z - α)).prod.
  Then c ≠ 0.
Proof
  Suppose c = 0
  We claim that ∀ z : F, p z = 0
    Let z ∈ F
    Then p z = 0
      := by rw [‹∀ z : F, p z = c ⋅ (l.map (fun α ↦ z - α)).prod› z, ‹c = 0›]; ring
  We have ∃ d : F, ∀ z : F, p z = d
    := ⟨0, this⟩
  This is a contradiction

Theorem linear_factors_polynomial
  Let l : List F.
  Then (fun z : F ↦ (l.map (fun α ↦ z - α)).prod) ∈ polynomials.
Proof
  Choose a : Fin (l.length + 1) → F such that a (Fin.last l.length) = 1 ∧
      ∀ z : F, 1 ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      using factor_list_coefficients
    := factor_list_coefficients l 1
  We claim that ∀ z : F, (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
    Let z ∈ F
    We have (l.map (fun α ↦ z - α)).prod = 1 ⋅ (l.map (fun α ↦ z - α)).prod
      := by ring
    Then (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val
      := by
        rw [this]
        exact ‹a (Fin.last l.length) = 1 ∧
          ∀ z : F, (1 : F) ⋅ (l.map (fun α ↦ z - α)).prod = ∑ i, a i ⋅ z ^ i.val›.2 z
  Then (fun z : F ↦ (l.map (fun α ↦ z - α)).prod) ∈ polynomials
    := ⟨l.length, a, this⟩

section InfiniteField

Throughout, suppose Infinite F.

Theorem polynomial_roots_bound
  Let p ∈ polynomials (F := F) and m ∈ ℕ.
  Suppose p has degree m.
  Then ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ m.
Proof
  Define P = toPolynomial p
  By hasDegree_ne_zero, p ≠ 0
    := hasDegree_ne_zero ‹HasDegree p m›
  We claim that P ≠ 0
    Suppose P = 0
    We claim that ∀ z : F, p z = 0
      Let z ∈ F
      By toPolynomial_eval, p z = P.eval z
        := (toPolynomial_eval ‹p ∈ polynomials› z).symm
      Then p z = 0
        := by rw [this, ‹P = 0›, _root_.Polynomial.eval_zero]
    We have p = 0
      := funext this
    This is a contradiction
  By toPolynomial_degree, P.degree = degree p
    := toPolynomial_degree ‹p ∈ polynomials›
  By degree, degree p = m
    := by rw [← (degree_spec p).2.1 m]; exact ‹HasDegree p m›
  Then P.degree = (m : WithBot ℕ)
    := by rw [‹P.degree = degree p›, this]
  We have P.natDegree = m
    := _root_.Polynomial.natDegree_eq_of_degree_eq_some this
  Define S = P.roots.toFinset
  We claim that ∀ z : F, z ∈ S ↔ p z = 0
    Let z ∈ F
    By toPolynomial_eval, z ∈ S ↔ p z = 0
      := by simp only [S, Multiset.mem_toFinset,
        _root_.Polynomial.mem_roots ‹P ≠ 0›, _root_.Polynomial.IsRoot,
        P, toPolynomial_eval ‹p ∈ polynomials› z]
  We have S.card ≤ P.roots.card
    := Multiset.toFinset_card_le P.roots
  We have P.roots.card ≤ P.natDegree
    := _root_.Polynomial.card_roots' P
  Then S.card ≤ m
    := by rw [← ‹P.natDegree = m›]; exact le_trans ‹S.card ≤ P.roots.card› this
  Take S
  Hence (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ m
    := ⟨‹∀ z : F, z ∈ S ↔ p z = 0›, this⟩

Theorem positive_degree_nonconstant
  Let p : F → F and m ∈ ℕ.
  Suppose p has degree m and 0 < m.
  Then ¬ (∃ c : F, ∀ z : F, p z = c).
Proof
  Suppose ∃ c : F, ∀ z : F, p z = c
  Choose c ∈ F such that ∀ z : F, p z = c
    := this
  We have p = fun _ : F ↦ c
    := funext this
  We claim that c ≠ 0
    Suppose c = 0
    We have p = 0
      := by rw [‹p = fun _ : F ↦ c›, this]; exact rfl
    By hasDegree_ne_zero, p ≠ 0, a contradiction
      := hasDegree_ne_zero ‹HasDegree p m›
  By constant_hasDegree, (fun _ : F ↦ c) has degree 0
    := constant_hasDegree this
  We have p has degree 0
    := by rw [‹p = fun _ : F ↦ c›]; exact this
  By hasDegree_unique, m = 0
    := hasDegree_unique ‹HasDegree p m› this
  This is a contradiction

Theorem nonzero_polynomial_finite_zeros
  Let p ∈ polynomials (F := F).
  Suppose p ≠ 0.
  Then ∃ S : Finset F, ∀ z : F, z ∈ S ↔ p z = 0.
Proof
  Choose m ∈ ℕ such that p has degree m using polynomial_degree_exists
    := polynomial_degree_exists ‹p ∈ polynomials› ‹p ≠ 0›
  Choose S : Finset F such that (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ m
      using polynomial_roots_bound
    := polynomial_roots_bound (m := m) (p := p) ‹p ∈ polynomials› ‹HasDegree p m›
  Hence ∃ S : Finset F, ∀ z : F, z ∈ S ↔ p z = 0
    := ⟨S, this.1⟩

Theorem polynomial_equal_away
  Let p, q ∈ polynomials (F := F) and α ∈ F.
  Suppose ∀ z : F, z ≠ α → p z = q z.
  Then p = q.
Proof
  Define r = fun z : F ↦ (-1) ⋅ q z
  By polynomial_scalar_mul, r ∈ polynomials
    := polynomial_scalar_mul ‹q ∈ polynomials› (-1)
  By polynomial_add, p + r ∈ polynomials
    := polynomial_add ‹p ∈ polynomials› this
  Define h = fun z : F ↦ p z - q z
  We claim that ∀ z : F, h z = (p + r) z
    Let z ∈ F
    Then h z = (p + r) z
      := by unfold h r; exact (by ring : p z - q z = p z + (-1) ⋅ q z)
  We have h = p + r
    := funext this
  We have h ∈ polynomials
    := by rw [this]; exact ‹p + r ∈ polynomials›
  We claim that h = 0
    Suppose for a contradiction that h ≠ 0
    Choose S : Finset F such that ∀ z : F, z ∈ S ↔ h z = 0 using nonzero_polynomial_finite_zeros
      := nonzero_polynomial_finite_zeros ‹h ∈ polynomials› this
    Choose z ∈ F such that z ∉ insert α S using Infinite.exists_notMem_finset
      := Infinite.exists_notMem_finset (insert α S)
    We claim that z ≠ α
      Suppose z = α
      By member_insert, z ∈ insert α S
        := (member_insert (s := S) (x := z) (y := α)).mpr (Or.inl this)
      This is a contradiction
    We claim that z ∉ S
      Suppose z ∈ S
      By member_insert, z ∈ insert α S
        := (member_insert (s := S) (x := z) (y := α)).mpr (Or.inr this)
      This is a contradiction
    We have p z = q z
      := ‹∀ z : F, z ≠ α → p z = q z› z ‹z ≠ α›
    By sub_eq_zero, h z = 0
      := sub_eq_zero.mpr this
    We have z ∈ S
      := (‹∀ z : F, z ∈ S ↔ h z = 0› z).mpr this
    This is a contradiction
  We claim that ∀ z : F, p z = q z
    Let z ∈ F
    We have h z = 0
      := congrFun ‹h = 0› z
    By sub_eq_zero, p z = q z
      := sub_eq_zero.mp this
  Then p = q
    := funext this

end InfiniteField

end Arta.Almanac.PolynomialFunctions
