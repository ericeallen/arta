import ArtaReader.Almanac.PolynomialFunctions

/-!
Canonical coefficients of polynomial functions, independently of the length of
any chosen finite representation, and coefficient lists for products of linear
factors.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open scoped BigOperators Classical

variable {F : Type*}
Throughout, suppose _root_.Field F

section Uniqueness

Throughout, suppose Infinite F

Theorem coefficient_sums_equal
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F
  Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
  Then for all k ∈ ℕ,
    (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j
Proof
  By polynomial_coefficients_unique,
      (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j),
      and call this determined
    := polynomial_coefficients_unique ‹∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val›
  Let k ∈ ℕ
  We consider the cases k < m + 1 and ¬ k < m + 1
  Case k < m + 1
    Choose i ∈ Fin (m + 1) such that i.val = k
      := ⟨⟨k, ‹k < m + 1›⟩, rfl⟩
    By sum_filter_index, (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = a i
      := by rw [← ‹i.val = k›]; exact sum_filter_index a i
    We consider the cases k < n + 1 and ¬ k < n + 1
    Case k < n + 1
      Choose j ∈ Fin (n + 1) such that j.val = k
        := ⟨⟨k, ‹k < n + 1›⟩, rfl⟩
      By sum_filter_index, (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = b j
        := by rw [← ‹j.val = k›]; exact sum_filter_index b j
      By determined, a i = b j
        := determined.2.2 i j (by rw [‹i.val = k›, ‹j.val = k›])
      Thus (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j, as desired
        := by
          rw [‹(∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = a i›,
            ‹(∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = b j›]
          exact this
    Case ¬ k < n + 1
      Then n + 1 ≤ k
        := by omega
      By sum_filter_index_above, (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = 0
        := sum_filter_index_above b this
      By determined, a i = 0
        := determined.1 i (by omega)
      Thus (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j, as desired
        := by
          rw [‹(∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = a i›,
            ‹(∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = 0›]
          exact this
  Case ¬ k < m + 1
    Then m + 1 ≤ k
      := by omega
    By sum_filter_index_above, (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = 0
      := sum_filter_index_above a this
    We consider the cases k < n + 1 and ¬ k < n + 1
    Case k < n + 1
      Choose j ∈ Fin (n + 1) such that j.val = k
        := ⟨⟨k, ‹k < n + 1›⟩, rfl⟩
      By sum_filter_index, (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = b j
        := by rw [← ‹j.val = k›]; exact sum_filter_index b j
      By determined, b j = 0
        := determined.2.1 j (by omega)
      Thus (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j, as desired
        := by
          rw [‹(∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = 0›,
            ‹(∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = b j›]
          exact this.symm
    Case ¬ k < n + 1
      Then n + 1 ≤ k
        := by omega
      By sum_filter_index_above, (∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) = 0
        := sum_filter_index_above b this
      Thus (∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j, as desired
        := ‹(∑ i ∈ Finset.univ.filter (fun i ↦ i.val = k), a i) = 0›.trans this.symm

Definition polynomialCoefficient (coefficient of a polynomial)
  Let p : F → F and k ∈ ℕ
  Define polynomialCoefficient p k to be the unique c ∈ F such that
    ((p is a polynomial function) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
      (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
      c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) ∧
    (¬ (p is a polynomial function) → c = 0)
Proof of existence and uniqueness
  We consider the cases p is a polynomial function and ¬ (p is a polynomial function)
  Case p is a polynomial function
    Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val
      := ‹PolynomialFunction p›
    Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val
      := ‹∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val›
    Define c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j
    We claim that (∀ n : ℕ, ∀ b : Fin (n + 1) → F,
        (∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val) →
        c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j)
      Let n ∈ ℕ
      Let b ∈ Fin (n + 1) → F
      Suppose ∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val
      We claim that (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val)
        Let z ∈ F
        Then (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
          := by
            rw [← ‹∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val› z]
            exact ‹∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val› z
      By coefficient_sums_equal, c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j
        := coefficient_sums_equal this k
    We claim that (¬ (p is a polynomial function) → c = 0)
      Suppose ¬ (p is a polynomial function)
      Then c = 0
        := (this ‹PolynomialFunction p›).elim
    Take c
    Then (((p is a polynomial function) → ∀ n : ℕ, ∀ b : Fin (n + 1) → F,
        (∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val) →
        c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) ∧
        (¬ (p is a polynomial function) → c = 0)), as desired
      := ⟨fun _ ↦ ‹∀ n : ℕ, ∀ b : Fin (n + 1) → F,
        (∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val) →
        c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j›, this⟩
    Let d ∈ F
      Suppose (((p is a polynomial function) → ∀ n : ℕ, ∀ b : Fin (n + 1) → F,
          (∀ z : F, p z = ∑ j, b j ⋅ z ^ j.val) →
          d = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), b j) ∧
          (¬ (p is a polynomial function) → d = 0))
      Thus d = c, as desired
        := this.1 ‹PolynomialFunction p› m a ‹∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val›
  Case ¬ (p is a polynomial function)
    We claim that ((p is a polynomial function) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
        (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
        0 = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j)
      Suppose p is a polynomial function
      Then ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
          (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
          0 = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j
        := (‹¬ PolynomialFunction p› this).elim
    Take 0
    Then (((p is a polynomial function) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
        (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
        0 = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) ∧
        (¬ (p is a polynomial function) → (0 : F) = 0)), as desired
      := ⟨this, fun _ ↦ rfl⟩
    Let c ∈ F
      Suppose (((p is a polynomial function) → ∀ m : ℕ, ∀ a : Fin (m + 1) → F,
          (∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val) →
          c = ∑ j ∈ Finset.univ.filter (fun j ↦ j.val = k), a j) ∧
          (¬ (p is a polynomial function) → c = 0))
      Thus c = 0, as desired
        := this.2 ‹¬ PolynomialFunction p›

end Uniqueness

Theorem shift_coefficient_sum
  Let n ∈ ℕ and a : Fin n → F and z ∈ F
  Then (∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ F) 0 a i ⋅ z ^ i.val) =
    z ⋅ ∑ i, a i ⋅ z ^ i.val
Proof
  We claim that (∀ i : Fin n, Fin.cons (α := fun _ ↦ F) 0 a i.succ ⋅ z ^ i.succ.val =
      z ⋅ (a i ⋅ z ^ i.val))
    Let i ∈ Fin n
    By cons_rest, Fin.cons (α := fun _ ↦ F) 0 a i.succ ⋅ z ^ i.succ.val = z ⋅ (a i ⋅ z ^ i.val)
      := by rw [cons_rest]; simp only [Fin.val_succ]; ring
  By sum_fin_successor, (∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ F) 0 a i ⋅ z ^ i.val) =
      Fin.cons (α := fun _ ↦ F) 0 a 0 ⋅ z ^ (0 : Fin (n + 1)).val +
        ∑ i : Fin n, Fin.cons (α := fun _ ↦ F) 0 a i.succ ⋅ z ^ i.succ.val
    := sum_fin_successor _
  By cons_first, (∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ F) 0 a i ⋅ z ^ i.val) =
      ∑ i : Fin n, Fin.cons (α := fun _ ↦ F) 0 a i.succ ⋅ z ^ i.succ.val
    := by rw [this, cons_first]; ring
  By sum_equal, (∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ F) 0 a i ⋅ z ^ i.val) =
      ∑ i : Fin n, z ⋅ (a i ⋅ z ^ i.val)
    := by
      rw [this]
      exact sum_equal (fun i _ ↦
        ‹∀ i : Fin n, Fin.cons (α := fun _ ↦ F) 0 a i.succ ⋅ z ^ i.succ.val = z ⋅ (a i ⋅ z ^ i.val)› i)
  By mul_sum, (∑ i : Fin (n + 1), Fin.cons (α := fun _ ↦ F) 0 a i ⋅ z ^ i.val) =
      z ⋅ ∑ i, a i ⋅ z ^ i.val
    := by rw [this]; exact (mul_sum (S := Finset.univ) (f := fun i ↦ a i ⋅ z ^ i.val) (a := z)).symm

Theorem extend_coefficient_sum
  Let n ∈ ℕ and a : Fin n → F and z ∈ F
  Then (∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ F) a 0 i ⋅ z ^ i.val) = ∑ i, a i ⋅ z ^ i.val
Proof
  We claim that (∀ i : Fin n, Fin.snoc (α := fun _ ↦ F) a 0 i.castSucc ⋅ z ^ i.castSucc.val = a i ⋅ z ^ i.val)
    Let i ∈ Fin n
    By Arta.Almanac.FiniteSets.snoc_castSucc,
        Fin.snoc (α := fun _ ↦ F) a 0 i.castSucc ⋅ z ^ i.castSucc.val = a i ⋅ z ^ i.val
      := by rw [Arta.Almanac.FiniteSets.snoc_castSucc]; exact rfl
  By sum_initial_last, (∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ F) a 0 i ⋅ z ^ i.val) =
      (∑ i : Fin n, Fin.snoc (α := fun _ ↦ F) a 0 i.castSucc ⋅ z ^ i.castSucc.val) +
        Fin.snoc (α := fun _ ↦ F) a 0 (Fin.last n) ⋅ z ^ (Fin.last n).val
    := sum_initial_last _
  By Arta.Almanac.FiniteSets.snoc_last,
      (∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ F) a 0 i ⋅ z ^ i.val) =
        ∑ i : Fin n, Fin.snoc (α := fun _ ↦ F) a 0 i.castSucc ⋅ z ^ i.castSucc.val
    := by rw [this, Arta.Almanac.FiniteSets.snoc_last]; ring
  By sum_equal, (∑ i : Fin (n + 1), Fin.snoc (α := fun _ ↦ F) a 0 i ⋅ z ^ i.val) = ∑ i, a i ⋅ z ^ i.val
    := by
      rw [this]
      exact sum_equal (fun i _ ↦
        ‹∀ i : Fin n, Fin.snoc (α := fun _ ↦ F) a 0 i.castSucc ⋅ z ^ i.castSucc.val = a i ⋅ z ^ i.val› i)

Theorem linear_factors_coefficients
  Let n ∈ ℕ and μ : Fin n → F
  Then ∃ a : Fin (n + 1) → F,
    (∀ z : F, (∏ i, (z - μ i)) = ∑ j, a j ⋅ z ^ j.val) ∧
    a (Fin.last n) = 1 ∧
    ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i, μ i)
Proof
  We use induction on n, for every μ
  Case 0
    Take fun _ ↦ 1
    We claim that (∀ z : F, (∏ i : Fin 0, (z - μ i)) =
        ∑ j : Fin 1, 1 ⋅ z ^ j.val)
      Let z ∈ F
      By product_empty, sum_initial_last and sum_fin_zero,
          (∏ i : Fin 0, (z - μ i)) = ∑ j : Fin 1, 1 ⋅ z ^ j.val
        := by rw [product_empty, sum_initial_last, sum_fin_zero]; simp only [Fin.val_last]; ring
    We claim that (∀ j : Fin 1, j.val + 1 = 0 → 1 = -(∑ i : Fin 0, μ i))
      Let j ∈ Fin 1
      Suppose j.val + 1 = 0
      Thus 1 = -(∑ i : Fin 0, μ i)
        := by omega
    Then ((∀ z : F, (∏ i : Fin 0, (z - μ i)) = ∑ j : Fin 1, 1 ⋅ z ^ j.val) ∧
        (1 : F) = 1 ∧ ∀ j : Fin 1, j.val + 1 = 0 → 1 = -(∑ i : Fin 0, μ i))
      := ⟨‹∀ z : F, (∏ i : Fin 0, (z - μ i)) = ∑ j : Fin 1, (1 : F) ⋅ z ^ j.val›, rfl, this⟩
  Case n + 1
    By the induction hypothesis, choose a : Fin (n + 1) → F such that
        (∀ z : F, (∏ i : Fin n, (z - μ i.castSucc)) = ∑ j, a j ⋅ z ^ j.val) ∧
        a (Fin.last n) = 1 ∧
        ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i : Fin n, μ i.castSucc)
      := ih (fun i ↦ μ i.castSucc)
    Define b = fun j : Fin (n + 1 + 1) ↦
      Fin.cons (α := fun _ ↦ F) 0 a j - μ (Fin.last n) ⋅ Fin.snoc (α := fun _ ↦ F) a 0 j
    We claim that (∀ z : F, (∏ i, (z - μ i)) = ∑ j, b j ⋅ z ^ j.val)
      Let z ∈ F
      We claim that (∀ j : Fin (n + 1 + 1), b j ⋅ z ^ j.val =
          Fin.cons (α := fun _ ↦ F) 0 a j ⋅ z ^ j.val - μ (Fin.last n) ⋅ (Fin.snoc (α := fun _ ↦ F) a 0 j ⋅ z ^ j.val))
        Let j ∈ Fin (n + 1 + 1)
        Then b j ⋅ z ^ j.val =
            Fin.cons (α := fun _ ↦ F) 0 a j ⋅ z ^ j.val - μ (Fin.last n) ⋅ (Fin.snoc (α := fun _ ↦ F) a 0 j ⋅ z ^ j.val)
          := by simp only [b]; ring
      By sum_equal, (∑ j, b j ⋅ z ^ j.val) =
          ∑ j, (Fin.cons (α := fun _ ↦ F) 0 a j ⋅ z ^ j.val -
            μ (Fin.last n) ⋅ (Fin.snoc (α := fun _ ↦ F) a 0 j ⋅ z ^ j.val))
        := sum_equal (fun j _ ↦ this j)
      By sum_subtract, (∑ j, b j ⋅ z ^ j.val) =
          (∑ j, Fin.cons (α := fun _ ↦ F) 0 a j ⋅ z ^ j.val) -
            ∑ j, μ (Fin.last n) ⋅ (Fin.snoc (α := fun _ ↦ F) a 0 j ⋅ z ^ j.val)
        := by rw [this]; exact sum_subtract _ _ _
      By shift_coefficient_sum, mul_sum and extend_coefficient_sum,
          (∑ j, b j ⋅ z ^ j.val) =
            z ⋅ (∑ j, a j ⋅ z ^ j.val) - μ (Fin.last n) ⋅ ∑ j, a j ⋅ z ^ j.val
        := by rw [this, shift_coefficient_sum, ← mul_sum, extend_coefficient_sum]
      By product_last, (∏ i, (z - μ i)) = ∑ j, b j ⋅ z ^ j.val
        := by rw [product_last,
          (‹(∀ z : F, (∏ i : Fin n, (z - μ i.castSucc)) = ∑ j, a j ⋅ z ^ j.val) ∧
            a (Fin.last n) = 1 ∧
            ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i : Fin n, μ i.castSucc)›.1 z),
          this]; ring
    We have Fin.last (n + 1) = (Fin.last n).succ
      := Fin.ext rfl
    We have b (Fin.last (n + 1)) = 1
      := by simp only [b, Arta.Almanac.FiniteSets.snoc_last]; rw [this, cons_rest,
          ‹(∀ z : F, (∏ i : Fin n, (z - μ i.castSucc)) = ∑ j, a j ⋅ z ^ j.val) ∧
            a (Fin.last n) = 1 ∧
            ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i : Fin n, μ i.castSucc)›.2.1]; ring
    We claim that (∀ j : Fin (n + 1 + 1), j.val + 1 = n + 1 → b j = -(∑ i, μ i))
      Let j ∈ Fin (n + 1 + 1)
      Suppose j.val + 1 = n + 1
      Then j = (Fin.last n).castSucc
        := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
      By Arta.Almanac.FiniteSets.snoc_castSucc,
          Fin.snoc (α := fun _ ↦ F) a 0 j = 1
        := by rw [this, Arta.Almanac.FiniteSets.snoc_castSucc]; exact ‹(∀ z : F, (∏ i : Fin n, (z - μ i.castSucc)) = ∑ j, a j ⋅ z ^ j.val) ∧
            a (Fin.last n) = 1 ∧
            ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i : Fin n, μ i.castSucc)›.2.1
      We consider the cases n = 0 and n ≠ 0
      Case n = 0
        By sum_fin_empty, (∑ i : Fin n, μ i.castSucc) = 0
          := sum_fin_empty _ ‹n = 0›
        We have j = 0
          := Fin.ext (by simp only [Fin.val_zero]; omega)
        Then Fin.cons (α := fun _ ↦ F) 0 a j = 0
          := by rw [this, cons_first]
        By sum_initial_last, b j = -(∑ i, μ i)
          := by simp only [b]; rw [this, ‹Fin.snoc (α := fun _ ↦ F) a 0 j = 1›,
            sum_initial_last, ‹(∑ i : Fin n, μ i.castSucc) = 0›]; ring
      Case n ≠ 0
        We have n - 1 < n + 1
          := by omega
        We have n - 1 + 1 = n
          := by omega
        Choose k ∈ Fin (n + 1) such that k.val + 1 = n
          := ⟨⟨n - 1, ‹n - 1 < n + 1›⟩, this⟩
        We have j = k.succ
          := Fin.ext (by simp only [Fin.val_succ]; omega)
        By cons_rest, Fin.cons (α := fun _ ↦ F) 0 a j = a k
          := by rw [this, cons_rest]
        We have a k = -(∑ i : Fin n, μ i.castSucc)
          := ‹(∀ z : F, (∏ i : Fin n, (z - μ i.castSucc)) = ∑ j, a j ⋅ z ^ j.val) ∧
            a (Fin.last n) = 1 ∧
            ∀ j : Fin (n + 1), j.val + 1 = n → a j = -(∑ i : Fin n, μ i.castSucc)›.2.2 k
              ‹k.val + 1 = n›
        By sum_initial_last, b j = -(∑ i, μ i)
          := by simp only [b]; rw [‹Fin.cons (α := fun _ ↦ F) 0 a j = a k›, ‹Fin.snoc (α := fun _ ↦ F) a 0 j = 1›, this, sum_initial_last]; ring
    Take b
    Then ((∀ z : F, (∏ i, (z - μ i)) = ∑ j, b j ⋅ z ^ j.val) ∧
        b (Fin.last (n + 1)) = 1 ∧
        ∀ j : Fin (n + 1 + 1), j.val + 1 = n + 1 → b j = -(∑ i, μ i))
      := ⟨‹∀ z : F, (∏ i, (z - μ i)) = ∑ j, b j ⋅ z ^ j.val›,
        ‹b (Fin.last (n + 1)) = 1›, this⟩

section Coefficients

Throughout, suppose Infinite F

Theorem represented_polynomial_coefficient
  Let n ∈ ℕ and a : Fin (n + 1) → F and p : F → F
  Suppose ∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val
  Let j ∈ Fin (n + 1)
  Then polynomialCoefficient p j.val = a j
Proof
  Because ∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val, p is a polynomial function
    := ⟨n, a, (‹∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val›)⟩
  By polynomialCoefficient, polynomialCoefficient p j.val =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i.val = j.val), a i
    := (polynomialCoefficient_spec p j.val).1 this n a (‹∀ z : F, p z = ∑ j, a j ⋅ z ^ j.val›)
  By Arta.Almanac.FiniteSums.sum_filter_index, the desired result holds
    := by rw [this]; exact Arta.Almanac.FiniteSums.sum_filter_index a j

end Coefficients

end Arta.Almanac.PolynomialFunctions
