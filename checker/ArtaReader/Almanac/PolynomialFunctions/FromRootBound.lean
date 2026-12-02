import ArtaReader.Almanac.PolynomialFunctions.Predicates
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.RealOrComplex

/-!
Coefficient uniqueness from an explicitly supplied bound on roots. A book may
use its own root theorem, including a cited premise, without acquiring the
library's independent proof of polynomial extensionality.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets Arta.Almanac.FiniteSets Arta.Almanac.FiniteSums
open Arta.Almanac.Functions Arta.Almanac.RealOrComplex
open scoped BigOperators Classical

section ScalarField

variable {F : Type*}
Throughout, suppose F is ℝ or ℂ.

Theorem scalar_infinite
  Infinite F.
Proof
  We have (fun n : ℕ ↦ (n : F)) is injective
    := Nat.cast_injective
  Since (fun n : ℕ ↦ (n : F)) is injective, Infinite F
    := Infinite.of_injective (fun n : ℕ ↦ (n : F)) this

end ScalarField

-- Books open this scope to obtain the mathematical instance from a chunk theorem.
attribute [scoped instance] scalar_infinite

variable {F : Type*}
Throughout, suppose _root_.Field F.

section RootBound

Throughout, suppose Infinite F.

Theorem zero_polynomial_coefficients_of_root_bound
  Suppose ∀ k : ℕ, 0 < k → ∀ p : F → F, HasDegree p k →
    ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ k.
  Let m ∈ ℕ and a : Fin (m + 1) → F.
  Suppose ∀ z : F, (∑ j, a j ⋅ z ^ j.val) = 0.
  Then ∀ j, a j = 0.
Proof
  We claim that ¬ ∃ j, a j ≠ 0
    Suppose ∃ j, a j ≠ 0
    Define nonzero = fun j : Fin (m + 1) ↦ a j ≠ 0
    Choose k ∈ Fin (m + 1) such that a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k
        using greatest_finite_index
      := greatest_finite_index (P := nonzero) ‹∃ j, a j ≠ 0›
    Define b = padFinite a (k.val + 1)
    We have b (Fin.last k.val) = a k using padFinite_value
      := padFinite_value (a := a) (i := Fin.last k.val) (j := k) rfl
    Hence b (Fin.last k.val) ≠ 0
      := by rw [this]; exact ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.1
    We claim that ∀ j, k.val < j.val → a j = 0
      Let j ∈ Fin (m + 1)
      Suppose k.val < j.val
      Suppose for a contradiction that a j ≠ 0
      We have j ≤ k
        := ‹a k ≠ 0 ∧ ∀ j, a j ≠ 0 → j ≤ k›.2 j this
      This is a contradiction
    We claim that ∀ z : F, 0 = ∑ j, b j ⋅ z ^ j.val
      Let z ∈ F
      By sum_prefix_zero_tail, (∑ j, a j ⋅ z ^ j.val) = ∑ j, b j ⋅ z ^ j.val
        := sum_prefix_zero_tail (a := a) (k := k) (f := fun j ↦ z ^ j)
          ‹∀ j, k.val < j.val → a j = 0›
      Hence 0 = ∑ j, b j ⋅ z ^ j.val
        := by rw [← this, ‹∀ z : F, (∑ j, a j ⋅ z ^ j.val) = 0› z]
    We consider the cases of k.val = 0
    Case k.val = 0
      We have 0 = ∑ j, b j ⋅ 1 ^ j.val
        := ‹∀ z : F, (0 : F) = ∑ j, b j ⋅ z ^ j.val› 1
      By sum_at_zero_size, (∑ j, b j ⋅ 1 ^ j.val) =
          b (Fin.last k.val) ⋅ 1 ^ (Fin.last k.val).val
        := sum_at_zero_size (f := fun j ↦ b j ⋅ (1 : F) ^ j.val) ‹k.val = 0›
      We have 0 = b (Fin.last k.val)
        := by rw [‹(0 : F) = ∑ j, b j ⋅ (1 : F) ^ j.val›, this]; ring
      This is a contradiction
    Case ¬ k.val = 0
      We have HasDegree (0 : F → F) k.val
        := ⟨b, ‹b (Fin.last k.val) ≠ 0›,
          ‹∀ z : F, (0 : F) = ∑ j, b j ⋅ z ^ j.val›⟩
      Because ∀ k : ℕ, 0 < k → ∀ p : F → F, HasDegree p k → ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ k, choose S : Finset F such that
          (∀ z : F, z ∈ S ↔ (0 : F → F) z = 0) ∧ S.card ≤ k.val
        := (‹∀ k : ℕ, 0 < k → ∀ p : F → F, HasDegree p k → ∃ S : Finset F, (∀ z : F, z ∈ S ↔ p z = 0) ∧ S.card ≤ k›) k.val (by omega) (0 : F → F) this
      Choose z ∈ F such that z ∉ S using Infinite.exists_notMem_finset
        := Infinite.exists_notMem_finset S
      We have z ∈ S
        := (‹(∀ z : F, z ∈ S ↔ (0 : F → F) z = 0) ∧ S.card ≤ k.val›.1 z).mpr rfl
      This is a contradiction
  Let j ∈ Fin (m + 1)
  Suppose for a contradiction that a j ≠ 0
  We have ∃ j, a j ≠ 0
    := ⟨j, this⟩
  This is a contradiction

end RootBound

Theorem polynomial_coefficients_unique_of_zero_coefficients
  Suppose ∀ k : ℕ, ∀ c : Fin (k + 1) → F,
    (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0.
  Let m, n ∈ ℕ and a : Fin (m + 1) → F and b : Fin (n + 1) → F.
  Suppose ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val.
  Then (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
    (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
    (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j).
Proof
  Define N = max m n + 1
  Define A = padFinite a N
  Define B = padFinite b N
  Define d = fun i : Fin N ↦ A i - B i
  We claim that ∀ z : F, (∑ i, d i ⋅ z ^ i.val) = 0
    Let z ∈ F
    By sum_padFinite, (∑ i, A i ⋅ z ^ i.val) = ∑ j, a j ⋅ z ^ j.val
      := sum_padFinite (a := a) (f := fun j ↦ z ^ j) (by unfold N; omega)
    By sum_padFinite, (∑ i, B i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := sum_padFinite (a := b) (f := fun j ↦ z ^ j) (by unfold N; omega)
    We have (∑ i, A i ⋅ z ^ i.val) = ∑ i, B i ⋅ z ^ i.val
      := by rw [‹(∑ i, A i ⋅ z ^ i.val) = ∑ j, a j ⋅ z ^ j.val›,
        ‹∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val› z, this]
    We claim that ∀ i : Fin N, d i ⋅ z ^ i.val = A i ⋅ z ^ i.val - B i ⋅ z ^ i.val
      Let i ∈ Fin N
      Then d i ⋅ z ^ i.val = A i ⋅ z ^ i.val - B i ⋅ z ^ i.val
        := by unfold d; ring
    By sum_equal and sum_subtract, (∑ i, d i ⋅ z ^ i.val) =
        (∑ i, A i ⋅ z ^ i.val) - ∑ i, B i ⋅ z ^ i.val
      := by
        rw [sum_equal (S := Finset.univ) (fun i _ ↦ this i)]
        exact sum_subtract (S := Finset.univ) (fun i ↦ A i ⋅ z ^ i.val) (fun i ↦ B i ⋅ z ^ i.val)
    Hence (∑ i, d i ⋅ z ^ i.val) = 0
      := by rw [this, ‹(∑ i, A i ⋅ z ^ i.val) = ∑ i, B i ⋅ z ^ i.val›]; ring
  Because ∀ k : ℕ, ∀ c : Fin (k + 1) → F, (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0, ∀ i, d i = 0
    := (‹∀ k : ℕ, ∀ c : Fin (k + 1) → F, (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0›) (max m n) d this
  We claim that ∀ i : Fin N, A i = B i
    Let i ∈ Fin N
    Then d i = 0
      := ‹∀ i, d i = 0› i
    By sub_eq_zero, A i = B i
      := sub_eq_zero.mp this
  We claim that ∀ i : Fin (m + 1), n < i.val → a i = 0
    Let i ∈ Fin (m + 1)
    Suppose n < i.val
    Choose k ∈ Fin N such that k.val = i.val
      := ⟨⟨i.val, by unfold N; omega⟩, rfl⟩
    By padFinite_value, A k = a i
      := padFinite_value (a := a) (i := k) (j := i) ‹k.val = i.val›
    By padFinite_zero, B k = 0
      := padFinite_zero (a := b) (i := k) (by omega)
    Thus a i = 0
      := by rw [← ‹A k = a i›, ‹∀ i : Fin N, A i = B i› k, this]
  We claim that ∀ j : Fin (n + 1), m < j.val → b j = 0
    Let j ∈ Fin (n + 1)
    Suppose m < j.val
    Choose k ∈ Fin N such that k.val = j.val
      := ⟨⟨j.val, by unfold N; omega⟩, rfl⟩
    By padFinite_value, B k = b j
      := padFinite_value (a := b) (i := k) (j := j) ‹k.val = j.val›
    By padFinite_zero, A k = 0
      := padFinite_zero (a := a) (i := k) (by omega)
    Thus b j = 0
      := by rw [← ‹B k = b j›, ← ‹∀ i : Fin N, A i = B i› k, this]
  We claim that ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j
    Let i ∈ Fin (m + 1)
    Let j ∈ Fin (n + 1)
    Suppose i.val = j.val
    Choose k ∈ Fin N such that k.val = i.val
      := ⟨⟨i.val, by unfold N; omega⟩, rfl⟩
    By padFinite_value, A k = a i
      := padFinite_value (a := a) (i := k) (j := i) ‹k.val = i.val›
    Then k.val = j.val
      := by omega
    By padFinite_value, B k = b j
      := padFinite_value (a := b) (i := k) (j := j) this
    Thus a i = b j
      := by rw [← ‹A k = a i›, ‹∀ i : Fin N, A i = B i› k, this]
  Thus (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0) ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (n + 1), i.val = j.val → a i = b j), as desired
    := ⟨‹∀ i : Fin (m + 1), n < i.val → a i = 0›,
      ‹∀ j : Fin (n + 1), m < j.val → b j = 0›, this⟩

Theorem hasDegree_ne_zero_of_zero_coefficients
  Suppose ∀ k : ℕ, ∀ c : Fin (k + 1) → F,
    (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0.
  Let p : F → F and m ∈ ℕ.
  Suppose HasDegree p m.
  Then p ≠ 0.
Proof
  Suppose for a contradiction that p = 0
  Choose a : Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹HasDegree p m›
  We claim that ∀ z : F, (∑ k, a k ⋅ z ^ k.val) = 0
    Let z ∈ F
    Then (∑ k, a k ⋅ z ^ k.val) = 0
      := by rw [← ‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2 z,
        ‹p = 0›]; exact rfl
  Because ∀ k : ℕ, ∀ c : Fin (k + 1) → F, (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0, a (Fin.last m) = 0
    := (‹∀ k : ℕ, ∀ c : Fin (k + 1) → F, (∀ z : F, (∑ j, c j ⋅ z ^ j.val) = 0) → ∀ j, c j = 0›) m a this (Fin.last m)
  This is a contradiction

Theorem hasDegree_unique_of_coefficients_unique
  Suppose ∀ j k : ℕ, ∀ a : Fin (j + 1) → F, ∀ b : Fin (k + 1) → F,
    (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val) →
      (∀ i : Fin (j + 1), k < i.val → a i = 0) ∧
      (∀ i : Fin (k + 1), j < i.val → b i = 0) ∧
      (∀ i : Fin (j + 1), ∀ l : Fin (k + 1), i.val = l.val → a i = b l).
  Let p : F → F and m, n ∈ ℕ.
  Suppose HasDegree p m and HasDegree p n.
  Then m = n.
Proof
  Choose a : Fin (m + 1) → F such that
      a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹HasDegree p m›
  Choose b : Fin (n + 1) → F such that
      b (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ k, b k ⋅ z ^ k.val
    := ‹HasDegree p n›
  We claim that ∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
    Let z ∈ F
    We have (∑ i, a i ⋅ z ^ i.val) = p z
      := (‹a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val›.2 z).symm
    Thus (∑ i, a i ⋅ z ^ i.val) = ∑ j, b j ⋅ z ^ j.val
      := by rw [this]; exact ‹b (Fin.last n) ≠ 0 ∧ ∀ z : F, p z = ∑ k, b k ⋅ z ^ k.val›.2 z
  Because ∀ j k : ℕ, ∀ a : Fin (j + 1) → F, ∀ b : Fin (k + 1) → F, (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val) → (∀ i : Fin (j + 1), k < i.val → a i = 0) ∧ (∀ i : Fin (k + 1), j < i.val → b i = 0) ∧ (∀ i : Fin (j + 1), ∀ l : Fin (k + 1), i.val = l.val → a i = b l), (∀ i : Fin (m + 1), n < i.val → a i = 0) ∧
      (∀ j : Fin (n + 1), m < j.val → b j = 0)
    := ⟨((‹∀ j k : ℕ, ∀ a : Fin (j + 1) → F, ∀ b : Fin (k + 1) → F, (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val) → (∀ i : Fin (j + 1), k < i.val → a i = 0) ∧ (∀ i : Fin (k + 1), j < i.val → b i = 0) ∧ (∀ i : Fin (j + 1), ∀ l : Fin (k + 1), i.val = l.val → a i = b l)›) m n a b this).1,
      ((‹∀ j k : ℕ, ∀ a : Fin (j + 1) → F, ∀ b : Fin (k + 1) → F, (∀ z : F, (∑ i, a i ⋅ z ^ i.val) = ∑ i, b i ⋅ z ^ i.val) → (∀ i : Fin (j + 1), k < i.val → a i = 0) ∧ (∀ i : Fin (k + 1), j < i.val → b i = 0) ∧ (∀ i : Fin (j + 1), ∀ l : Fin (k + 1), i.val = l.val → a i = b l)›) m n a b this).2.1⟩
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

end Arta.Almanac.PolynomialFunctions
