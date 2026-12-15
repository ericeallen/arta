-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader.Almanac.Reals

import ArtaReader
import ArtaReader.Almanac.OrderedArithmetic
import ArtaReader.Almanac.LeanLibrary.Nat

set_option maxHeartbeats 1600000

namespace OAI

arta_book

noncomputable section

namespace Paper320

open Arta.Almanac.Reals

def normalizedMax (M : ℝ) (n : ℕ) (s₀ s₁ : ℝ) : ℝ :=
  if 0 < M then max (s₀ / M ^ n) (s₁ / M ^ (n + 1)) else 0

Lemma normalizedMax_nonneg
  Let M, s₀, s₁ ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Suppose 0 ≤ s₀.
  Then 0 ≤ normalizedMax M n s₀ s₁.
Proof
  By power_positive, 0 < M ^ n
    := power_positive (n := n) ‹0 < M›
  By divide_nonnegative, 0 ≤ s₀ / M ^ n
    := divide_nonnegative ‹0 ≤ s₀› this
  By le_maximum_left, s₀ / M ^ n ≤ normalizedMax M n s₀ s₁
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact le_maximum_left _ _
  Hence 0 ≤ normalizedMax M n s₀ s₁, as desired
    := by linarith

Lemma le_normalizedMax_zero
  Let M, s₀, s₁ ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Then s₀ ≤ normalizedMax M n s₀ s₁ ⋅ M ^ n.
Proof
  By power_positive, 0 < M ^ n
    := power_positive (n := n) ‹0 < M›
  By le_maximum_left, s₀ / M ^ n ≤ normalizedMax M n s₀ s₁
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact le_maximum_left _ _
  By divide_le_iff, s₀ ≤ normalizedMax M n s₀ s₁ ⋅ M ^ n, as desired
    := (divide_le_iff _ _ ‹0 < M ^ n›).mp this

Lemma le_normalizedMax_one
  Let M, s₀, s₁ ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Then s₁ ≤ normalizedMax M n s₀ s₁ ⋅ M ^ (n + 1).
Proof
  By power_positive, 0 < M ^ (n + 1)
    := power_positive (n := n + 1) ‹0 < M›
  By le_maximum_right, s₁ / M ^ (n + 1) ≤ normalizedMax M n s₀ s₁
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact le_maximum_right _ _
  By divide_le_iff, s₁ ≤ normalizedMax M n s₀ s₁ ⋅ M ^ (n + 1), as desired
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1)›).mp this

Lemma normalizedMax_le
  Let M, s₀, s₁, u ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Suppose s₀ ≤ u ⋅ M ^ n.
  Suppose s₁ ≤ u ⋅ M ^ (n + 1).
  Then normalizedMax M n s₀ s₁ ≤ u.
Proof
  By power_positive, 0 < M ^ n
    := power_positive (n := n) ‹0 < M›
  By power_positive, 0 < M ^ (n + 1)
    := power_positive (n := n + 1) ‹0 < M›
  By divide_le_iff, s₀ / M ^ n ≤ u
    := (divide_le_iff _ _ ‹0 < M ^ n›).mpr ‹s₀ ≤ u ⋅ M ^ n›
  By divide_le_iff, s₁ / M ^ (n + 1) ≤ u
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1)›).mpr ‹s₁ ≤ u ⋅ M ^ (n + 1)›
  By maximum_le, normalizedMax M n s₀ s₁ ≤ u, as desired
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact (maximum_le _ _ _).mpr ⟨‹s₀ / M ^ n ≤ u›, this⟩

Lemma raw_profiles_step
  Let M, r, ε, u, v, p ∈ ℝ.
  Suppose 0 < M.
  Suppose 0 ≤ p.
  Suppose 0 ≤ u.
  Suppose 0 ≤ v.
  Suppose 0 ≤ r.
  Suppose r ≤ ε ⋅ M.
  Suppose 16 ≤ ε ⋅ M.
  Let s₀, s₁, j₀, j₁, s₀', s₁', j₀', j₁' ∈ ℝ.
  Suppose s₀ ≤ u ⋅ p.
  Suppose s₁ ≤ u ⋅ (p ⋅ M).
  Suppose j₀ ≤ v ⋅ p.
  Suppose j₁ ≤ v ⋅ (p ⋅ M).
  Suppose s₀' ≤ 16 ⋅ s₀ + s₁ + 3 ⋅ j₁.
  Suppose s₁' ≤ M ^ 2 ⋅ s₀ + r ⋅ s₁.
  Suppose j₀' ≤ 16 ⋅ s₀ + 3 ⋅ j₁.
  Suppose j₁' ≤ M ^ 2 ⋅ j₀ + r ⋅ s₁.
  Then s₀' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M) ∧
      s₁' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M) ∧
      j₀' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M) ∧
      j₁' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M).
Proof
  By multiply_le_left, 16 ⋅ s₀ ≤ 16 ⋅ (u ⋅ p)
    := multiply_le_left ‹s₀ ≤ u ⋅ p› (by norm_num)
  By multiply_nonnegative, 0 ≤ u ⋅ p
    := multiply_nonnegative ‹0 ≤ u› ‹0 ≤ p›
  By multiply_le_right, 16 ⋅ (u ⋅ p) ≤ ε ⋅ M ⋅ (u ⋅ p)
    := multiply_le_right ‹16 ≤ ε ⋅ M› this
  Hence 16 ⋅ s₀ ≤ ε ⋅ M ⋅ (u ⋅ p)
    := by linarith only [‹16 ⋅ s₀ ≤ 16 ⋅ (u ⋅ p)›, ‹16 ⋅ (u ⋅ p) ≤ ε ⋅ M ⋅ (u ⋅ p)›]
  By multiply_nonnegative, 0 ≤ p ⋅ M
    := multiply_nonnegative ‹0 ≤ p› (by linarith)
  By multiply_nonnegative, 0 ≤ u ⋅ (p ⋅ M)
    := multiply_nonnegative ‹0 ≤ u› this
  By multiply_le_left, r ⋅ s₁ ≤ r ⋅ (u ⋅ (p ⋅ M))
    := multiply_le_left ‹s₁ ≤ u ⋅ (p ⋅ M)› ‹0 ≤ r›
  By multiply_le_right, r ⋅ (u ⋅ (p ⋅ M)) ≤ ε ⋅ M ⋅ (u ⋅ (p ⋅ M))
    := multiply_le_right ‹r ≤ ε ⋅ M› ‹0 ≤ u ⋅ (p ⋅ M)›
  Hence r ⋅ s₁ ≤ ε ⋅ M ⋅ (u ⋅ (p ⋅ M))
    := by linarith only [‹r ⋅ s₁ ≤ r ⋅ (u ⋅ (p ⋅ M))›, ‹r ⋅ (u ⋅ (p ⋅ M)) ≤ ε ⋅ M ⋅ (u ⋅ (p ⋅ M))›]
  By multiply_le_left, 3 ⋅ j₁ ≤ 3 ⋅ (v ⋅ (p ⋅ M))
    := multiply_le_left ‹j₁ ≤ v ⋅ (p ⋅ M)› (by norm_num)
  Hence s₀' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M)
    := by nlinarith only [‹s₀' ≤ 16 ⋅ s₀ + s₁ + 3 ⋅ j₁›, ‹16 ⋅ s₀ ≤ ε ⋅ M ⋅ (u ⋅ p)›, ‹s₁ ≤ u ⋅ (p ⋅ M)›, ‹3 ⋅ j₁ ≤ 3 ⋅ (v ⋅ (p ⋅ M))›]
  We have 0 ≤ M ^ 2
    := by positivity
  By multiply_le_left, M ^ 2 ⋅ s₀ ≤ M ^ 2 ⋅ (u ⋅ p)
    := multiply_le_left ‹s₀ ≤ u ⋅ p› this
  We have 0 ≤ p ⋅ M ⋅ M
    := multiply_nonnegative ‹0 ≤ p ⋅ M› (by linarith)
  We have 0 ≤ v ⋅ (p ⋅ M ⋅ M)
    := multiply_nonnegative ‹0 ≤ v› this
  Hence s₁' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M)
    := by nlinarith only [‹s₁' ≤ M ^ 2 ⋅ s₀ + r ⋅ s₁›, ‹M ^ 2 ⋅ s₀ ≤ M ^ 2 ⋅ (u ⋅ p)›, ‹r ⋅ s₁ ≤ ε ⋅ M ⋅ (u ⋅ (p ⋅ M))›, ‹0 ≤ v ⋅ (p ⋅ M ⋅ M)›]
  Hence j₀' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M)
    := by nlinarith only [‹j₀' ≤ 16 ⋅ s₀ + 3 ⋅ j₁›, ‹16 ⋅ s₀ ≤ ε ⋅ M ⋅ (u ⋅ p)›, ‹3 ⋅ j₁ ≤ 3 ⋅ (v ⋅ (p ⋅ M))›]
  By multiply_le_left, M ^ 2 ⋅ j₀ ≤ M ^ 2 ⋅ (v ⋅ p)
    := multiply_le_left ‹j₀ ≤ v ⋅ p› ‹0 ≤ M ^ 2›
  Hence j₁' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M)
    := by nlinarith only [‹j₁' ≤ M ^ 2 ⋅ j₀ + r ⋅ s₁›, ‹M ^ 2 ⋅ j₀ ≤ M ^ 2 ⋅ (v ⋅ p)›, ‹r ⋅ s₁ ≤ ε ⋅ M ⋅ (u ⋅ (p ⋅ M))›, ‹0 ≤ v ⋅ (p ⋅ M ⋅ M)›]
  Then s₀' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M) ∧
      s₁' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M) ∧
      j₀' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M) ∧ j₁' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M), as desired
    := ⟨‹s₀' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M)›, ‹s₁' ≤ ((1 + ε) ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M ⋅ M)›, ‹j₀' ≤ (ε ⋅ u + 3 ⋅ v) ⋅ (p ⋅ M)›, this⟩

Lemma normalized_profile_components
  Let M, r ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Suppose 0 ≤ r.
  Let s₀, s₁, j₀, j₁, s₀', s₁', j₀', j₁' ∈ ℝ.
  Suppose s₀' ≤ 16 ⋅ s₀ + s₁ + 3 ⋅ j₁.
  Suppose s₁' ≤ M ^ 2 ⋅ s₀ + r ⋅ s₁.
  Suppose j₀' ≤ 16 ⋅ s₀ + 3 ⋅ j₁.
  Suppose j₁' ≤ M ^ 2 ⋅ j₀ + r ⋅ s₁.
  Then s₀' / M ^ (n + 1) ≤ (1 + 16 / M) ⋅ normalizedMax M n s₀ s₁ + 3 ⋅ normalizedMax M n j₀ j₁ ∧
      s₁' / M ^ (n + 1 + 1) ≤ (1 + r / M) ⋅ normalizedMax M n s₀ s₁ ∧
      j₀' / M ^ (n + 1) ≤ (16 / M) ⋅ normalizedMax M n s₀ s₁ + 3 ⋅ normalizedMax M n j₀ j₁ ∧
      j₁' / M ^ (n + 1 + 1) ≤ (r / M) ⋅ normalizedMax M n s₀ s₁ + normalizedMax M n j₀ j₁.
Proof
  Let u = normalizedMax M n s₀ s₁
  Let v = normalizedMax M n j₀ j₁
  By le_normalizedMax_zero, s₀ ≤ u ⋅ M ^ n
    := le_normalizedMax_zero (M := M) (s₀ := s₀) (s₁ := s₁) (n := n) ‹0 < M›
  By le_normalizedMax_one, s₁ ≤ u ⋅ M ^ (n + 1)
    := le_normalizedMax_one (M := M) (s₀ := s₀) (s₁ := s₁) (n := n) ‹0 < M›
  By le_normalizedMax_zero, j₀ ≤ v ⋅ M ^ n
    := le_normalizedMax_zero (M := M) (s₀ := j₀) (s₁ := j₁) (n := n) ‹0 < M›
  By le_normalizedMax_one, j₁ ≤ v ⋅ M ^ (n + 1)
    := le_normalizedMax_one (M := M) (s₀ := j₀) (s₁ := j₁) (n := n) ‹0 < M›
  By positive_nonzero, M ≠ 0
    := positive_nonzero ‹0 < M›
  By divide_multiply_cancel, (16 / M) ⋅ M = 16
    := divide_multiply_cancel (a := 16) ‹M ≠ 0›
  By divide_multiply_cancel, (r / M) ⋅ M = r
    := divide_multiply_cancel (a := r) ‹M ≠ 0›
  By power_positive, 0 < M ^ (n + 1)
    := power_positive (n := n + 1) ‹0 < M›
  By power_positive, 0 < M ^ (n + 1 + 1)
    := power_positive (n := n + 1 + 1) ‹0 < M›
  We have s₀' ≤ 16 ⋅ (u ⋅ M ^ n) + u ⋅ M ^ (n + 1) + 3 ⋅ (v ⋅ M ^ (n + 1))
    := by nlinarith
  By power_successor,
      16 ⋅ (u ⋅ M ^ n) + u ⋅ M ^ (n + 1) + 3 ⋅ (v ⋅ M ^ (n + 1)) =
        ((1 + 16 / M) ⋅ u + 3 ⋅ v) ⋅ M ^ (n + 1)
    := by simp only [power_successor]; nlinarith [congrArg (fun z ↦ z ⋅ (u ⋅ M ^ n)) ‹(16 / M) ⋅ M = 16›]
  By divide_le_iff, s₀' / M ^ (n + 1) ≤ (1 + 16 / M) ⋅ u + 3 ⋅ v
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1)›).mpr (by linarith only [‹s₀' ≤ 16 ⋅ (u ⋅ M ^ n) + u ⋅ M ^ (n + 1) + 3 ⋅ (v ⋅ M ^ (n + 1))›, ‹16 ⋅ (u ⋅ M ^ n) + u ⋅ M ^ (n + 1) + 3 ⋅ (v ⋅ M ^ (n + 1)) = ((1 + 16 / M) ⋅ u + 3 ⋅ v) ⋅ M ^ (n + 1)›])
  We have M ^ 2 ⋅ s₀ ≤ M ^ 2 ⋅ (u ⋅ M ^ n)
    := multiply_le_left ‹s₀ ≤ u ⋅ M ^ n› (by positivity)
  By multiply_le_left, r ⋅ s₁ ≤ r ⋅ (u ⋅ M ^ (n + 1))
    := multiply_le_left ‹s₁ ≤ u ⋅ M ^ (n + 1)› ‹0 ≤ r›
  Hence s₁' ≤ M ^ 2 ⋅ (u ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1))
    := by linarith
  By power_successor,
      M ^ 2 ⋅ (u ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1)) = (1 + r / M) ⋅ u ⋅ M ^ (n + 1 + 1)
    := by simp only [power_successor]; nlinarith [congrArg (fun z ↦ z ⋅ (u ⋅ M ^ n ⋅ M)) ‹(r / M) ⋅ M = r›]
  By divide_le_iff, s₁' / M ^ (n + 1 + 1) ≤ (1 + r / M) ⋅ u
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1 + 1)›).mpr (by linarith only [‹s₁' ≤ M ^ 2 ⋅ (u ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1))›, ‹M ^ 2 ⋅ (u ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1)) = (1 + r / M) ⋅ u ⋅ M ^ (n + 1 + 1)›])
  We have j₀' ≤ 16 ⋅ (u ⋅ M ^ n) + 3 ⋅ (v ⋅ M ^ (n + 1))
    := by nlinarith
  By power_successor,
      16 ⋅ (u ⋅ M ^ n) + 3 ⋅ (v ⋅ M ^ (n + 1)) = ((16 / M) ⋅ u + 3 ⋅ v) ⋅ M ^ (n + 1)
    := by simp only [power_successor]; nlinarith [congrArg (fun z ↦ z ⋅ (u ⋅ M ^ n)) ‹(16 / M) ⋅ M = 16›]
  By divide_le_iff, j₀' / M ^ (n + 1) ≤ (16 / M) ⋅ u + 3 ⋅ v
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1)›).mpr (by linarith only [‹j₀' ≤ 16 ⋅ (u ⋅ M ^ n) + 3 ⋅ (v ⋅ M ^ (n + 1))›, ‹16 ⋅ (u ⋅ M ^ n) + 3 ⋅ (v ⋅ M ^ (n + 1)) = ((16 / M) ⋅ u + 3 ⋅ v) ⋅ M ^ (n + 1)›])
  We have M ^ 2 ⋅ j₀ ≤ M ^ 2 ⋅ (v ⋅ M ^ n)
    := multiply_le_left ‹j₀ ≤ v ⋅ M ^ n› (by positivity)
  Hence j₁' ≤ M ^ 2 ⋅ (v ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1))
    := by linarith
  By power_successor,
      M ^ 2 ⋅ (v ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1)) = ((r / M) ⋅ u + v) ⋅ M ^ (n + 1 + 1)
    := by simp only [power_successor]; nlinarith [congrArg (fun z ↦ z ⋅ (u ⋅ M ^ n ⋅ M)) ‹(r / M) ⋅ M = r›]
  By divide_le_iff, j₁' / M ^ (n + 1 + 1) ≤ (r / M) ⋅ u + v
    := (divide_le_iff _ _ ‹0 < M ^ (n + 1 + 1)›).mpr (by linarith only [‹j₁' ≤ M ^ 2 ⋅ (v ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1))›, ‹M ^ 2 ⋅ (v ⋅ M ^ n) + r ⋅ (u ⋅ M ^ (n + 1)) = ((r / M) ⋅ u + v) ⋅ M ^ (n + 1 + 1)›])
  Then s₀' / M ^ (n + 1) ≤ (1 + 16 / M) ⋅ u + 3 ⋅ v ∧
      s₁' / M ^ (n + 1 + 1) ≤ (1 + r / M) ⋅ u ∧
      j₀' / M ^ (n + 1) ≤ (16 / M) ⋅ u + 3 ⋅ v ∧
      j₁' / M ^ (n + 1 + 1) ≤ (r / M) ⋅ u + v, as desired
    := ⟨‹s₀' / M ^ (n + 1) ≤ (1 + 16 / M) ⋅ u + 3 ⋅ v›, ‹s₁' / M ^ (n + 1 + 1) ≤ (1 + r / M) ⋅ u›, ‹j₀' / M ^ (n + 1) ≤ (16 / M) ⋅ u + 3 ⋅ v›, this⟩

Lemma normalized_profiles_step
  Let M, r, ε ∈ ℝ.
  Let n ∈ ℕ.
  Suppose 0 < M.
  Suppose 0 ≤ r.
  Suppose r / M ≤ ε.
  Suppose 16 / M ≤ ε.
  Let s₀, s₁, j₀, j₁, s₀', s₁', j₀', j₁' ∈ ℝ.
  Suppose 0 ≤ s₀.
  Suppose 0 ≤ j₀.
  Suppose s₀' ≤ 16 ⋅ s₀ + s₁ + 3 ⋅ j₁.
  Suppose s₁' ≤ M ^ 2 ⋅ s₀ + r ⋅ s₁.
  Suppose j₀' ≤ 16 ⋅ s₀ + 3 ⋅ j₁.
  Suppose j₁' ≤ M ^ 2 ⋅ j₀ + r ⋅ s₁.
  Then normalizedMax M (n + 1) s₀' s₁' ≤
        (1 + ε) ⋅ normalizedMax M n s₀ s₁ + 3 ⋅ normalizedMax M n j₀ j₁ ∧
      normalizedMax M (n + 1) j₀' j₁' ≤
        ε ⋅ normalizedMax M n s₀ s₁ + 3 ⋅ normalizedMax M n j₀ j₁.
Proof
  Let u = normalizedMax M n s₀ s₁
  Let v = normalizedMax M n j₀ j₁
  By normalizedMax_nonneg, 0 ≤ u
    := normalizedMax_nonneg (M := M) (s₀ := s₀) (s₁ := s₁) (n := n) ‹0 < M› ‹0 ≤ s₀›
  By normalizedMax_nonneg, 0 ≤ v
    := normalizedMax_nonneg (M := M) (s₀ := j₀) (s₁ := j₁) (n := n) ‹0 < M› ‹0 ≤ j₀›
  By normalized_profile_components,
      s₀' / M ^ (n + 1) ≤ (1 + 16 / M) ⋅ u + 3 ⋅ v ∧
      s₁' / M ^ (n + 1 + 1) ≤ (1 + r / M) ⋅ u ∧
      j₀' / M ^ (n + 1) ≤ (16 / M) ⋅ u + 3 ⋅ v ∧
      j₁' / M ^ (n + 1 + 1) ≤ (r / M) ⋅ u + v, and call this components
    := normalized_profile_components (M := M) (r := r) (n := n) ‹0 < M› ‹0 ≤ r› (s₀ := s₀) (s₁ := s₁) (j₀ := j₀) (j₁ := j₁) (s₀' := s₀') (s₁' := s₁') (j₀' := j₀') (j₁' := j₁') ‹s₀' ≤ 16 ⋅ s₀ + s₁ + 3 ⋅ j₁› ‹s₁' ≤ M ^ 2 ⋅ s₀ + r ⋅ s₁› ‹j₀' ≤ 16 ⋅ s₀ + 3 ⋅ j₁› ‹j₁' ≤ M ^ 2 ⋅ j₀ + r ⋅ s₁›
  By multiply_le_right, (16 / M) ⋅ u ≤ ε ⋅ u
    := multiply_le_right ‹16 / M ≤ ε› ‹0 ≤ u›
  By multiply_le_right, (r / M) ⋅ u ≤ ε ⋅ u
    := multiply_le_right ‹r / M ≤ ε› ‹0 ≤ u›
  By components, s₀' / M ^ (n + 1) ≤ (1 + ε) ⋅ u + 3 ⋅ v
    := by nlinarith [components.1]
  By components, s₁' / M ^ (n + 1 + 1) ≤ (1 + ε) ⋅ u + 3 ⋅ v
    := by nlinarith [components.2.1]
  By maximum_le, normalizedMax M (n + 1) s₀' s₁' ≤ (1 + ε) ⋅ u + 3 ⋅ v
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact (maximum_le _ _ _).mpr ⟨‹s₀' / M ^ (n + 1) ≤ (1 + ε) ⋅ u + 3 ⋅ v›, this⟩
  By components, j₀' / M ^ (n + 1) ≤ ε ⋅ u + 3 ⋅ v
    := by nlinarith [components.2.2.1]
  By components, j₁' / M ^ (n + 1 + 1) ≤ ε ⋅ u + 3 ⋅ v
    := by nlinarith [components.2.2.2]
  By maximum_le, normalizedMax M (n + 1) j₀' j₁' ≤ ε ⋅ u + 3 ⋅ v
    := by simp only [normalizedMax, ite_eq_left ‹0 < M›]; exact (maximum_le _ _ _).mpr ⟨‹j₀' / M ^ (n + 1) ≤ ε ⋅ u + 3 ⋅ v›, this⟩
  Then normalizedMax M (n + 1) s₀' s₁' ≤ (1 + ε) ⋅ u + 3 ⋅ v ∧
      normalizedMax M (n + 1) j₀' j₁' ≤ ε ⋅ u + 3 ⋅ v, as desired
    := ⟨‹normalizedMax M (n + 1) s₀' s₁' ≤ (1 + ε) ⋅ u + 3 ⋅ v›, this⟩

end Paper320

end

end OAI
