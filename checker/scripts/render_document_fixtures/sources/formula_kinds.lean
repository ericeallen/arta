import Corpus.Axler.Ch5A

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field Arta.Almanac.FiniteSums Arta.Almanac.FiniteSets

namespace FormulaKinds

def EuclideanTuple (n : ℕ) (F : Type) : Type := Fin n → F

-- A pair and a function that a slash may follow, for the parentheses that make them.
instance : HDiv (ℚ × ℚ) ℚ (ℚ × ℚ) := ⟨fun p d ↦ (p.1 / d, p.2 / d)⟩
instance : HDiv (ℚ → ℚ) (ℚ → ℚ) (ℚ → ℚ) := ⟨fun f h x ↦ f x / h x⟩

arta_book

Theorem powApp
  Let f : ℕ → ℕ and x, n ∈ ℕ
  Then f x ^ n = (f x) ^ n
Proof
  Then f x ^ n = (f x) ^ n, as desired
    := rfl

Theorem powProj
  Let p : ℕ × ℕ
  Then p.1 ^ 2 = p.1 ⋅ p.1
Proof
  Then p.1 ^ 2 = p.1 ⋅ p.1, as desired
    := sq p.1

Theorem powPostfix
  Let a ∈ ℚ
  Then a⁻¹ ^ 2 = a⁻¹⁻¹ ^ 2 ⋅ a⁻¹ ^ 4
Proof
  Then a⁻¹ ^ 2 = a⁻¹⁻¹ ^ 2 ⋅ a⁻¹ ^ 4, as desired
    := rfl

Theorem powParen
  Let t, n ∈ ℕ
  Then t ^ (n + 1) = t ^ n ⋅ t
Proof
  Then t ^ (n + 1) = t ^ n ⋅ t, as desired
    := pow_succ t n

Theorem image
  Let f : ℕ → ℕ
  Let A, B ⊆ ℕ
  Then f '' (A ∪ B) = f '' A ∪ f '' B
Proof
  Then f '' (A ∪ B) = f '' A ∪ f '' B, as desired
    := Set.image_union f A B

Theorem imageApp
  Let g : ℕ → ℕ → ℕ and x ∈ ℕ
  Let A ⊆ ℕ
  Then g x '' A = (g x) '' A
Proof
  Then g x '' A = (g x) '' A, as desired
    := rfl

Theorem division
  Let a, b ∈ ℚ
  Then a / b = a ⋅ b⁻¹ ∧ (a + 1) / (b + 1) = (a + 1) ⋅ (b + 1)⁻¹
Proof
  Then a / b = a ⋅ b⁻¹ ∧ (a + 1) / (b + 1) = (a + 1) ⋅ (b + 1)⁻¹, as desired
    := ⟨div_eq_mul_inv a b, div_eq_mul_inv (a + 1) (b + 1)⟩

Theorem barTopAndBottom
  Let a, b, c, d ∈ ℚ
  Then (a + b) / (c - d) = (a + b) / (c - d)
Proof
  Then (a + b) / (c - d) = (a + b) / (c - d), as desired
    := rfl

Theorem barNested
  Let a, b, c ∈ ℚ
  Then ((a + b)) / c = ((a + b)) / c
Proof
  Then ((a + b)) / c = ((a + b)) / c, as desired
    := rfl

Theorem barOfFractions
  Let a, b, c, d ∈ ℚ
  Then (a / b) / (c / d) = (a / b) / (c / d)
Proof
  Then (a / b) / (c / d) = (a / b) / (c / d), as desired
    := rfl

Theorem barInExponent
  Let t, n ∈ ℕ
  Then t ^ ((n + 1) / 2) = t ^ ((n + 1) / 2)
Proof
  Then t ^ ((n + 1) / 2) = t ^ ((n + 1) / 2), as desired
    := rfl

Theorem barProductOnTop
  Let a, b, c, d ∈ ℚ
  Then (a + b) ⋅ c / d = (a + b) ⋅ c / d
Proof
  Then (a + b) ⋅ c / d = (a + b) ⋅ c / d, as desired
    := rfl

Theorem barNegatedTop
  Let a, b, d ∈ ℚ
  Then -(a + b) / d = -(a + b) / d
Proof
  Then -(a + b) / d = -(a + b) / d, as desired
    := rfl

Theorem barPowerBelow
  Let a, b, d ∈ ℚ
  Then d / (a + b) ^ 2 = d / (a + b) ^ 2
Proof
  Then d / (a + b) ^ 2 = d / (a + b) ^ 2, as desired
    := rfl

Theorem barInsideGroup
  Let a, b, d ∈ ℚ
  Then ((a + b) / d) ⋅ a = ((a + b) / d) ⋅ a
Proof
  Then ((a + b) / d) ⋅ a = ((a + b) / d) ⋅ a, as desired
    := rfl

Theorem barTuple
  Let a, b, d ∈ ℚ
  Then (a, b) / d = (a, b) / d
Proof
  Then (a, b) / d = (a, b) / d, as desired
    := rfl

Theorem barAscription
  Let n ∈ ℕ and d ∈ ℚ
  Then (n : ℚ) / d = (n : ℚ) / d
Proof
  Then (n : ℚ) / d = (n : ℚ) / d, as desired
    := rfl

Theorem barDotFunction
  Let a ∈ ℚ and h : ℚ → ℚ
  Then (· + a) / h = (· + a) / h
Proof
  Then (· + a) / h = (· + a) / h, as desired
    := rfl

Theorem barGroupedDotFunction
  Let a, d ∈ ℚ and h : (ℚ → ℚ) → ℚ
  Then (h (· + a)) / d = (h (· + a)) / d
Proof
  Then (h (· + a)) / d = (h (· + a)) / d, as desired
    := rfl

Theorem tuple
  Let n ∈ ℕ
  Then EuclideanTuple (n + 1) ℚ = (Fin (n + 1) → ℚ)
Proof
  Then EuclideanTuple (n + 1) ℚ = (Fin (n + 1) → ℚ), as desired
    := rfl

Theorem floorScript
  Let y ∈ ℝ and t ∈ ℕ
  Then ⌊y⌋₊ ^ t = ⌊y⌋₊ ^ t
Proof
  Then ⌊y⌋₊ ^ t = ⌊y⌋₊ ^ t, as desired
    := rfl

Theorem zmodCard
  Let N ∈ ℕ
  Then Nat.card (ZMod (N + 1)) = N + 1
Proof
  Then Nat.card (ZMod (N + 1)) = N + 1, as desired
    := by simp

Theorem ascription
  Let N ∈ ℕ
  Then Nat.card (ZMod (N + 1) : Type) = N + 1
Proof
  Then Nat.card (ZMod (N + 1) : Type) = N + 1, as desired
    := by simp

section Restriction

open Corpus.Axler

Throughout, let F be ℝ or ℂ

Throughout, let V be a vector space over F

Theorem restriction
  Let T be a linear map from V to V
  Let U ⊆ V
  Suppose U is a subspace of V
  Suppose U is invariant under T
  Let n ∈ ℕ and u : U
  Then ((T|_(U)) ^ n) u = ((T|_U) ^ n) u
Proof
  Then ((T|_(U)) ^ n) u = ((T|_U) ^ n) u, as desired
    := rfl

end Restriction

end FormulaKinds
