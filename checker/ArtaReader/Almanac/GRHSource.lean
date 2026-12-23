import ArtaReader.Libraries
import Mathlib.Data.FunLike.Fintype
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Definitions used in the half-plane argument

The four propositions, the weighted prime remainder and its ingredients follow
the readable edition of grh-lean at 72fead10. Paths are relative to `grh/src/`.

The proof is Levent Alpöge's, with Claude. The definitions and statements were adapted
from the shorter Lean development, copyright 2026 Anthropic, PBC, under Apache-2.0.
-/

namespace New
arta_chunk
end New

-- Statements.lean:3, 6, 10, 14.
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

namespace New

open ArithmeticFunction.vonMangoldt Complex DirichletCharacter Finset Nat

noncomputable section

-- Lib/General/NumberTheory/ImaginaryQuadraticField.lean:48, 58, 64, 69.
instance (d : Nat.Primes) : Fact d.val.Prime := ⟨d.prop⟩

def chiK (d : ℕ) [Fact d.Prime] : DirichletCharacter ℤ d := quadraticChar (ZMod d)

def quadTwist {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime] :
    DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (dvd_mul_left d N) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

-- Lib/General/NumberTheory/ImaginaryQuadraticField.lean:74.
def chowlaSelbergConst (d : ℕ) [Fact d.Prime] : ℝ :=
  Real.eulerMascheroniConstant - (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re

-- Lib/Analytic/EntireLFunction.lean:76.
open Set Filter MeasureTheory Topology in
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧ ∃ (C : ℝ) (Φ : ℂ → ℂ), Meromorphic Φ ∧
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

section Remainder

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

-- New/Reduction/Zeros/PrimeError.lean:45, 49, 56, 65.
def lambdaKResidueClass (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - chiK d n)

def lambdaKSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n / n * n ^ r) / y ^ r

def logDerivMean [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s) - 1) / φ q

def primeRemainder [NeZero q] (x : ℝ) : ℝ :=
  lambdaKSum d q 0 x - lambdaKSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

-- New/Reduction/Zeros/PrimeNumberTheorem.lean:48.
def countError (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n - t / φ q

end Remainder

end

end New
