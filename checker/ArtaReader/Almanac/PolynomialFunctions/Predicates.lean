import ArtaReader.Almanac.FiniteFamilies
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.IntegerArithmetic

/-!
Polynomials as functions, represented by finite lists of coefficients: the predicates and a
chosen representation. These need no formal polynomials, so a book may state its early results
over them without importing formal polynomials' instances.
-/

namespace Arta.Almanac.PolynomialFunctions

arta_chunk

open Arta.Almanac.Sets
open scoped BigOperators Classical

variable {F : Type*}
Throughout, suppose _root_.Field F.

Definition PolynomialFunction
  Let p : F → F.
  p is a polynomial function iff
    ∃ m : ℕ, ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val.

Definition HasDegree
  Let p : F → F and m ∈ ℕ.
  Define HasDegree p m = (∃ a : Fin (m + 1) → F,
    a (Fin.last m) ≠ 0 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val).

Definition monic
  Let p : F → F.
  Define monic p = (∃ m : ℕ, ∃ a : Fin (m + 1) → F,
    a (Fin.last m) = 1 ∧ ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val).

/-- The zero list supplies a value even when the requested condition has no witness. -/
noncomputable def chooseCoefficients
    (condition : (Σ m : ℕ, Fin (m + 1) → F) → Prop) : Σ m : ℕ, Fin (m + 1) → F :=
  @Classical.epsilon _ ⟨⟨0, fun _ ↦ 0⟩⟩ condition

Definition coefficientRepresentation
  Let p : F → F.
  Define coefficientRepresentation p =
    chooseCoefficients (fun r : (Σ m : ℕ, Fin (m + 1) → F) ↦
      ∀ z : F, p z = ∑ k, r.2 k ⋅ z ^ k.val).

Theorem coefficientRepresentation_spec
  Let p : F → F.
  Suppose p is a polynomial function.
  Then ∀ z : F, p z = ∑ k, (coefficientRepresentation p).2 k ⋅ z ^ k.val.
Proof
  Choose m ∈ ℕ such that ∃ a : Fin (m + 1) → F, ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := ‹PolynomialFunction p›
  Choose a ∈ Fin (m + 1) → F such that ∀ z : F, p z = ∑ k, a k ⋅ z ^ k.val
    := this
  We have ∃ r : (Σ m : ℕ, Fin (m + 1) → F), ∀ z : F, p z = ∑ k, r.2 k ⋅ z ^ k.val
    := ⟨⟨m, a⟩, this⟩
  By Classical.epsilon_spec, the desired result holds
    := Classical.epsilon_spec this

end Arta.Almanac.PolynomialFunctions
