import ArtaEngineSoundness.Modular
import ArtaModules.Provider
import ConLeche.MainTheorem

/-! # Set-theoretic model soundness for modular jobs

Prove that every `CheckedDevelopment` and `CheckedProvider` accepted by the modular worker has a
set-theoretic model in ConLeche's `SetTheory V` (`modelsOfModules`, `modelOfProvider`), pinning the
axiom footprint to `propext`, `Classical.choice`, and `Quot.sound`. The `Worker` binary imports the
executable `ArtaModules` checks (plus JSON parsing and `Verdict`), not `ArtaEngineSoundness` or
`ConLeche.MainTheorem`. -/
namespace ArtaEngineSoundness
open ConLeche ConLeche.SetTheory ArtaModules

/-- Every module through this position has a model that agrees with the
supplying owner's model at every name in its context. -/
theorem modelsOfModules (V : Type u) [SetTheory V] (checked : CheckedDevelopment)
    (i : Fin checked.chapters.size) :
    ∃ model : Nat → Name → List Nat → V,
      (∀ j ≤ i.val, IsModel V (model j) (· ∈ constantsOf ((development checked.chapters) j).decls)) ∧
      ∀ j ≤ i.val, ∀ n, (((development checked.chapters) j).context.find? n).isSome = true →
        ((development checked.chapters) j).src n ≤ i.val ∧
        model j n = model (((development checked.chapters) j).src n) n :=
  modular_model_exists V natOpPinSets Cached.maxNatSizeDefault _ i
    (fun j le => development_localOk checked j (Nat.lt_of_le_of_lt le i.isLt))

/-- The provider's checked solution realizes the declarations in its challenge. -/
theorem modelOfProvider (V : Type u) [SetTheory V] (checked : CheckedProvider) :
    ∃ model, IsModel V model (· ∈ constantsOf checked.challenge.toList) := by
  apply solution_model_exists V natOpPinSets Cached.maxNatSizeDefault checked.solution checked.challenge
  · rw [checked.solutionChecked]
    rfl
  · rw [checked.challengeChecked]
    rfl

#assert_axioms modelsOfModules [propext, Classical.choice, Quot.sound]

#assert_axioms modelOfProvider [propext, Classical.choice, Quot.sound]

end ArtaEngineSoundness
