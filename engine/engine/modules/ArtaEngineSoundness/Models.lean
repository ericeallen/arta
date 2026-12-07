import ArtaEngineSoundness.Modular
import ArtaModules.Provider
import ConLeche.MainTheorem

/-! The pinned checker supplies models for the records in completed modular jobs.
The executable only imports the checks, while this library proves their consequences. -/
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

/-- info: 'ArtaEngineSoundness.modelsOfModules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modelsOfModules

/-- info: 'ArtaEngineSoundness.modelOfProvider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms modelOfProvider

end ArtaEngineSoundness
