import ArtaReader
import ArtaReader.Almanac.Sets

/-! Four of the names that the library gives to number sets have another meaning here. A sentence, a formula, a
declaration and an opened namespace each give one. `Rat` is the library's. -/

namespace OwnNames

def Real := Fin 4

def Small.Point := Fin 2

open Small renaming Point → Complex

open Arta.Almanac.Sets

arta_book

Theorem bySentence
  Let Nat be a set
  Suppose ¬ ∃ x : Nat, x = x
  Then ∀ x : Nat, x ≠ x
Proof
  Then ∀ x : Nat, x ≠ x, as desired
    := fun x _ ↦ ‹¬ ∃ x : Nat, x = x› ⟨x, rfl⟩

Theorem byFormula
  ∀ Int : Set ℕ, ∀ x : Int, x = x
Proof
  Then ∀ Int : Set ℕ, ∀ x : Int, x = x, as desired
    := fun _ _ ↦ rfl

Theorem byDeclaration
  ∀ x : Real, x = x
Proof
  Then ∀ x : Real, x = x, as desired
    := fun _ ↦ rfl

Theorem byOpening
  ∀ x : Complex, x = x
Proof
  Then ∀ x : Complex, x = x, as desired
    := fun _ ↦ rfl

Theorem byTheLibrary
  ∀ x : Rat, x = x
Proof
  Then ∀ x : Rat, x = x, as desired
    := fun _ ↦ rfl

end OwnNames
