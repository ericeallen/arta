module
public import Lean.Data.NameMap

public section
/-! # Canonical premise selections over a frozen catalog

Decode raw integer premise indices (`WireChoices`) into a deduplicated, canonically ascending
`Choices catalog` (`Std.TreeSet (Fin catalog.size)`), guaranteeing bounds safety and order/duplicate
invariance across reading, restriction, and replay. -/
namespace ArtaEngine.Closer

/-- Uninterpreted indices from a reply or a submitted solution. Only the
catalog decoder opens this field. -/
inductive WireChoices where
  | indices (raw : Array Nat)

/-- A selected premise belongs to this particular catalog. Enumerating the
ordered set gives the one sequence used for reading, restriction and replay. -/
structure Choices {α : Type} (catalog : Array α) where
  private mk ::
  private selected : Std.TreeSet (Fin catalog.size)

/-- Empty selection over `catalog`. -/
def Choices.empty {α : Type} (catalog : Array α) : Choices catalog := ⟨{}⟩

/-- The error names the first out-of-range input. Repetitions and permutations
denote the same subset of the frozen catalog. -/
def WireChoices.decode {α : Type} (catalog : Array α) (input : WireChoices) : Except Nat (Choices catalog) :=
  input.casesOn fun raw => do
    let mut selected : Std.TreeSet (Fin catalog.size) := {}
    for i in raw do
      if h : i < catalog.size then selected := selected.insert ⟨i, h⟩
      else throw i
    return ⟨selected⟩

/-- Number of distinct catalog entries selected. -/
def Choices.size {α : Type} {catalog : Array α} (ks : Choices catalog) : Nat := ks.selected.size

/-- Selected `Fin catalog.size` indices in canonical ascending order. -/
def Choices.indices {α : Type} {catalog : Array α} (ks : Choices catalog) : Array (Fin catalog.size) :=
  ks.selected.toArray

/-- Selected elements of `catalog` in canonical ascending index order. -/
def Choices.facts {α : Type} {catalog : Array α} (ks : Choices catalog) : Array α :=
  ks.indices.map fun i => catalog[i]

/-- Selected raw `Nat` ordinals in canonical ascending order. -/
def Choices.ordinals {α : Type} {catalog : Array α} (ks : Choices catalog) : Array Nat :=
  ks.indices.map Fin.val

end ArtaEngine.Closer
