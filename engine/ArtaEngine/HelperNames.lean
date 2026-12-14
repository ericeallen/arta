module
public import ArtaEngine.GeneratedName

public section
/-! # Worker-side helper symbol names

Map a book declaration's `HelperInterface.Origin` and specialization index to opaque worker symbols
(`Arta.Book` and `Arta.ViewEquation`, recoverable via `Origin.fromWorkerName?`) and to its real
defining equation (`Arta.Equation`). -/
namespace ArtaEngine.HelperInterface
open Lean

/-- Each instantiation of the shaper's prefix dictionaries has its own symbol. -/
def Origin.symbol (o : Origin) (instanceIndex : Nat := 0) : Name :=
  o.atOrdinal `Arta.Book instanceIndex

/-- The one whole-value equation in the real declaration unit. -/
def Origin.equation (o : Origin) : Name := (GeneratedName.equation o 0).spelling

/-- The worker uses a specialized symbol for the real equation as well. -/
def Origin.equationSymbol (o : Origin) (instanceIndex : Nat := 0) : Name :=
  o.atOrdinal `Arta.ViewEquation instanceIndex

/-- Read the four ordinals of an exact worker identity. Book symbols and their equations use
the same ordinals, including the dictionary specialization. -/
abbrev Origin.fromWorkerName? := Origin.fromName?

end ArtaEngine.HelperInterface
