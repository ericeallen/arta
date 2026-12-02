import ArtaReader.Spelling

/-! The shared reader view carries statement naming regions through all their children. -/

namespace Arta.ProseLabels

open Lean

/-- These headings introduce statement hypotheses. Reparsed structure clauses enter the
reader view with the same region flag; proof-level names and source part labels do not. -/
def namingRegion (stx : Syntax) : Bool :=
  stx.isOfKind ``Theorems.statement || stx.isOfKind ``Standing.throughout ||
    stx.isOfKind `Arta.Definitions.definition

end Arta.ProseLabels
