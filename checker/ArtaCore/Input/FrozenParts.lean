import ArtaCore.Input.Grammar
import ArtaCore.Input.HeadingProtocol
import ArtaReader.PremiseNames

namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

/-- Freeze complete imported declarations, including alias identities and
their order. Book parsing cannot add a rule or modify a rule's aliases. -/
elab "frozen_imported_part_declarations" : term => do
  let entries := (Arta.PremiseNames.extension.getState (← getEnv)).toList
  let values := entries.map fun entry =>
    let kind := match entry.kind with
      | .goal => ``Arta.PremiseNames.Kind.goal
      | .uniqueness => ``Arta.PremiseNames.Kind.uniqueness
      | .otherDirection => ``Arta.PremiseNames.Kind.otherDirection
    mkApp4 (mkConst ``Arta.PremiseNames.Declaration.mk) (toExpr entry.rule)
      (toExpr entry.words) (toExpr entry.premise) (mkConst kind)
  mkArrayLit (mkConst ``Arta.PremiseNames.Declaration) values

def importedPartDeclarations : Array Arta.PremiseNames.Declaration :=
  frozen_imported_part_declarations

def PartRule.ofDeclaration (entry : Arta.PremiseNames.Declaration) : PartRule :=
  ⟨entry.rule, entry.words, entry.premise⟩

def importedPartRules : Array PartRule := importedPartDeclarations.map PartRule.ofDeclaration

end ArtaCore.Input.Parser
