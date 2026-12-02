import ArtaCore.Input.NativeParts
import ArtaCore.Input.Heading
import ArtaCore.Input.FrozenParts

namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

def firstOrderRuleParts? (rule : Name) (target : Expr)
    (declarations : Array Arta.PremiseNames.Declaration := importedPartDeclarations) :=
  declaredRuleParts? rule target (declarations.map PartRule.ofDeclaration)

def planParts (source : String) (heading : ScreenedHeading) (headings : Array Syntax) (screen : PartScreen) :=
  readPartPlan source heading (headings.map (·[2].getAtomVal)) screen importedPartRules

end ArtaCore.Input.Parser
