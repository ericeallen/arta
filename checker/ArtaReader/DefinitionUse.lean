import Lean.Meta.Eqns
import ArtaReader.Numbering

namespace Arta

open Lean Meta

/-- The compiler's actual equations and unfolding equation for one definition, and the equations
ArtaReader generated for it (`Numbering.generatedEquations`), as `f_spec` and `f_unique` for a
definition characterised by a property. A shared name prefix is not evidence that a declaration
implements that definition. -/
def definitionEquationsFor (owner : Name) : MetaM (List Name) := do
  unless (← getEnv).find? owner matches some (.defnInfo _) do return []
  let equations := (← getEqnsFor? owner).getD #[]
  let unfolded ← getUnfoldEqnFor? owner
  let generated := Numbering.generatedEquations (← getEnv) owner
  return (equations.toList ++ unfolded.toList ++ generated.toList).eraseDups

end Arta
