module
public import ArtaEngine.Core.Term

public section
namespace ArtaEngine.Core

/-- Assemble the checked witness and the proof at the instantiated predicate. -/
def TakeView.assemble {I : Frozen} {u : Nat} {s : Scope} (frame : TakeView I u s)
    (witness proof : Tm I u s) : Work (Tm I u s) := do
  let takeRule ← Tm.global `Arta.Rule.take frame.levels
  [frame.domain, frame.predicate, witness, proof].foldlM (fun f x => Tm.build (.app f x)) takeRule

def checkTake {I : Frozen} {u : Nat} {s : Scope} (goal : Goal I u s) (name : Option Ident)
    (readStated : Tm I u s → Work (Tm I u s)) (checkProof : Goal I u s → Work (Tm I u s))
    (defs : Reduction I u s := .opaqueOnly) : Work (Tm I u s) := do
  let frame ← checkTake.expose goal name defs
  let witness ← readStated frame.domain
  frame.assemble witness (← checkProof (← frame.body.instantiate witness))

end ArtaEngine.Core
