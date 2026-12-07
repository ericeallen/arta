module
public import ArtaEngine.Core.Adapter

public section
namespace ArtaEngine.Closer.Verify
open ArtaEngine.Core
open Lean (Name)

/-- A bracketed result has a closed proof. Inspection supplies the refutation in
the retained telescope. Only the output builder constructs elimination from it. -/
inductive ResultProofs (I : Frozen) (u : Nat) where
  | direct (claim : Tm I u []) (value : WitnessTerm I u [])
  | contradiction {s : Scope} (ctx : Ctx I u s) (goal : Tm I u s) (refutation : WitnessTerm I u [])

/-- Install the private records of an already checked source slot. The parent
can use the contradiction witness only after that theorem has entered the real
interface. Every name and its freshness are fixed inside the checked extension. -/
def installResult (k : Kernel) (slot : RecordSite) (ps : Array Name)
    (proof : ResultProofs k.interface ps.size) :
    Work {next : Kernel // Inclusion k.interface next.interface} := do
  match proof with
  | .direct claim value => k.extend (.checkedParent slot ps claim value)
  | .contradiction ctx goal refutation => k.extend (.checkedContradiction slot ps ctx goal refutation)

end ArtaEngine.Closer.Verify
