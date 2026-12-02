import Lean

/-! Native citation contexts for the reader's view. This records elaboration; it neither
changes proof search nor supplies a reason that the source did not write. -/

namespace Arta

open Lean Elab

/-- The source spelling and exact denotation selected for one citation. Several resolved
citations may share a spelling, as a range names several labelled items. -/
structure CitationOrigin where
  written : Syntax
  resolved : Syntax

/-- The citations of one source occurrence, after the language's own name resolution. -/
structure CitationReading where
  lctx : LocalContext
  goal : Expr
  localInstances : LocalInstances
  citations : Array Syntax
  origins : Array CitationOrigin
  deriving TypeName

def resolveCitationOrigins {m : Type → Type} [Monad m] (written : Array Syntax)
    (resolve : Syntax → m (Array Syntax)) : m (Array CitationOrigin) :=
  written.flatMapM fun source => do
    return (← resolve source).map fun resolved => { written := source, resolved }

def recordCitationOrigins (ref : Syntax) (origins : Array CitationOrigin) (goal : Expr) : TermElabM Unit := do
  let reading : CitationReading := {
    lctx := ← getLCtx
    goal := ← instantiateMVars goal
    localInstances := ← Meta.getLocalInstances
    citations := origins.map (·.resolved)
    origins
  }
  pushInfoLeaf (.ofCustomInfo { stx := ref, value := Dynamic.mk reading })

end Arta
