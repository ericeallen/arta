module

public import Lean.MonadEnv
import all Lean.Util.CollectAxioms

namespace Arta

/-- The axioms of each declaration, sharing Lean's cache for the lifetime of this inventory.
Lean's public single-name wrapper starts a fresh cache; its module exporter uses this same
batched walk. An inductive cached mid-constructor walk can attribute an axiom to fewer
names; the verdict is unchanged because every local name is a root. Keep access to the pinned
Lean implementation confined to this adapter. -/
public def axiomInventory (env : Lean.Environment) (names : Array Lean.Name) :
    Array (Lean.Name × Array Lean.Name) :=
  let imported := Lean.exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  Lean.CollectAxioms.runM (env.setExporting false) do
    names.mapM fun name =>
      return (name, ← Lean.CollectAxioms.collectAndGet imported.find? name)

end Arta
