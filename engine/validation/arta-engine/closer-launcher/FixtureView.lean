module
public import ArtaEngine.Closer.View
public import ArtaEngine.Core.Adapter
public import Lean.Environment

/-! The identity interpretation used by the synthetic rule and wire controls, and the pins a
fixture gives the exports it builds. -/
public section
namespace FixtureView
open ArtaEngine.Closer ArtaEngine.Core

@[expose] def identity (I : Frozen) : View I where
  V := I
  entries := .empty I
  present := pure
  checkProof := fun _ claim _ candidate => do
    let proof ← candidate.compile claim (fun {_} => Rebase.inclusion _ I) WitnessTerm.ofTerm
    return (proof, proof.term)
  checkAuxiliary := fun _ _ _ => Work.engineFault "this fixture has no chapter for auxiliary theorems"
  reduction := fun _ {_} => .opaqueOnly
  multiple := fun _ => false
  credit := fun g _ => pure #[g]

end FixtureView

namespace FixtureKernel
open ArtaEngine.Core

/-- A fixture pins the export it has just built to that export's own digest. Code inside the
trusted build cannot say this: there only the startup states a pin. -/
def pinned (text : String) : IO (Work (Artifact × Pin)) := do
  let receive ← Artifact.receive text.toUTF8
  return do
    let record ← receive
    return (record, ← Work.parse (Pin.ofRecord record.digest.hex))

def host (text : String) (treeLimit : Nat) : IO (Work HostExport) := do
  let trusted ← pinned text
  return do
    let (record, pin) ← trusted
    HostExport.read record pin treeLimit

def foundation (text : String) : IO (Work Foundation) := do
  let trusted ← pinned text
  return do
    let (record, pin) ← trusted
    Foundation.read record pin

/-- The installation's foundation, as the startup brings it: the export of the pinned roots and
the build's pin for it (engine/kernel/foundation.sha256). -/
def installedFoundation (exported pinRecord : System.FilePath) : IO (Work Foundation) := do
  let receive ← Artifact.receive (← IO.FS.readBinFile exported)
  let record ← IO.FS.readFile pinRecord
  return do Foundation.read (← receive) (← Work.parse (Pin.ofRecord record))

/-- The installer's pinned roots (engine/kernel/foundation.txt), from which the build exports the
installation's foundation. -/
private def pinnedRoots : List Lean.Name :=
  ((include_str "../../../engine/kernel/foundation.txt").splitOn "\n").filterMap fun row =>
    if row.isEmpty then none else some row.toName

/-- The axioms a fixture over Lean's own environment admits: the pinned roots that the
environment declares as axioms. The installation's foundation holds exactly these as its
postulates, which regression/AdmissionControls.lean checks against the pinned bytes. -/
def admittedAxioms (env : Lean.Environment) : List Lean.Name :=
  pinnedRoots.filter fun n => env.find? n matches some (.axiomInfo _)

/-- A synthetic signature is its own host and its own foundation. A control of the admitted
axioms passes the installation's foundation instead. -/
def install (run : {α : Type} → Work α → IO α) (text : String) (treeLimit : Nat)
    (origin : Lean.Name → Origin) (transparent : Lean.Name → Bool)
    (foundationText : String := text) : IO (Work Kernel) := do
  Kernel.install (← run (← foundation foundationText)) (← run (← host text treeLimit)) origin transparent

end FixtureKernel
