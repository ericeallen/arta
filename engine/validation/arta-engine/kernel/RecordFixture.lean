module
public import ArtaEngine.Kernel.Comparator
import all ArtaEngine.Kernel.Comparator
public import LeanExport.Basic
import all LeanExport.Basic

/-! Test adapter for the controls that start with Lean declarations. The distribution exporter
writes their expression rows. The production arena reads and compares them. -/
public section
open Lean ArtaEngine.Core
namespace RecordFixture

def checked {α : Type} (act : Work α) : IO α := do
  match act.run 1000000000 with
  | .ok (v, _) => return v
  | .refused why => throw (IO.userError why.message)
  | .unavailable why => throw (IO.userError (reprStr why))

def read (rows : String) := checked (Arena.read .declarations 0 rows)

open LeanExport in
private def emit (d : ConstantInfo) : M Unit := do
  let name ← dumpName d.name
  let type ← dumpExprAux d.type
  let params ← dumpUparams d.levelParams
  let common : List (String × Json) := [("name", name), ("type", type), ("levelParams", params)]
  let (tag, fields) ← match d with
    | .axiomInfo a => pure ("axiom", [("isUnsafe", toJson a.isUnsafe)])
    | .thmInfo v => pure ("thm", [("value", toJson (← dumpExprAux v.value)), ("all", ← dumpNames v.all)])
    | .defnInfo v => pure ("def", [("value", toJson (← dumpExprAux v.value)), ("all", ← dumpNames v.all),
        ("safety", v.safety.toJson), ("hints", v.hints.toJson)])
    | .opaqueInfo v => pure ("opaque", [("value", toJson (← dumpExprAux v.value)), ("all", ← dumpNames v.all),
        ("isUnsafe", toJson v.isUnsafe)])
    | _ => throw (IO.userError s!"expected an ordinary control record: {d.name}")
  IO.println (Json.mkObj [(tag, Json.mkObj (common ++ fields))]).compress

def arena (records : List ConstantInfo) (treeLimit : Nat := 0) : IO (Arena .declarations) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let env ← mkEmptyEnvironment
  let state : LeanExport.State := {
    visitedNames := {(Name.anonymous, 0)}
    visitedLevels := {(Lean.Level.zero, 0)}
    visitedExprs := {}
    noMDataExprs := {} }
  let write : LeanExport.M Unit := do LeanExport.dumpMetadata; records.forM emit
  IO.withStdout (.ofBuffer out) ((ReaderT.run write {env}).run' state)
  let some rows := String.fromUTF8? (← out.get).data | throw (IO.userError "exporter did not write UTF-8")
  checked (Arena.read .declarations treeLimit rows)

def same (a b : ConstantInfo) (mode : RecordMode) : IO Bool := do
  if a.name != b.name then return false
  checked ((← arena [a]).sameRecord (← arena [b]) a.name mode)

/-- Exercise the same scan and record policy separately on the control's small inventories. -/
def compare (a b : ArtaEngine.Kernel.Comparator.Export) (targets : Array Name) : IO (Except String Unit) :=
  checked (ArtaEngine.Kernel.Comparator.compareRecords a b targets).run

/-- The installation's foundation, as the startup brings it: the installed export under the
build's pin. The controls run from the checkout's root, after engine/kernel/build.sh. -/
def installedFoundation : IO Foundation := do
  let receive ← Artifact.receive (← IO.FS.readBinFile ".cache/arta-kernel/bin/foundation.ndjson")
  let pin ← IO.ofExcept (Pin.ofRecord (include_str "../../../engine/kernel/foundation.sha256"))
  checked (do Foundation.read (← receive) pin)

def scan (foundation : Foundation) (a : ArtaEngine.Kernel.Comparator.Export) : Work Unit :=
  ArtaEngine.Kernel.Comparator.checkDeclarations foundation a

end RecordFixture
