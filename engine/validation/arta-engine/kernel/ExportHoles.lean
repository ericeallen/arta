import Lean.Replay
import LeanExport.Basic
import LeanExport.Parse
import Lean.Data.Json.Parser

open Lean

/-- Re-export the trusted fixture with its selected theorem signatures. Rebuilding the
    expression table also drops cells belonging only to the removed legacy proof. -/
def main (args : List String) : IO Unit := do
  let [path, targets] := args | throw (IO.userError "expected an export and an array of names")
  let src ← IO.FS.withFile path .read fun f => LeanExport.parseStream (.ofHandle f)
  let hostSlice := targets == "--engine-host"
  let names : Array Name ← if hostSlice then pure #[] else IO.ofExcept do
    let rows ← (← Json.parse targets).getArr?
    rows.mapM fun row => do
      (← row.getArr?).foldlM (init := Name.anonymous) fun n part => do
        if let .str s := part then return n.str s
        return n.num (← part.getNat?)
  let mut decls : Std.HashMap Name ConstantInfo := src.constMap.erase `sorryAx
  for n in names do
    let some (.thmInfo t) := decls[n]? | throw (IO.userError s!"expected a theorem at {n}")
    decls := decls.insert n (.axiomInfo { t.toConstantVal with isUnsafe := false })
  for n in [`Quot.mk, `Quot.lift, `Quot.ind] do decls := decls.erase n
  let env ← (← mkEmptyEnvironment).toKernelEnv.replay decls
  let roots := if hostSlice then
    src.constOrder.toList.filter fun n => [`Arta, `ArtaCore, `ArtaEngine].any (·.isPrefixOf n)
  else src.constOrder.toList.erase `sorryAx
  LeanExport.dumpEnv (.ofKernelEnv env) (some roots)
