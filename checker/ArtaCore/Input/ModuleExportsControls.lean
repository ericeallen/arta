import ArtaCore.Input.ModuleExports

/-! Compare opaque constants and actual persistent extension entries from a compiled module. -/
open Lean ArtaCore.Input.ModuleExports

private def mustDiffer (fragment : String) (a b : ModuleData) : IO Unit := do
  let error ← try
    compareData `Compiled a b
    pure none
  catch e => pure (some (toString e))
  unless error.any (fun msg => msg.contains "the replay does not reproduce the compiled module" && msg.contains fragment) do
    throw <| IO.userError s!"expected a refusal naming {fragment}, got {error}"
  IO.println s!"REFUSED/{fragment}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected the compiled fixture's path"
  let (compiled, _) ← readModuleData path
  let name := `checkValue
  let info : OpaqueVal := {name, levelParams := [], type := mkConst ``Nat, value := mkNatLit 0, isUnsafe := false, all := [name]}
  let sample := {(default : ModuleData) with constNames := #[name], constants := #[.opaqueInfo info]}
  compareData `Compiled sample sample
  IO.println "ACCEPTED/identical opaque constant"
  mustDiffer "value of checkValue" sample {sample with constants := #[.opaqueInfo {info with value := mkNatLit 1}]}
  mustDiffer "type of checkValue" sample {sample with constants := #[.opaqueInfo {info with type := mkConst ``Int}]}
  mustDiffer "missing constant checkValue" sample default
  let x := addMacroScope `Compiled `x 11
  let y := addMacroScope `Compiled `x 12
  let z := addMacroScope `Compiled `x 13
  let binder (n : Name) (body : Expr) := Expr.lam n (mkConst ``Nat) body .default
  let withValue (v : Expr) := {sample with constants := #[.opaqueInfo {info with value := v}]}
  let withType (t : Expr) := {sample with constants := #[.opaqueInfo {info with type := t}]}
  let bound := mkBVar 0
  compareData `Compiled (withValue (binder x (binder x bound))) (withValue (binder y (binder y bound)))
  IO.println "ACCEPTED/bijective generated binder renaming"
  mustDiffer "value of checkValue" (withValue (binder `a bound)) (withValue (binder `b bound))
  mustDiffer "value of checkValue" (withValue (binder `a bound)) (withValue (binder y bound))
  mustDiffer "value of checkValue" (withValue (binder x (binder x bound))) (withValue (binder y (binder z bound)))
  mustDiffer "value of checkValue" (withValue (binder x (binder y bound))) (withValue (binder z (binder z bound)))
  mustDiffer "value of checkValue" (withValue (binder x (binder y bound))) (withValue (binder y (binder y bound)))
  mustDiffer "value of checkValue" (withValue (binder x bound)) (withValue (binder y (mkBVar 1)))
  mustDiffer "type of checkValue" (withType (binder x bound)) (withType (binder y bound))
  mustDiffer "declaration of checkValue" (withValue (binder x bound))
    {sample with constants := #[.opaqueInfo {info with value := binder y bound, isUnsafe := true}]}
  let some (ext, values) := compiled.entries.find? (fun p => p.2.size >= 2)
    | throw <| IO.userError "fixture has no extension with two entries"
  let #[first, second] := values.extract 0 2 | throw <| IO.userError "missing fixture entries"
  let entries := {(default : ModuleData) with entries := #[(ext, #[first])]}
  compareData `Compiled entries entries
  IO.println s!"ACCEPTED/identical {ext} entry"
  mustDiffer s!"extension {ext}, entry 0" entries {entries with entries := #[(ext, #[second])]}
  mustDiffer s!"missing extension {ext}" entries default
