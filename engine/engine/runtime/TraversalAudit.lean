import Lean.Compiler.LCNF.PhaseExt
import Lean.Util.Path
import Lean.Data.Json.Printer

/-! Build-only inspection of the pinned compiler's typed, pre-optimization IR. -/
open Lean Compiler LCNF

private structure Uses where
  splits : Bool := false
  calls : NameSet := {}

private partial def uses (code : Code .pure) (acc : Uses) : Uses :=
  match code with
  | .let d k => match d.value with
    | .const name _ _ _ => uses k { acc with calls := acc.calls.insert name }
    | .proj name _ _ _ => uses k { acc with splits := acc.splits || name == ``Lean.Expr }
    | .lit _ | .erased | .fvar .. => uses k acc
  | .jp decl k | .fun decl k _ => uses k (uses decl.value acc)
  | .cases c => c.alts.foldl (init := { acc with splits := acc.splits || c.typeName == ``Lean.Expr })
      fun a alt => uses alt.getCode a
  | .return _ | .unreach _ | .jmp .. => acc

def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {} (loadExts := true) (level := .private)
  for m in modules do
    let some idx := env.getModuleIdx? m.toName | throw (IO.userError s!"missing compiled module {m}")
    let decls := baseExt.getModuleEntries env idx
    -- A pure re-export contributes no declarations. Every module with declarations
    -- must still contribute typed IR, even if all of its consumers compile.
    if decls.isEmpty && !env.header.moduleData[idx.toNat]!.constNames.isEmpty then
      throw (IO.userError s!"missing typed compiler IR for {m}")
    for d in decls do
      match d.value with
      | .extern _ => throw (IO.userError s!"missing typed compiler body for {d.name}")
      | .code c =>
        let facts := uses c {}
        IO.println (Json.mkObj [("module", toJson m), ("name", toJson d.name.toString),
          ("split", toJson facts.splits), ("calls", toJson (facts.calls.toList.map Name.toString))]).compress
