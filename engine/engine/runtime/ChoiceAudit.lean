import Lean

/-! Check the compiled trusted modules, including private definitions. Lean may
compile a match on a single constructor to either a recursor or a projection. -/
open Lean

private def raw := `ArtaEngine.Closer.WireChoices
private def decoder := raw.str "decode"

/-- The pinned compiler generates these declarations with the inductive.
Their names are occupied. No consumer may use them to inspect a wire vector. -/
private def inductiveSupport : List Name :=
  [`casesOn, `recOn, `noConfusion, `noConfusionType, `_sizeOf_1, `_sizeOf_inst,
   `indices.inj, `indices.injEq, `indices.noConfusion, `indices.sizeOf_spec].map (raw ++ ·)

private def inspects (term : Expr) : Bool := Option.isSome <| term.find? fun
  | .proj owner _ _ => owner == raw
  | .const name _ => raw.isPrefixOf name && name != raw && name != raw.str "indices" && name != decoder
  | _ => false

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := names.map String.toName
  let env ← importModules (modules.toArray.map ({module := ·})) {} (level := .private)
  unless env.contains decoder do throw (IO.userError "missing evident-choice decoder")
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if modules.contains mod then
      for n in data.constNames do
        if n == decoder || inductiveSupport.contains n then continue
        let some d := env.find? n | throw (IO.userError s!"missing audited declaration {n}")
        if inspects d.type || (d.value? (allowOpaque := true)).any inspects then
          throw (IO.userError s!"{mod.toString.replace "." "/"}: {n} inspects raw evident choices")
