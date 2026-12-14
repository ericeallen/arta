import Lean

/-! # Evident-choice encapsulation audit

Build-time audit importing every trusted module at `OLeanLevel.private` and scanning every
declaration's type and value (allowing opaque bodies) for any `.proj` on `WireChoices` or reference
to a `WireChoices.*` eliminator/support symbol outside `WireChoices.decode` and compiler-generated
`inductiveSupport`. -/
open Lean

private def raw := `ArtaEngine.Closer.WireChoices
private def decoder := raw.str "decode"

/-- The pinned compiler generates these declarations with the inductive.
Their names are occupied. No consumer may use them to inspect a wire vector. -/
private def inductiveSupport : List Name :=
  [`casesOn, `recOn, `noConfusion, `noConfusionType, `_sizeOf_1, `_sizeOf_inst,
   `indices.inj, `indices.injEq, `indices.noConfusion, `indices.sizeOf_spec].map (raw ++ ·)

/-- True when `term` projects `WireChoices` or references any `WireChoices.*` symbol other than
the type name, constructor `.indices`, or `WireChoices.decode`. -/
private def inspects (term : Expr) : Bool := Option.isSome <| term.find? fun
  | .proj owner _ _ => owner == raw
  | .const name _ => raw.isPrefixOf name && name != raw && name != raw.str "indices" && name != decoder
  | _ => false

/-- Load `names` at `OLeanLevel.private` and fail if any declaration opens `WireChoices`. -/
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
