import Lean.Compiler.LCNF.PhaseExt
import Lean.Elab.ComputedFields
import Lean.Util.Path
import Lean.Data.Json.Printer

/-! # Typed LCNF IR extractor for expression-traversal audits

Inspect base-phase typed LCNF IR (`Lean.Compiler.LCNF.baseExt`, saved after that phase's simp,
specialize and cse passes, so a specialization is a definition of its own) of every module the trusted
build compiles, the engine's and the reader's library, which hold every module the command links,
for `engine/runtime/traversals.py`, emitting one JSON record per IR entry with whether it inspects
`Lean.Expr` (`split`), which constants it calls (`calls`) and which string literals its code holds
(`strings`, from which traversals.py finds the producers of the reader's exhaustion reason). Each
non-empty module must contribute typed IR, and `.extern` bodies among those entries are refused.

It then emits a record, read the same way from the toolchain's own compiled code, for every definition
outside those modules that they call, directly or through another such definition. Its `body` is
`code`, `native` (an extern, whose code cannot be read) or a `constructor`'s; `takesExpr` says whether a
parameter's type mentions `Lean.Expr` without unfolding aliases or inspecting structure fields,
and `computedField` whether it is a computed field's accessor,
which reads a value the object stored when it was built. A callee with no compiled body that is not a
constructor is refused. `traversals.py` derives the expression walkers from these records.

For both census rows and toolchain walkers, `recursive_split` counts a recursive definition if
it splits a `Lean.Expr` itself or directly calls a toolchain splitter. A toolchain splitter is a
nonrecursive definition outside the census modules that splits a `Lean.Expr` itself or calls
another splitter.

Only `.const` calls enter the graph, so recursion through a function argument or local variable
(`.fvar`) escapes it. A split confined to a nonrecursive census helper does not count for its
caller. Calling a census walker or a census wrapper around a toolchain walker does not by itself
flag a caller, recursive or otherwise. -/
open Lean Compiler LCNF

/-- Summary extracted from one definition's LCNF body: `Lean.Expr` splits, called constants and
string literals. -/
private structure Uses where
  splits : Bool := false
  calls : NameSet := {}
  strings : Array String := #[]

/-- Walk a pure LCNF `Code` tree, setting `splits` on any `Lean.Expr` projection or `cases` and
collecting every `.const` call target and every string literal. -/
private partial def uses (code : Code .pure) (acc : Uses) : Uses :=
  match code with
  | .let d k => match d.value with
    | .const name _ _ _ => uses k { acc with calls := acc.calls.insert name }
    | .proj name _ _ _ => uses k { acc with splits := acc.splits || name == ``Lean.Expr }
    | .lit (.str text) => uses k { acc with strings := acc.strings.push text }
    | .lit _ | .erased | .fvar .. => uses k acc
  | .jp decl k | .fun decl k _ => uses k (uses decl.value acc)
  | .cases c => c.alts.foldl (init := { acc with splits := acc.splits || c.typeName == ``Lean.Expr })
      fun a alt => uses alt.getCode a
  | .return _ | .unreach _ | .jmp .. => acc

private def mentionsExpr (type : Lean.Expr) : Bool := (type.find? (·.isConstOf ``Lean.Expr)).isSome

/-- One record of the census's channel: every field is present in every record. -/
private def record (module name : Name) (body : String) (facts : Uses) (takesExpr computedField : Bool) : Json :=
  Json.mkObj [("module", toJson module.toString), ("name", toJson name.toString), ("body", toJson body),
    ("split", toJson facts.splits), ("calls", toJson (facts.calls.toList.map Name.toString)),
    ("strings", toJson facts.strings.toList.eraseDups.mergeSort), ("takesExpr", toJson takesExpr),
    ("computedField", toJson computedField)]

/-- Import `modules` at `OLeanLevel.private`, require each module with declarations to contribute
typed LCNF IR, reject `.extern` bodies among returned entries, and print one JSON line per entry; then
print one for every definition outside `modules` that their entries reach through compiled calls. -/
def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {} (loadExts := true) (level := .private)
  let mut pending : Array Name := #[]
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
        pending := pending ++ facts.calls.toArray
        IO.println (record m.toName d.name "code" facts (d.params.any (mentionsExpr ·.type)) false).compress
  let census : NameSet := modules.foldl (·.insert ·.toName) {}
  let mut seen : NameSet := {}
  while h : 0 < pending.size do
    let name := pending[pending.size - 1]
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some owner := (env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)
      | throw (IO.userError s!"no compiled module owns {name}")
    if census.contains owner then continue
    match getDeclCore? env baseExt name with
    | some d =>
      let takesExpr := d.params.any (mentionsExpr ·.type)
      let computedField := Elab.ComputedFields.computedFieldAttr.hasTag env name
      match d.value with
      | .extern _ => IO.println (record owner name "native" {} takesExpr computedField).compress
      | .code c =>
        let facts := uses c {}
        pending := pending ++ facts.calls.toArray
        IO.println (record owner name "code" facts takesExpr computedField).compress
    | none =>
      unless env.find? name matches some (.ctorInfo _) do
        throw (IO.userError s!"no compiled body for {name}, which is not a constructor")
      IO.println (record owner name "constructor" {} false false).compress
