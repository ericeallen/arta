import Lean

/-! # Construction census

Build-time audit that imports every trusted module at `OLeanLevel.private` and reports, for each
declaration of an `ArtaReader` or `ArtaEngine` module, every watched constant that its type or value
(opaque values included) refers to. The watched constants are the reader's ways to make a term
outside `Context.apply`: the application builders, the decoders and the substitutions and renamings;
and the mints of the three dictionary sources. `engine/runtime/constructions.py` holds the reviewed table
and fails the build on an unreviewed or stale entry. -/
open Lean

private def reader (n : Name) : Name := `ArtaReader ++ n

/-- Each watched constant with its family. A missing one fails the census, so a renamed or removed
builder cannot leave the watch list unnoticed. -/
private def watched : List (Name × String) :=
  ([`Term.app, `Term.apps].map (·, "builder")) ++
  ([`Term.fromWire, `ClosedExpr.fromWire].map (·, "decoder")) ++
  ([`Term.substM, `Term.subst, `Term.instantiate, `Term.betaArgs, `Term.rename, `Term.renameM,
    `Term.mapConstants, `Term.mapLevels].map (·, "substitution")) ++
  ([`Dictionary.elected, `FixedPath.mk, `FixedPath.dictionary, `FixedPath.parameter,
    `Context.parameters].map (·, "dictionary"))
  |>.map fun (n, family) => (reader n, family)

/-- `Dictionary`'s constructor is private to World.lean, so its name is that module's private name. -/
private def dictionaryConstructor : Name :=
  mkPrivateNameCore `ArtaReader.World (reader `Dictionary.mk)

/-- Only skip matchers, eliminators and erased proofs identified by Lean. Ordinary definitions
can share the namespace and spelling conventions of an inductive's generated support. -/
private def skipped (env : Environment) (n : Name) : Bool :=
  Meta.isMatcherCore env n || isCasesOnLike env n || isAuxRecursor env n || isNoConfusion env n ||
    isRecCore env n || (env.find? n matches some (.thmInfo _))

/-- Load `names` at `OLeanLevel.private` and print one JSON line per watched constant that a
declaration of an `ArtaReader` or `ArtaEngine` module refers to. -/
def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := names.map String.toName
  -- The matcher table is an environment extension, so it needs the extensions loaded.
  unsafe enableInitializersExecution
  let env ← importModules (modules.toArray.map ({module := ·})) {} (loadExts := true) (level := .private)
  let constants := (dictionaryConstructor, "dictionary") :: watched
  for (c, _) in constants do
    unless env.contains c do throw (IO.userError s!"ConstructionAudit: missing watched builder {c}")
  let families : NameMap String := constants.foldl (fun m (c, f) => m.insert c f) {}
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless modules.contains mod && ((`ArtaReader).isPrefixOf mod || (`ArtaEngine).isPrefixOf mod) do continue
    for n in data.constNames do
      if skipped env n then continue
      let some d := env.find? n | throw (IO.userError s!"missing audited declaration {n}")
      let used := (d.value? (allowOpaque := true)).elim d.type.getUsedConstantsAsSet
        (fun v => d.type.getUsedConstantsAsSet.union v.getUsedConstantsAsSet)
      for c in used do
        let some family := families.find? c | continue
        let declaration := Name.toStringWithSep "." true n
        unless declaration.toName == n do
          throw (IO.userError s!"ConstructionAudit: census key {declaration} does not identify {repr n}")
        IO.println (Json.mkObj [("module", toJson mod.toString), ("declaration", toJson declaration),
          ("constant", toJson c.toString), ("family", toJson family)]).compress
