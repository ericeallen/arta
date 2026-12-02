import Lean

/-! Compare the two packages in separate environments. They have the same public
names. Compare bound occurrences by de Bruijn index and retain binder visibility. -/

open Lean System

/-- Kernel alpha-equivalence ignores visibility, which is part of the published interface. -/
private partial def sameBinders (a b : Expr) : Bool :=
  match a, b with
  | .forallE _ t e i, .forallE _ u f j | .lam _ t e i, .lam _ u f j =>
    i == j && sameBinders t u && sameBinders e f
  | .letE _ t v e _, .letE _ u w f _ => sameBinders t u && sameBinders v w && sameBinders e f
  | .app f x, .app g y => sameBinders f g && sameBinders x y
  | .proj _ _ e, .proj _ _ f => sameBinders e f
  | .mdata _ e, f => sameBinders e f
  | e, .mdata _ f => sameBinders e f
  | _, _ => true

private def sameExpr (a b : Expr) := a.eqv b && sameBinders a b

private def namesIntermediates (n : Name) : Bool :=
  [`Arta.Builtin.type, `Arta.SplitInstance.assembled, `Arta.CasesInstance.assembled].contains n

/-- The printer shows every let. Only lets that name a used intermediate expression may
be substituted for comparison with the historical spelling of these three algorithms. -/
private partial def inlineLets (e : Expr) : Expr :=
  match e with
  | .letE n t v b d =>
    if b.hasLooseBVar 0 then inlineLets (b.instantiate1 v)
    else .letE n (inlineLets t) (inlineLets v) (inlineLets b) d
  | .lam n d b i => .lam n (inlineLets d) (inlineLets b) i
  | .forallE n d b i => .forallE n (inlineLets d) (inlineLets b) i
  | .app f x => .app (inlineLets f) (inlineLets x)
  | .proj n i x => .proj n i (inlineLets x)
  | .mdata md x => .mdata md (inlineLets x)
  | _ => e

private def changes (a b : ConstantInfo) (historical : Bool) : Array String := Id.run do
  let mut ds := #[]
  if a.levelParams != b.levelParams then ds := ds.push "universe parameters"
  if !sameExpr a.type b.type then ds := ds.push "type"
  if a.isUnsafe != b.isUnsafe then ds := ds.push "safety"
  match a, b with
  | .defnInfo x, .defnInfo y =>
    if x.safety != y.safety then ds := ds.push "definition safety"
    unless sameExpr x.value y.value ||
        (historical && namesIntermediates x.name && sameExpr (inlineLets x.value) (inlineLets y.value)) do
      ds := ds.push "body"
  | .opaqueInfo x, .opaqueInfo y => if !sameExpr x.value y.value then ds := ds.push "body"
  | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ => pure ()
  | .quotInfo x, .quotInfo y => if x.kind.ctorIdx != y.kind.ctorIdx then ds := ds.push "quotient kind"
  | .ctorInfo x, .ctorInfo y =>
    unless x == {y with toConstantVal := x.toConstantVal} do ds := ds.push "constructor"
  | .recInfo x, .recInfo y =>
    unless x == {y with toConstantVal := x.toConstantVal} &&
        (x.rules.zip y.rules).all fun (r, s) => sameBinders r.rhs s.rhs do
      ds := ds.push "recursor"
  | .inductInfo x, .inductInfo y =>
    unless x.ctors == y.ctors && x.all == y.all && x.numParams == y.numParams &&
        x.numIndices == y.numIndices && x.numNested == y.numNested &&
        x.isRec == y.isRec && x.isReflexive == y.isReflexive do
      ds := ds.push "inductive"
  | _, _ => ds := ds.push "declaration kind"
  return ds

private def kind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"
  | .quotInfo _ => "quotient"

private partial def sourceModules (dir : FilePath) (ns : Name) : IO (Array Import) := do
  let mut imports := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      imports := imports ++ (← sourceModules entry.path (ns.str entry.fileName))
    else if entry.path.extension == some "lean" then
      imports := imports.push {module := ns.str entry.path.fileStem.get!}
  return imports

private def modulesIn (pkg : FilePath) : IO (Array Import) := do
  unless ← (pkg / "Arta.lean").pathExists do throw <| IO.userError s!"missing {pkg}/Arta.lean"
  return #[{module := `Arta}] ++ (← sourceModules (pkg / "Arta") `Arta).qsort (·.module.lt ·.module)

private def checkModules (what : String) (before after : Array Name) : IO Unit := do
  unless before == after do
    throw <| IO.userError s!"{what} differ: missing {before.filter (!after.contains ·)}, added {after.filter (!before.contains ·)}"

private unsafe def load (pkg : FilePath) (modules : Array Import) : IO Environment := do
  -- Isolate both imports, so a missing baseline olean cannot resolve to the live checkout.
  searchPathRef.set ((pkg / ".lake/build/lib/lean") :: (← getBuiltinSearchPath (← findSysroot)))
  enableInitializersExecution
  -- The audit follows proofs even inside modules that keep private .olean data.
  importModules (modules.map fun m => {m with importAll := true}) {} (loadExts := true)
    (level := .private)

private def axiomFootprint (env : Environment) (moduleIdx : Nat) (c : ConstantInfo) : IO (Array Name) :=
  (go : CoreM _).toIO' {fileName := "<comparison>", fileMap := default} {env}
where
  go := do
    if (env.getModuleIdxFor? c.name).map (·.toNat) == some moduleIdx then
      return ← collectAxioms c.name
    -- Multiple modules can generate the same equation theorem on demand. Start
    -- from this copy's expression before asking Lean for dependencies by name.
    let mut axs : NameSet := {}
    if c matches .axiomInfo _ then axs := axs.insert c.name
    for n in c.getUsedConstantsAsSet do
      for ax in ← collectAxioms n do axs := axs.insert ax
    return axs.toArray.qsort Name.lt

/-- Each non-comment line identifies one exact change and gives its review reason. -/
private def reviewedChanges (path : FilePath) : IO (Std.HashSet String) := do
  let mut rows := {}
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let [mod, decl, aspects, reason] := line.splitOn "\t"
      | throw <| IO.userError s!"expected four tab-separated columns in {path}: {line}"
    if reason.trimAscii.isEmpty then throw <| IO.userError s!"missing reason for {decl}"
    let row := s!"{mod}\t{decl}\t{aspects}"
    if rows.contains row then throw <| IO.userError s!"duplicate review entry: {row}"
    rows := rows.insert row
  return rows

private def auditedAxioms (env : Environment) (moduleIdx : Nat) (c : ConstantInfo) : IO (Array Name) := do
  let axs ← axiomFootprint env moduleIdx c
  unless axs.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throw <| IO.userError s!"unapproved axioms of {c.name}: {axs}"
  return axs

private def constantsByName (data : ModuleData) : Std.HashMap Name ConstantInfo :=
  Std.HashMap.ofList (data.constants.toList.map fun c => (c.name, c))

/-- Compare the actual expressions on each reviewed row, including additions.
Use this module's copy of declarations that Lean emitted in multiple modules. -/
private def checkReviewed (reference live : Environment) (mod : Name) (liveIdx : Nat)
    (current : Std.HashMap Name ConstantInfo) (modified : Array (Name × String)) : IO Unit := do
  let some refIdx := reference.header.moduleNames.idxOf? mod
    | throw <| IO.userError s!"module missing from reviewed package: {mod}"
  let accepted := constantsByName reference.header.moduleData[refIdx]!
  for (name, _) in modified do
    match accepted[name]?, current[name]? with
    | none, none => pure ()  -- a reviewed removal
    | some expected, some actual =>
      let ds := changes expected actual (historical := false)
      unless ds.isEmpty do throw <| IO.userError s!"differs from reviewed {mod} / {name}: {ds}"
      unless (← axiomFootprint reference refIdx expected) == (← axiomFootprint live liveIdx actual) do
        throw <| IO.userError s!"axioms differ from reviewed {mod} / {name}"
    | _, _ => throw <| IO.userError s!"presence differs from reviewed {mod} / {name}"

private def checkLets (c : ConstantInfo) : IO Unit := do
  let .defnInfo d := c | return
  if namesIntermediates c.name then
    if (d.value.find? fun | .letE _ _ _ b _ => !b.hasLooseBVar 0 | _ => false).isSome then
      throw <| IO.userError s!"unused let in {c.name}"

/-- Check for anonymous example commands using Lean's parser, including commands inside
set_option ... in. The compiler checks their proofs and then discards the declarations. -/
private def requireNamedExamples (env : Environment) (mod : Name) : IO Unit := do
  let path := modToFilePath "." mod "lean"
  let src ← IO.FS.readFile path
  if src.contains "example" then
    let stx ← Parser.testParseModule env path.toString src
    if (stx.find? (·.isOfKind ``Parser.Command.«example»)).isSome then
      throw <| IO.userError s!"anonymous example in {path}: name the regression theorem"

unsafe def main (args : List String) : IO Unit := do
  let beforeDir :: opts := args | throw <| IO.userError "expected the ArtaBefore package directory"
  let modules ← modulesIn beforeDir
  checkModules "source modules" (modules.map (·.module)) ((← modulesIn ".").map (·.module))
  let (review, reference, listOnly) ← match opts with
    | [] => pure ({}, none, false)
    | ["--list-changes"] => pure ({}, none, true)
    | ["--review", path, pkg] => do
      checkModules "reviewed modules" (modules.map (·.module)) ((← modulesIn pkg).map (·.module))
      pure (← reviewedChanges path, some (← load pkg modules), false)
    | _ => throw <| IO.userError "expected --list-changes or --review FILE REVIEWED_PACKAGE"
  let before ← load beforeDir modules
  let after ← load "." modules
  checkModules "imported modules" (before.header.moduleNames.qsort Name.lt) (after.header.moduleNames.qsort Name.lt)
  let parserEnv ← (activateScoped `Arta *> getEnv : CoreM _).toIO'
    {fileName := "<comparison>", fileMap := default} {env := after}
  let mut checked := 0
  let mut theorems := 0
  let mut observed := #[]
  for mod in modules do
    let i := before.header.moduleNames.idxOf mod.module
    let j := after.header.moduleNames.idxOf mod.module
    let old := before.header.moduleData[i]!
    let now := after.header.moduleData[j]!
    unless old.isModule == now.isModule do
      throw <| IO.userError s!"module mode changed for {mod.module}"
    unless old.imports == now.imports do
      throw <| IO.userError s!"direct imports of {mod.module}: baseline {old.imports}, current {now.imports}"
    -- Compare the constants in this module, including local copies of equation
    -- theorems that Lean has independently emitted in another module.
    let current := constantsByName now
    let historical := Std.HashSet.ofList old.constNames.toList
    let mut modified := #[]
    for orig in old.constants do
      let some cur := current[orig.name]? | do
        modified := modified.push (orig.name, s!"removed {kind orig}")
        continue
      let mut ds := changes orig cur (historical := true)
      let isTheorem := cur matches .thmInfo _
      let changedDefinition := !ds.isEmpty && (cur matches .defnInfo _ | .opaqueInfo _)
      if isTheorem || changedDefinition then
        let current ← auditedAxioms after j cur
        let historical ← axiomFootprint before i orig
        if historical != current then ds := ds.push s!"axioms {historical} → {current}"
      if isTheorem then theorems := theorems + 1
      checkLets cur
      unless ds.isEmpty do
        modified := modified.push (orig.name, String.intercalate ", " ds.toList)
      checked := checked + 1
    for cur in now.constants do
      if !historical.contains cur.name then
        discard <| auditedAxioms after j cur
        if cur matches .thmInfo _ then theorems := theorems + 1
        modified := modified.push (cur.name, s!"added {kind cur}")
    requireNamedExamples parserEnv mod.module
    for (name, aspects) in modified do
      let row := s!"{mod.module}\t{name}\t{aspects}"
      unless listOnly || review.contains row do throw <| IO.userError s!"unreviewed change: {row}"
      observed := observed.push row
    if let some ref := reference then checkReviewed ref after mod.module j current modified
  observed := observed.qsort
  if listOnly then
    for row in observed do IO.println row
    return
  for row in review do
    unless observed.binSearchContains row (· < ·) do throw <| IO.userError s!"stale review entry: {row}"
  IO.println s!"Compared with the calculus before the readability rewrite: {modules.size} modules, {checked} common declarations, {observed.size} reviewed changes, {theorems} theorem axiom footprints checked."
  if reference.isSome then IO.println s!"All {observed.size} changes match the reviewed declarations and their axiom footprints."
