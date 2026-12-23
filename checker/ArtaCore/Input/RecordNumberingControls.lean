import ArtaCore.Checker
import ArtaCore.Input.Export

/-! Controls for record-local free-variable numbering in exported text records.
Each free variable in a text record is numbered at its first occurrence in that
record, independent of Lean's elaborator name counter. -/
namespace ArtaCore.Input.RecordNumberingControls
open Lean Meta Elab Term Command ArtaCore

class BaseCarrier (α β : Type) : Prop where
  ok : True

class DerivedLaw (β α : Type) : Prop where
  ok : True

/-- Parameters reverse `(α, β)` so first occurrence in the record differs from
the theorem's telescope declaration order. -/
instance instDerivedLaw (β α : Type) [h : BaseCarrier α β] : DerivedLaw β α := ⟨h.ok⟩

def taggedNat (α β : Type) [DerivedLaw β α] : Nat := 0

class ExtraCarrier (α γ : Type) : Prop where
  ok : True

class ExtraLaw (α γ : Type) : Prop where
  ok : True

instance instExtraLaw (α γ : Type) [h : ExtraCarrier α γ] : ExtraLaw α γ := ⟨h.ok⟩

def extraNat (α γ : Type) [ExtraLaw α γ] : Nat := 0

structure PairBox where
  first : Nat
  second : Nat

theorem sampleTheorem (α β γ : Type) [BaseCarrier α β] [ExtraCarrier α γ] :
    taggedNat α β = taggedNat α β ∧ extraNat α γ = extraNat α γ :=
  ⟨rfl, rfl⟩

theorem contradictionSample (p : Prop) (hp : p) (hn : ¬p) : False :=
  absurd hp hn

private def sampleProof : Proof :=
  .have false {} `h1 "taggedNat α β = taggedNat α β" (.term "Eq.refl _") <|
  .have false {} `h2 "extraNat α γ = extraNat α γ" (.term "Eq.refl _") <|
  .show {} "taggedNat α β = taggedNat α β ∧ extraNat α γ = extraNat α γ"
    (.closer `evidence #["h1", "h2"])

private structure ExportedTexts where
  checkerRecord : String
  derivation : String
  parsedRecord : String
  checkedCore : String

private def removeIfExists (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then
    if ← path.isDir then IO.FS.removeDirAll path else IO.FS.removeFile path

private def cleanupExport (name : String) : IO Unit := do
  removeIfExists (System.FilePath.mk s!".cache/prototype/examples/{name}")
  removeIfExists (System.FilePath.mk s!".cache/prototype/parser/{name}.record.txt")

private def baselineDir (pid : UInt32) : System.FilePath :=
  System.FilePath.mk s!".cache/prototype/record_numbering_baseline_{pid}"

private def require (condition : Bool) (message : String) : TermElabM Unit := do
  unless condition do throwError "record numbering control failed: {message}"

private def containsText (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def assertNoExportFiles (name : String) : TermElabM Unit := do
  let exDir := System.FilePath.mk s!".cache/prototype/examples/{name}"
  if ← exDir.pathExists then
    let mut found : Array String := #[]
    for file in #["checked.core", "context.txt", "closers.txt", "derivation.txt",
        "checker-record.txt", "interface.txt"] do
      if ← (exDir / file).pathExists then
        found := found.push file
    throwError "record numbering control failed: failed export left directory {exDir} (files: {found})"
  let parsedPath := System.FilePath.mk s!".cache/prototype/parser/{name}.record.txt"
  if ← parsedPath.pathExists then
    throwError "record numbering control failed: failed export wrote {parsedPath}"

private def withFreshWorkingDir {α : Type} (label : String) (action : TermElabM α) :
    TermElabM α := do
  let saved ← IO.Process.getCurrentDir
  let pid ← IO.Process.getPID
  let dir : System.FilePath :=
    saved / ".cache" / "prototype" / s!"record_numbering_isolated_{label}_{pid}"
  removeIfExists dir
  IO.FS.createDirAll dir
  IO.Process.setCurrentDir dir
  try
    action
  finally
    IO.Process.setCurrentDir saved
    removeIfExists dir

private def assertNoExportDirs (name : String) : TermElabM Unit := do
  assertNoExportFiles name
  for dir in #[System.FilePath.mk ".cache/prototype/parser",
      System.FilePath.mk ".cache/prototype/examples",
      System.FilePath.mk ".cache"] do
    if ← dir.pathExists then
      throwError "record numbering control failed: failed export created directory {dir}"

private def requireRefusedWith (label expectedMessage : String) (action : TermElabM Unit) :
    TermElabM Unit := do
  let outcome : Option String ← try
    action
    pure none
  catch ex =>
    pure (some (← ex.toMessageData.toString))
  match outcome with
  | none =>
    throwError "record numbering control failed: {label} succeeded unexpectedly"
  | some message =>
    require (containsText message expectedMessage)
      s!"{label} failed with unexpected error (expected `{expectedMessage}`): {message}"

/-- Extract every `Lean.Expr.fvar (...)` occurrence in text order. -/
private def extractFVarTokens (text : String) : Array String := Id.run do
  let marker := "Lean.Expr.fvar ("
  let parts := text.splitOn marker
  let mut result : Array String := #[]
  for part in parts.drop 1 do
    let token := (part.splitOn ")").head!
    result := result.push token
  return result

private def fvarToken (index : Nat) : String :=
  s!"Lean.Name.mkNum `fvar {index}"

private def sampleInterface (ambient : Environment) : TermElabM Interface := do
  let kinds := rootRawKinds.insert `«term_=_» |>.insert `«term_∧_»
  let roots : NameSet := {
    ``True, ``True.intro, ``Nat, ``Nat.zero, ``Eq, ``Eq.refl, ``And, ``And.intro,
    ``Rule.note, ``BaseCarrier, ``BaseCarrier.ok, ``DerivedLaw, ``DerivedLaw.mk,
    ``instDerivedLaw, ``taggedNat, ``ExtraCarrier, ``ExtraCarrier.ok,
    ``ExtraLaw, ``ExtraLaw.mk, ``instExtraLaw, ``extraNat
  }
  let signature ← match closure ambient roots with
    | .ok s => pure s
    | .error e => throwError "{e}"
  let mut results : NameSet := {}
  for n in signature do
    if let some ci := ambient.find? n then
      if ← Meta.isProp ci.type then results := results.insert n
  let closers : Array Closer := #[{ name := `evidence, theory := #[] }]
  return { ambient, signature, base := signature, results, rawKinds := kinds, closers }

private def checkAndExportSample (exportName : String) : TermElabM ExportedTexts := do
  let info ← getConstInfo ``sampleTheorem
  let commit := "0000000000000000000000000000000000000000"
  let digest := "1111111111111111111111111111111111111111111111111111111111111111"
  let locations : Array (Array Nat × Nat) := #[(#[], 1), (#[1], 2), (#[1, 1], 3)]
  forallTelescope info.type fun xs goal => do
    let ctx ← getLCtx
    withNewLocalInstances xs 0 do
      let env ← getEnv
      let interface ← sampleInterface env
      let producer : Name → Telescope → Array Expr → Expr → TermElabM Expr :=
        fun _ localCtx _ _ => withLCtx localCtx #[] do
          let h1 ← getFVarFromUserName `h1
          let h2 ← getFVarFromUserName `h2
          mkAppM ``And.intro #[h1, h2]
      let prodCtx : Context := {
        interface, signature := interface.signature, telescope := ctx,
        leaves := #[], universeParams := info.levelParams,
        producer := some producer, recordDerivation := true }
      let (produced, prodCache) ← (checkProof prodCtx sampleProof goal).run {
        environments := #[(interface.signature, env)] }
      let locals := ctx.foldl (init := #[]) fun acc d => acc.push d.toExpr
      let closedValue := ctx.mkLambda locals produced.term false
      let decl := Declaration.thmDecl {
        name := `ArtaCore.Input.RecordNumberingControls.Accepted ++ Name.mkSimple exportName
        levelParams := info.levelParams, type := info.type, value := closedValue }
      match env.addDeclCore 0 0 decl none with
      | .error ex => Arta.throwKernelError ex "kernel refused sample theorem"
      | .ok _ => pure ()
      let leaves := prodCache.generatedLeaves.map fun (path, term) => { path, term : Leaf }
      let checkCtx : Context := {
        interface, signature := interface.signature, telescope := ctx,
        leaves, universeParams := info.levelParams, recordDerivation := true }
      let checkCtx ← (checkCtx.withUniverseRecords prodCache).run' {}
      let checkCtx ← (produceContext checkCtx (fun c => checkProof c sampleProof goal)).run' {}
      let (_, checked) ← (checkArtifact checkCtx sampleProof goal info.type closedValue).run {}
      require (checked.readInstances.size >= 4)
        s!"expected at least 4 recorded Prop-valued instances, got {checked.readInstances.size}"
      IO.FS.createDirAll ".cache/prototype/parser"
      try
        exportExample exportName commit sampleProof ctx goal info.levelParams info.type
          closedValue interface checked locations
        exportParsedRecord exportName commit digest 42 sampleProof ctx goal interface checked leaves
        let checkerRecord ← IO.FS.readFile s!".cache/prototype/examples/{exportName}/checker-record.txt"
        let derivation ← IO.FS.readFile s!".cache/prototype/examples/{exportName}/derivation.txt"
        let parsedRecord ← IO.FS.readFile s!".cache/prototype/parser/{exportName}.record.txt"
        let checkedCore ← IO.FS.readFile s!".cache/prototype/examples/{exportName}/checked.core"
        return { checkerRecord, derivation, parsedRecord, checkedCore }
      finally
        cleanupExport exportName

elab "#record_numbering_before" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let beforeIdx := (← getNGen).idx
  let records ← checkAndExportSample s!"record_numbering_same_{pid}"
  let dir := baselineDir pid
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "ngen.txt") s!"{beforeIdx}"
  IO.FS.writeFile (dir / "checker-record.txt") records.checkerRecord
  IO.FS.writeFile (dir / "derivation.txt") records.derivation
  IO.FS.writeFile (dir / "parsed.record.txt") records.parsedRecord
  IO.FS.writeFile (dir / "checked.core") records.checkedCore

#record_numbering_before

-- Unrelated declarations that advance the environment and elaborator name counter.
def unrelatedStepOne (x y : Nat) : Nat := x + y + 1

theorem unrelatedStepTwo (a b c : Nat) : (a + b) + c = a + (b + c) :=
  Nat.add_assoc a b c

structure UnrelatedRecord where
  left : Nat
  right : Nat
  label : String

def unrelatedStepThree (r : UnrelatedRecord) : Nat :=
  r.left + r.right

theorem unrelatedStepFour (P Q : Prop) (hp : P) : P ∨ Q :=
  Or.inl hp

elab "#advance_elaborator_counter" : command => liftTermElabM do
  for _ in [:250] do
    let _ ← mkFreshFVarId

#advance_elaborator_counter

elab "#record_numbering_after" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let dir := baselineDir pid
  try
    let beforeIdxStr ← IO.FS.readFile (dir / "ngen.txt")
    let some beforeIdx := beforeIdxStr.trimAscii.toString.toNat?
      | throwError "invalid baseline counter: {beforeIdxStr}"
    let before : ExportedTexts := {
      checkerRecord := ← IO.FS.readFile (dir / "checker-record.txt")
      derivation := ← IO.FS.readFile (dir / "derivation.txt")
      parsedRecord := ← IO.FS.readFile (dir / "parsed.record.txt")
      checkedCore := ← IO.FS.readFile (dir / "checked.core")
    }
    let afterIdx := (← getNGen).idx
    require (afterIdx > beforeIdx + 100)
      s!"elaborator counter did not advance enough: before={beforeIdx}, after={afterIdx}"
    let after ← checkAndExportSample s!"record_numbering_same_{pid}"
    require (before.checkerRecord == after.checkerRecord)
      "checker-record.txt changed after unrelated declarations"
    require (before.derivation == after.derivation)
      "derivation.txt changed after unrelated declarations"
    require (before.parsedRecord == after.parsedRecord)
      "parsed record changed after unrelated declarations"
    require (before.checkedCore == after.checkedCore)
      "checked.core changed after unrelated declarations"
    -- First-occurrence order across all recorded Prop-valued instances:
    -- Each `taggedNat α β` records `instDerivedLaw β α hBase` (0, 1, 2) and its
    -- nested `[BaseCarrier α β]` argument `hBase` (2): 3 times in `Have h1`
    -- (twice in the formula, once in `Eq.refl _`) and twice in `Show`.
    -- Each `extraNat α γ` records `instExtraLaw α γ hExtra` (1, 3, 4; reusing α = 1)
    -- and `hExtra` (4): 3 times in `Have h2` and twice in `Show`.
    let derived : Array String := #[fvarToken 0, fvarToken 1, fvarToken 2, fvarToken 2]
    let extra : Array String := #[fvarToken 1, fvarToken 3, fvarToken 4, fvarToken 4]
    let expectedAll : Array String :=
      derived ++ derived ++ derived ++
      extra ++ extra ++ extra ++
      derived ++ derived ++
      extra ++ extra
    for (label, text) in #[("checker-record.txt", after.checkerRecord),
        ("derivation.txt", after.derivation), ("parsed record", after.parsedRecord)] do
      require (!containsText text "`_uniq")
        s!"{label} still contains elaborator `_uniq` identifier"
      let tokens := extractFVarTokens text
      require (tokens == expectedAll)
        s!"{label} fvar order differs: got {tokens}, expected {expectedAll}"
    logInfo m!"RECORD_NUMBERING_OK/unrelated_declarations ({beforeIdx} -> {afterIdx})"
  finally
    removeIfExists dir

private def syntheticExport (name : String) (proof : Proof)
    (readInstances : Array ReadInstance) : TermElabM ExportedTexts := do
  let env ← getEnv
  let signature ← match closure env {``True, ``True.intro, ``Nat, ``Nat.zero, ``PairBox} with
    | .ok s => pure s
    | .error e => throwError "{e}"
  let interface : Interface := {
    ambient := env, signature, base := signature, results := {``True}, rawKinds := rootRawKinds }
  let measurements : HostCache := {
    environments := #[(signature, env)],
    readInstances,
    readingInstances := some #[] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let commit := "0000000000000000000000000000000000000000"
  let digest := "2222222222222222222222222222222222222222222222222222222222222222"
  IO.FS.createDirAll ".cache/prototype/parser"
  try
    exportExample name commit proof {} truth [] truth evidence interface measurements #[(#[], 1)]
    exportParsedRecord name commit digest 10 proof {} truth interface measurements #[]
    let checkerRecord ← IO.FS.readFile s!".cache/prototype/examples/{name}/checker-record.txt"
    let derivation ← IO.FS.readFile s!".cache/prototype/examples/{name}/derivation.txt"
    let parsedRecord ← IO.FS.readFile s!".cache/prototype/parser/{name}.record.txt"
    let checkedCore ← IO.FS.readFile s!".cache/prototype/examples/{name}/checked.core"
    return { checkerRecord, derivation, parsedRecord, checkedCore }
  finally
    cleanupExport name

elab "#record_numbering_constructors" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let fvA : FVarId := ⟨Name.mkNum `_uniq 7001⟩
  let fvB : FVarId := ⟨Name.mkNum `_uniq 7002⟩
  let fvC : FVarId := ⟨Name.mkNum `_uniq 7003⟩
  let fvD : FVarId := ⟨Name.mkNum `_uniq 7004⟩
  let fvE : FVarId := ⟨Name.mkNum `_uniq 7005⟩
  let fvF : FVarId := ⟨Name.mkNum `_uniq 7006⟩
  let fvG : FVarId := ⟨Name.mkNum `_uniq 7007⟩
  let fvH : FVarId := ⟨Name.mkNum `_uniq 7008⟩
  let nat := Lean.mkConst ``Nat
  let box := Lean.mkConst ``PairBox
  let ctx := ({} : LocalContext)
    |>.mkLocalDecl fvA `a nat .default
    |>.mkLocalDecl fvB `b nat .default
    |>.mkLocalDecl fvC `c nat .default
    |>.mkLocalDecl fvD `d nat .default
    |>.mkLocalDecl fvE `e nat .default
    |>.mkLocalDecl fvF `f nat .default
    |>.mkLocalDecl fvG `g box .default
    |>.mkLocalDecl fvH `h nat .default
  let scopedLam := addMacroScope `Arta `x 91
  let scopedForall := addMacroScope `Arta `y 92
  let scopedLet := addMacroScope `Arta `z 93
  let lamExpr := Expr.lam scopedLam (.fvar fvA) (.fvar fvB) .default
  let forallExpr := Expr.forallE scopedForall (.fvar fvC) (.fvar fvA) .default
  let letExpr := Expr.letE scopedLet (.fvar fvD) (.fvar fvE) (.fvar fvF) false
  let projExpr := Expr.proj ``PairBox 0 (.fvar fvG)
  let mdataExpr := Expr.mdata {} (.fvar fvH)
  let combined := mkAppN (Lean.mkConst ``True) #[lamExpr, forallExpr, letExpr, projExpr, mdataExpr, .fvar fvB]
  let entry : ReadInstance := {
    source := "synthetic", telescope := ctx, callee := Lean.mkConst ``True,
    argument := combined, domain := Lean.mkConst ``True }
  let records ← syntheticExport s!"record_numbering_ctors_{pid}" (.show {} "True" (.term "True.intro")) #[entry]
  let expected : Array String := #[
    fvarToken 0, fvarToken 1, fvarToken 2, fvarToken 0,
    fvarToken 3, fvarToken 4, fvarToken 5, fvarToken 6, fvarToken 7, fvarToken 1
  ]
  for (label, text) in #[("checker-record.txt", records.checkerRecord),
      ("derivation.txt", records.derivation), ("parsed record", records.parsedRecord)] do
    require (!containsText text "`_uniq") s!"{label} leaked `_uniq`"
    require (!containsText text "_hyg") s!"{label} leaked macro scope in constructor test"
    let tokens := extractFVarTokens text
    require (tokens == expected) s!"{label} constructor order: got {tokens}, expected {expected}"
  logInfo m!"RECORD_NUMBERING_OK/constructors"

elab "#record_numbering_no_collision" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let fvFirst : FVarId := ⟨Name.mkNum `_uniq 999⟩
  let fvAlreadyZero : FVarId := ⟨Name.mkNum `fvar 0⟩
  let nat := Lean.mkConst ``Nat
  let ctx := ({} : LocalContext)
    |>.mkLocalDecl fvFirst `first nat .default
    |>.mkLocalDecl fvAlreadyZero `second nat .default
  let arg := mkAppN (Lean.mkConst ``True) #[.fvar fvFirst, .fvar fvAlreadyZero, .fvar fvFirst, .fvar fvAlreadyZero]
  let entry : ReadInstance := {
    source := "collision", telescope := ctx, callee := Lean.mkConst ``True,
    argument := arg, domain := Lean.mkConst ``True }
  let records ← syntheticExport s!"record_numbering_collision_{pid}" (.show {} "True" (.term "True.intro")) #[entry]
  let expected : Array String := #[fvarToken 0, fvarToken 1, fvarToken 0, fvarToken 1]
  for (label, text) in #[("checker-record.txt", records.checkerRecord),
      ("derivation.txt", records.derivation), ("parsed record", records.parsedRecord)] do
    require (!containsText text "`_uniq") s!"{label} leaked `_uniq`"
    let tokens := extractFVarTokens text
    require (tokens == expected) s!"{label} collision test: got {tokens}, expected {expected}"
  logInfo m!"RECORD_NUMBERING_OK/no_collision"

elab "#record_numbering_skeleton_and_fresh" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let fvS0 : FVarId := ⟨Name.mkNum `_uniq 8100⟩
  let fvS1 : FVarId := ⟨Name.mkNum `_uniq 8101⟩
  let fvS2 : FVarId := ⟨Name.mkNum `_uniq 8102⟩
  let fvS3 : FVarId := ⟨Name.mkNum `_uniq 8103⟩
  let fvS4 : FVarId := ⟨Name.mkNum `_uniq 8104⟩
  let fvS5 : FVarId := ⟨Name.mkNum `_uniq 8105⟩
  let fvR : FVarId := ⟨Name.mkNum `_uniq 8106⟩
  let nat := Lean.mkConst ``Nat
  let ctx := ({} : LocalContext)
    |>.mkLocalDecl fvS0 `s0 nat .default
    |>.mkLocalDecl fvS1 `s1 nat .default
    |>.mkLocalDecl fvS2 `s2 nat .default
    |>.mkLocalDecl fvS3 `s3 nat .default
    |>.mkLocalDecl fvS4 `s4 nat .default
    |>.mkLocalDecl fvS5 `s5 nat .default
    |>.mkLocalDecl fvR `r nat .default
  -- Exercise every Expr-carrying AST node in Render.lean before H6.
  let proof : Proof :=
    .have false {} `p0 (.supplied (.fvar fvS0)) (.supplied (.fvar fvS1)) <|
    .have false {} `p1 "True" (.closerSupplied `evidence #[.fvar fvS2, .fvar fvS0]) <|
    .have false {} `p2 "True" (.bridge (.exists (.fvar fvS3) (.fact .this #[]))) <|
    .show {} "True" (.app (.label `f) #[.supplied (.fvar fvS4), .closerSupplied `evidence #[.fvar fvS5]])
  let entry1 : ReadInstance := {
    source := "shared", telescope := ctx, callee := Lean.mkConst ``True,
    argument := mkApp2 (Lean.mkConst ``True) (.fvar fvS0) (.fvar fvR), domain := Lean.mkConst ``True }
  let records1 ← syntheticExport s!"record_numbering_shared_{pid}" proof #[entry1]
  -- Skeleton assigns 0..5 (repeating 0 in closerSupplied); H6 reuses 0 for fvS0 and assigns 6 to fvR.
  let expectedSkeleton : Array String := #[
    fvarToken 0, fvarToken 1, fvarToken 2, fvarToken 0, fvarToken 3, fvarToken 4, fvarToken 5
  ]
  let expected1 : Array String := expectedSkeleton ++ #[fvarToken 0, fvarToken 6]
  for (label, text) in #[("checker-record.txt", records1.checkerRecord),
      ("derivation.txt", records1.derivation), ("parsed record", records1.parsedRecord)] do
    require (!containsText text "`_uniq") s!"{label} leaked `_uniq`"
    let tokens := extractFVarTokens text
    require (tokens == expected1) s!"{label} skeleton+H6: got {tokens}, expected {expected1}"
  require (!containsText records1.checkedCore "`_uniq") "checked.core leaked `_uniq`"
  require (extractFVarTokens records1.checkedCore == expectedSkeleton)
    s!"checked.core fvar mismatch: {extractFVarTokens records1.checkedCore}"
  -- A subsequent record starts numbering anew: fvR is first (0), fvS0 is second (1).
  let entry2 : ReadInstance := {
    source := "fresh", telescope := ctx, callee := Lean.mkConst ``True,
    argument := mkApp2 (Lean.mkConst ``True) (.fvar fvR) (.fvar fvS0), domain := Lean.mkConst ``True }
  let records2 ← syntheticExport s!"record_numbering_fresh_{pid}" (.show {} "True" (.term "True.intro")) #[entry2]
  let expected2 : Array String := #[fvarToken 0, fvarToken 1]
  for (label, text) in #[("checker-record.txt", records2.checkerRecord),
      ("derivation.txt", records2.derivation), ("parsed record", records2.parsedRecord)] do
    let tokens := extractFVarTokens text
    require (tokens == expected2) s!"{label} fresh record: got {tokens}, expected {expected2}"
  logInfo m!"RECORD_NUMBERING_OK/skeleton_and_fresh"

elab "#record_numbering_supplied_scopes" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let fvX : FVarId := ⟨Name.mkNum `_uniq 8201⟩
  let nat := Lean.mkConst ``Nat
  let ctx := ({} : LocalContext).mkLocalDecl fvX `x nat .default
  let scopedBinder := addMacroScope `Arta `s 94
  let lamWithScope := Expr.lam scopedBinder (.fvar fvX) (.bvar 0) .default
  let proof : Proof := .show {} (.supplied lamWithScope) (.term "True.intro")
  let entry : ReadInstance := {
    source := "scopes", telescope := ctx, callee := Lean.mkConst ``True,
    argument := .fvar fvX, domain := Lean.mkConst ``True }
  let records ← syntheticExport s!"record_numbering_scopes_{pid}" proof #[entry]
  for (label, text) in #[("checked.core", records.checkedCore),
      ("checker-record.txt", records.checkerRecord),
      ("derivation.txt", records.derivation),
      ("parsed record", records.parsedRecord)] do
    require (!containsText text "`_uniq") s!"{label} leaked `_uniq` in supplied binder"
    require (!containsText text "_hyg") s!"{label} leaked macro scope in supplied binder"
  logInfo m!"RECORD_NUMBERING_OK/supplied_scopes"

elab "#record_numbering_contradiction_mvar" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let exportName := s!"record_numbering_contra_{pid}"
  let info ← getConstInfo ``contradictionSample
  let commit := "0000000000000000000000000000000000000000"
  let digest := "4444444444444444444444444444444444444444444444444444444444444444"
  let locations : Array (Array Nat × Nat) := #[(#[], 1)]
  forallTelescope info.type fun xs goal => do
    let ctx ← getLCtx
    withNewLocalInstances xs 0 do
      let env ← getEnv
      let roots : NameSet := { ``False, ``Not, ``absurd }
      let signature ← match closure env roots with
        | .ok s => pure s
        | .error e => throwError "{e}"
      let mut results : NameSet := {}
      for n in signature do
        if let some ci := env.find? n then
          if ← Meta.isProp ci.type then results := results.insert n
      let interface : Interface := {
        ambient := env, signature, base := signature, results, rawKinds := rootRawKinds }
      let bad ← mkFreshExprMVar (some goal)
      let proof : Proof := .show { facts := .only #[.this] }
        (.authoredClaim .contradictionGoal) (.supplied bad)
      let prodCtx : Context := {
        interface, signature := interface.signature, telescope := ctx,
        leaves := #[], universeParams := info.levelParams,
        produceUniverses := true, recordDerivation := true }
      let (produced, prodCache) ← (checkProof prodCtx proof goal).run {
        environments := #[(interface.signature, env)] }
      let locals := ctx.foldl (init := #[]) fun acc d => acc.push d.toExpr
      let closedValue := ctx.mkLambda locals produced.term false
      let decl := Declaration.thmDecl {
        name := `ArtaCore.Input.RecordNumberingControls.AcceptedContradiction ++ Name.mkSimple exportName
        levelParams := info.levelParams, type := info.type, value := closedValue }
      match env.addDeclCore 0 0 decl none with
      | .error ex => Arta.throwKernelError ex "kernel refused contradiction sample"
      | .ok _ => pure ()
      let checkCtx : Context := {
        interface, signature := interface.signature, telescope := ctx,
        leaves := #[], universeParams := info.levelParams, recordDerivation := true }
      let checkCtx ← (checkCtx.withUniverseRecords prodCache).run' {}
      let checkCtx ← (produceContext checkCtx (fun c => checkProof c proof goal)).run' {}
      let (_, checked) ← (checkArtifact checkCtx proof goal info.type closedValue).run {}
      withFreshWorkingDir "contradiction" do
        requireRefusedWith "exportExample (checked contradiction with supplied mvar)"
          "cannot export an unresolved expression" do
          exportExample exportName commit proof ctx goal info.levelParams info.type
            closedValue interface checked locations
        assertNoExportDirs exportName
        requireRefusedWith "exportParsedRecord (checked contradiction with supplied mvar)"
          "cannot export an unresolved expression" do
          exportParsedRecord exportName commit digest 12 proof ctx goal interface checked #[]
        assertNoExportDirs exportName
  logInfo m!"RECORD_NUMBERING_OK/contradiction_mvar"

elab "#record_numbering_refuses_mvar" : command => liftTermElabM do
  let pid ← IO.Process.getPID
  let name := s!"record_numbering_mvar_{pid}"
  let env ← getEnv
  let signature ← match closure env {``True, ``True.intro, ``Nat} with
    | .ok s => pure s
    | .error e => throwError "{e}"
  let interface : Interface := {
    ambient := env, signature, base := signature, results := {``True}, rawKinds := rootRawKinds }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let baseProof : Proof := .show {} "True" (.term "True.intro")
  let baseMeasurements : HostCache := {
    environments := #[(signature, env)],
    readingInstances := some #[] }
  let commit := "0000000000000000000000000000000000000000"
  let digest := "3333333333333333333333333333333333333333333333333333333333333333"
  let badExpr : Expr := Expr.mvar ⟨Name.mkNum `_uniq 42⟩
  let badLevel : Level := Level.mvar ⟨Name.mkNum `_uniq 43⟩
  let badLevelExpr : Expr := Expr.sort badLevel
  let danglingFVar : Expr := Expr.fvar ⟨Name.mkNum `_uniq 4444⟩
  let badTypeCtx : Telescope := ({} : LocalContext).mkLocalDecl ⟨Name.mkNum `_uniq 45⟩ `x badExpr .default
  let badNondepLetCtx : Telescope := ({} : LocalContext).mkLetDecl ⟨Name.mkNum `_uniq 46⟩ `v nat badExpr true
  let checkBoth (caseLabel expectedMessage : String)
      (proof : Proof := baseProof) (ctx : Telescope := {}) (goal : Expr := truth)
      (type : Expr := truth) (value : Expr := evidence)
      (measurements : HostCache := baseMeasurements) : TermElabM Unit := do
    cleanupExport name
    try
      requireRefusedWith s!"exportExample ({caseLabel})" expectedMessage do
        exportExample name commit proof ctx goal [] type value interface measurements #[(#[], 1)]
      assertNoExportFiles name
      requireRefusedWith s!"exportParsedRecord ({caseLabel})" expectedMessage do
        exportParsedRecord name commit digest 10 proof ctx goal interface measurements #[]
      assertNoExportFiles name
    finally
      cleanupExport name
  -- 1. H6 reading instances: argument, callee, domain, telescope, dangling fvar.
  checkBoth "H6 argument expr mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-arg", telescope := {}, callee := truth, argument := badExpr, domain := truth }] })
  checkBoth "H6 argument level mvar" "cannot export an unresolved universe level"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-arg-lvl", telescope := {}, callee := truth, argument := badLevelExpr, domain := truth }] })
  checkBoth "H6 callee expr mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-callee", telescope := {}, callee := badExpr, argument := evidence, domain := truth }] })
  checkBoth "H6 callee level mvar" "cannot export an unresolved universe level"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-callee-lvl", telescope := {}, callee := badLevelExpr, argument := evidence, domain := truth }] })
  checkBoth "H6 domain expr mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-domain", telescope := {}, callee := truth, argument := evidence, domain := badExpr }] })
  checkBoth "H6 domain level mvar" "cannot export an unresolved universe level"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-domain-lvl", telescope := {}, callee := truth, argument := evidence, domain := badLevelExpr }] })
  checkBoth "H6 telescope decl type mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-tel-type", telescope := badTypeCtx, callee := truth, argument := evidence, domain := truth }] })
  checkBoth "H6 telescope nondep let value mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "mvar-tel-let", telescope := badNondepLetCtx, callee := truth, argument := evidence, domain := truth }] })
  checkBoth "H6 callee dangling fvar" "cannot export an unresolved free variable"
    (measurements := { baseMeasurements with readInstances := #[{
      source := "dangling-callee", telescope := {}, callee := danglingFVar, argument := evidence, domain := truth }] })
  -- 2. Universe records: rule constant vectors and written reading vectors.
  checkBoth "rule constant universe level mvar" "cannot export an unresolved universe level"
    (measurements := { baseMeasurements with
      constantInstances := #[{ path := #[], name := ``True, levels := [badLevel], ordinal := 0 }],
      usedConstantInstances := #[0] })
  checkBoth "written reading universe level mvar" "cannot export an unresolved universe level"
    (measurements := { baseMeasurements with
      readingInstances := some #[{ source := "True", levels := #[[badLevel]] }],
      readingCursor := 1 })
  -- 3. Every supplied AST node constructor in Render.lean.
  checkBoth "Written.supplied expr mvar" "cannot export an unresolved expression"
    (proof := .show {} (.supplied badExpr) (.term "True.intro"))
  checkBoth "Written.supplied level mvar" "cannot export an unresolved universe level"
    (proof := .show {} (.supplied badLevelExpr) (.term "True.intro"))
  checkBoth "Justification.supplied expr mvar" "cannot export an unresolved expression"
    (proof := .show {} "True" (.supplied badExpr))
  checkBoth "Justification.supplied level mvar" "cannot export an unresolved universe level"
    (proof := .show {} "True" (.supplied badLevelExpr))
  checkBoth "Justification.closerSupplied expr mvar" "cannot export an unresolved expression"
    (proof := .show {} "True" (.closerSupplied `evidence #[badExpr]))
  checkBoth "BridgeWitness.exists expr mvar" "cannot export an unresolved expression"
    (proof := .show {} "True" (.bridge (.exists badExpr (.fact .this #[]))))
  checkBoth "Argument.supplied expr mvar" "cannot export an unresolved expression"
    (proof := .show {} "True" (.app (.label `f) #[.supplied badExpr]))
  checkBoth "Argument.closerSupplied expr mvar" "cannot export an unresolved expression"
    (proof := .show {} "True" (.app (.label `f) #[.closerSupplied `evidence #[badExpr]]))
  -- 4. Initial context, goal, and judgment display fields.
  checkBoth "initial goal expr mvar" "cannot export an unresolved expression"
    (goal := badExpr)
  checkBoth "initial goal dangling fvar" "cannot export an unresolved free variable"
    (goal := danglingFVar)
  checkBoth "initial telescope decl type mvar" "cannot export an unresolved expression"
    (ctx := badTypeCtx)
  checkBoth "judgment goal expr mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with judgments := #[{
      path := #[], rule := "Show", signature, telescope := {}, goal := badExpr, value := evidence }] })
  checkBoth "judgment value expr mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with judgments := #[{
      path := #[], rule := "Show", signature, telescope := {}, goal := truth, value := badExpr }] })
  checkBoth "judgment telescope type mvar" "cannot export an unresolved expression"
    (measurements := { baseMeasurements with judgments := #[{
      path := #[], rule := "Show", signature, telescope := badTypeCtx, goal := truth, value := evidence }] })
  -- 5. Accepted closed artifact type/value in exportExample (must refuse before writing any file).
  cleanupExport name
  try
    requireRefusedWith "exportExample (accepted type expr mvar)"
      "cannot export an unresolved expression" do
      exportExample name commit baseProof {} truth [] badExpr evidence interface baseMeasurements #[(#[], 1)]
    assertNoExportFiles name
    requireRefusedWith "exportExample (accepted value level mvar)"
      "cannot export an unresolved universe level" do
      exportExample name commit baseProof {} truth [] truth badLevelExpr interface baseMeasurements #[(#[], 1)]
    assertNoExportFiles name
  finally
    cleanupExport name
  -- 6. Isolated working directory: refusing exports must leave parser and example directories absent.
  let lateLevelMVarMeasurements : HostCache := { baseMeasurements with
    readingInstances := some #[{ source := "True", levels := #[[Level.succ badLevel]] }],
    readingCursor := 1 }
  withFreshWorkingDir "parsed_refusal" do
    requireRefusedWith "exportParsedRecord (isolated fresh dir, nested reading level mvar)"
      "cannot export an unresolved universe level" do
      exportParsedRecord name commit digest 10 baseProof {} truth interface lateLevelMVarMeasurements #[]
    assertNoExportDirs name
  withFreshWorkingDir "example_refusal" do
    requireRefusedWith "exportExample (isolated fresh dir, nested reading level mvar)"
      "cannot export an unresolved universe level" do
      exportExample name commit baseProof {} truth [] truth evidence interface
        lateLevelMVarMeasurements #[(#[], 1)]
    assertNoExportDirs name
  logInfo m!"RECORD_NUMBERING_OK/refuses_mvar"

#record_numbering_after
#record_numbering_constructors
#record_numbering_no_collision
#record_numbering_skeleton_and_fresh
#record_numbering_supplied_scopes
#record_numbering_contradiction_mvar
#record_numbering_refuses_mvar

end ArtaCore.Input.RecordNumberingControls
