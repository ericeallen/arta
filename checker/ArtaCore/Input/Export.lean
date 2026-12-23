import ArtaCore.Input.Release
import ArtaCore.Input.Render
import ArtaCore.Host

/-! Publication exports come from the accepted AST and successful judgments,
never from the untrusted producer's claim of success. Expr representations are
constructor-level diagnostics, not a verified round-trip serialization format.
Every rendered expression, universe level, and telescope passes through one
shared fallible export path before any file or directory is written. -/
namespace ArtaCore.Input
open Lean Meta Elab Term

/-- Verify that `displayed` matches `original` structurally up to erased bound-name
macro scopes and the record's free-variable numbering `numbers`, with no metavariables. -/
private def eqvUnderNumbering (numbers : Std.HashMap FVarId Nat) : Expr → Expr → Bool
  | .fvar a, .fvar b =>
    match numbers[a]? with
    | some index => b == numberedFVar index
    | none => false
  | .bvar i, .bvar j => i == j
  | .sort u, .sort v => u == v && !u.hasMVar
  | .const n us, .const m vs => n == m && us == vs && !us.any Level.hasMVar
  | .app f₁ a₁, .app f₂ a₂ =>
    eqvUnderNumbering numbers f₁ f₂ && eqvUnderNumbering numbers a₁ a₂
  | .lam _ t₁ b₁ i₁, .lam _ t₂ b₂ i₂ =>
    i₁ == i₂ && eqvUnderNumbering numbers t₁ t₂ && eqvUnderNumbering numbers b₁ b₂
  | .forallE _ t₁ b₁ i₁, .forallE _ t₂ b₂ i₂ =>
    i₁ == i₂ && eqvUnderNumbering numbers t₁ t₂ && eqvUnderNumbering numbers b₁ b₂
  | .letE _ t₁ v₁ b₁ d₁, .letE _ t₂ v₂ b₂ d₂ =>
    d₁ == d₂ && eqvUnderNumbering numbers t₁ t₂ &&
      eqvUnderNumbering numbers v₁ v₂ && eqvUnderNumbering numbers b₁ b₂
  | .lit l₁, .lit l₂ => l₁ == l₂
  | .mdata d₁ e₁, .mdata d₂ e₂ => d₁ == d₂ && eqvUnderNumbering numbers e₁ e₂
  | .proj n₁ i₁ e₁, .proj n₂ i₂ e₂ =>
    n₁ == n₂ && i₁ == i₂ && eqvUnderNumbering numbers e₁ e₂
  | _, _ => false

/-- Validate a universe vector through the shared fallible level export path. -/
private def exportLevelsM (levels : List Level) (context : String := "") : TermElabM (List Level) :=
  match exportLevels levels with
  | .ok validated => pure validated
  | .error message =>
    if context.isEmpty then throwError "{message}"
    else throwError "{message} ({context})"

/-- Validate an expression through the shared fallible export path for `repr` output:
refuse any expression or level metavariable, erase bound-name macro scopes,
number free variables by first occurrence in `fvars`, and verify structural
equivalence up to bound names and the record's free-variable numbering. -/
private def exportExpr (expression : Expr) (fvars : IO.Ref FVarNumbering) : TermElabM Expr := do
  let state ← fvars.get
  let (displayed, updated) ← match (numberExportExpr true expression).run state with
    | .ok result => pure result
    | .error message => throwError "{message}"
  unless eqvUnderNumbering updated.assigned expression displayed do
    throwError "public diagnostic changed an expression beyond bound names and free-variable numbering"
  if !expression.hasFVar then
    unless expression.eqv displayed do
      throwError "public diagnostic changed an expression beyond bound names"
  fvars.set updated
  return displayed

/-- Validate and export a closed expression (refusing metavariables first via the
shared export path, then open free variables). -/
private def exportClosedExpr (expression : Expr) (fvars : IO.Ref FVarNumbering)
    (openError : String) : TermElabM Expr := do
  if let .error message := validateExportExpr expression then
    throwError "{message}"
  if expression.hasFVar then
    throwError "{openError}"
  exportExpr expression fvars

/-- Validate an expression for display in `ctx` through the shared fallible export
path: refuse any expression/level metavariable and any free variable outside `ctx`. -/
private def validateDisplayExpr (ctx : Telescope) (expression : Expr) : TermElabM Unit := do
  if let .error message := validateExportExpr expression then
    throwError "{message}"
  if expression.hasFVar then
    for id in freeVars expression do
      unless (ctx.find? id).isSome do
        throwError "{unresolvedExportPrefix} free variable outside telescope"

/-- Validate every declaration type and value (including non-dependent lets) in a
telescope through the shared fallible export path. -/
private def validateExportTelescope (ctx : Telescope) : TermElabM Unit := do
  let mut prefixCtx : Telescope := {}
  for d in ctx do
    validateDisplayExpr prefixCtx d.type
    if let some value := d.value? (allowNondep := true) then
      validateDisplayExpr prefixCtx value
    prefixCtx := prefixCtx.addDecl d

/-- Single choke point for pretty-printed display fields: validates `ctx` once,
then validates every displayed expression before calling `ppExpr`. -/
private def withExportDisplay {α : Type} (ctx : Telescope)
    (k : (Expr → TermElabM Format) → TermElabM α) : TermElabM α := do
  validateExportTelescope ctx
  withLCtx ctx #[] <| k fun expression => do
    validateDisplayExpr ctx expression
    ppExpr expression

private def exportDisplayExpr (ctx : Telescope) (expression : Expr) : TermElabM Format :=
  withExportDisplay ctx (· expression)

private def formatTelescopeLines (ctx : Telescope) (showExpr : Expr → TermElabM Format) :
    TermElabM String := do
  let entries ← ctx.foldlM (init := #[]) fun lines d => do
    let ty ← showExpr d.type
    let value ← match d.value? with
      | none => pure ""
      | some e => pure s!" := {← showExpr e}"
    pure (lines.push s!"{d.userName} : {ty}{value}")
  pure (String.intercalate "\n" entries.toList)

private def renderProofForExport (proof : Proof) (fvars : IO.Ref FVarNumbering) :
    TermElabM String :=
  renderProofWithM (exportExpr · fvars) proof

private def renderDerivationForExport (proof : Proof) (fvars : IO.Ref FVarNumbering) :
    TermElabM String :=
  renderDerivationWithM (exportExpr · fvars) proof

private def variables (ctx : Telescope) : Array Expr :=
  ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr

private def exportReadInstanceHeader (inserted : ReadInstance) : TermElabM String :=
  withExportDisplay inserted.telescope fun showExpr => do
    pure s!"\nSource: {inserted.source}\nCallee: {← showExpr inserted.callee}\nInstance type: {← showExpr inserted.domain}\nInstance: {← showExpr inserted.argument}\nInstance constants: {(constants inserted.argument).toList}\n"

private def judgmentText (j : CheckedJudgment) (fvars : IO.Ref FVarNumbering) : TermElabM String :=
  withExportDisplay j.telescope fun showExpr => do
    let telText ← formatTelescopeLines j.telescope showExpr
    let goalDisplay ← showExpr j.goal
    let valueDisplay ← showExpr j.value
    let binders := variables j.telescope
    let type := j.telescope.mkForall binders j.goal false
    let value := j.telescope.mkLambda binders j.value false
    let shownType ← exportClosedExpr type fvars s!"cannot export an open judgment at {j.path}"
    let shownValue ← exportClosedExpr value fvars s!"cannot export an open judgment at {j.path}"
    pure s!"\nRule {j.rule}, path {j.path}\nSignature: {j.signature.toList}\nTelescope:\n{telText}\nGoal: {goalDisplay}\nTerm: {valueDisplay}\nClosed type (Expr): {repr shownType}\nClosed term (Expr): {repr shownValue}\n"

/-- Publish the records consumed by the independent pass. Constants inside
written terms have one vector per native constant occurrence, including
repeated occurrences; separate records supply rule heads. -/
private def universeRecordsText (measurements : HostCache) : TermElabM String := do
  let some readings := measurements.readingInstances
    | throwError "cannot export a derivation without checked written readings"
  unless measurements.usedConstantInstances.size == measurements.constantInstances.size do
    throwError "cannot export unused rule constant records"
  unless measurements.readingCursor == readings.size do
    throwError "cannot export unused written readings"
  let mut text := s!"\nRecorded universe inputs: {measurements.constantInstances.size} rule constant records; {readings.size} written readings.\nEvery rule constant record was consumed and every written reading was verified.\nNative reading completed defaults, instances, coercions, and postponed syntax before the checker applied recorded universe vectors.\nWitnesses carry universe vectors in Expr.const nodes; written readings record only vectors in constant-occurrence preorder.\n\nRule constant universe instances:\n"
  for record in measurements.constantInstances do
    let levels ← exportLevelsM record.levels s!"rule constant {record.path}: {record.name}"
    text := text ++ s!"\nRULE_CONSTANT {record.path}: {record.name}, occurrence {record.ordinal}\nUniverse vector: {repr levels}\n"
  text := text ++ "\nVerified written readings (universe vectors in constant-occurrence preorder):\n"
  for index in [:readings.size] do
    let record := readings[index]!
    let levels ← record.levels.mapM (exportLevelsM · s!"written universe vector {index}")
    text := text ++ s!"\nWRITTEN_READING {index}\nSource: {repr record.source}\nConstant-occurrence universe vectors: {repr levels}\n"
  return text

/-- Export only after independent kernel acceptance and structural comparison.
Every rendered expression, universe level, and telescope is validated before
any directory or file is created. -/
def exportExample (name commit : String) (proof : Proof) (ctx : Telescope) (goal : Expr)
    (levels : List Name) (type value : Expr) (interface : Interface)
    (measurements : HostCache) (locations : Array (Array Nat × Nat)) : TermElabM Unit := do
  let (context, goalText) ← withExportDisplay ctx fun showExpr => do
    pure (← formatTelescopeLines ctx showExpr, ← showExpr goal)
  let checkedCoreFVars ← IO.mkRef ({} : FVarNumbering)
  let checkedCoreBody ← renderProofForExport proof checkedCoreFVars
  let checkedCore := s!"-- Arta core derivation. Concrete text rendered from the checked AST.\n-- Direct AST input; no byte parser is claimed.\n-- Initial telescope and goal are in context.txt.\n{checkedCoreBody}\n"
  let contextTxt := s!"Theorem {name}\nUniverses: {levels}\nInitial telescope:\n{context}\nGoal: {goalText}\n\nAmbient signature names:\n{interface.signature.toList}\n\nBase signature names:\n{interface.base.toList}\n\nResult names:\n{interface.results.toList}\n\nAllowed raw syntax kinds:\n{interface.rawKinds.toList}\n"
  let mut theories := "Closer declarations (frozen before acceptance).\nTheories are result names; their closed signatures are computed by cl.\n"
  for closer in interface.closers do
    theories := theories ++ s!"\ncloser {closer.name}, theory size {closer.theory.size}, theory {closer.theory}\n"
  for eliminator in interface.eliminators do
    theories := theories ++ s!"\neliminator {eliminator.name}\ncases {eliminator.cases}\npositions {eliminator.positions}\nhasMajor {eliminator.hasMajor}\n"
  let derivationFVars ← IO.mkRef ({} : FVarNumbering)
  let readableFVars ← IO.mkRef ({} : FVarNumbering)
  let derivationType ← exportExpr type derivationFVars
  let derivationValue ← exportExpr value derivationFVars
  let derivationSkeleton ← renderDerivationForExport proof derivationFVars
  let readableSkeleton ← renderDerivationForExport proof readableFVars
  let mut derivation := s!"ACCEPTED\nArta core derivation.\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reread every written raw term, reconstructed every rule,\nand compared its assembled type and value structurally up to bound names with\nthat accepted artifact. Both comparisons passed; all leaf records were consumed.\nBound names have compiler macro scopes erased; terms remain alpha-equivalent.\n\nLevel parameters: {levels}\nAccepted type (Expr): {repr derivationType}\nAccepted value (Expr): {repr derivationValue}\n\nAST rule skeleton:\n{derivationSkeleton}\n\nSuccessful recomputed judgments (postorder):\n"
  let mut readable := s!"ACCEPTED\nArta core derivation.\nImplementation commit: {commit}\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reconstructed the proof and compared its assembled\ntype and value structurally up to bound names with that accepted artifact.\nBoth comparisons passed; all {measurements.usedLeaves.size} leaf records were consumed.\nKernel calls: {measurements.kernelCalls}; distinct replay environments: {measurements.environments.size}.\nThe complete closed artifact and recorded universe inputs are included below.\n\n\nGoal: {goalText}\n\n{readableSkeleton}\n\nSource origins (original source lines; local listing lines in source-map.tsv):\n"
  for (path, line) in locations do
    derivation := derivation ++ s!"SOURCE_NODE {path} LINE {line}\n"
    readable := readable ++ s!"SOURCE_NODE {path} LINE {line}\n"
  readable := readable ++ "\nSuccessful recomputed judgments (postorder):\n"
  for judgment in measurements.judgments do
    derivation := derivation ++ (← judgmentText judgment derivationFVars)
    let goalDisplay ← exportDisplayExpr judgment.telescope judgment.goal
    let names := judgment.telescope.foldl (init := #[]) fun ns d => ns.push d.userName
    readable := readable ++ s!"\n{judgment.path}: {judgment.rule}\nSignature: {judgment.signature.size} declarations; telescope: {names}\nGoal: {goalDisplay}\n"
  derivation := derivation ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  readable := readable ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  for inserted in measurements.readInstances do
    let header ← exportReadInstanceHeader inserted
    let derivationArg ← exportExpr inserted.argument derivationFVars
    let readableArg ← exportExpr inserted.argument readableFVars
    derivation := derivation ++ header ++ s!"Instance (Expr): {repr derivationArg}\n"
    readable := readable ++ header ++ s!"Instance (Expr): {repr readableArg}\n"
  let universeRecords ← universeRecordsText measurements
  derivation := derivation ++ universeRecords
  readable := readable ++ universeRecords
  let readableType ← exportExpr type readableFVars
  let readableValue ← exportExpr value readableFVars
  readable := readable ++ s!"\nComplete closed artifact (including all witness constant universe vectors):\nAccepted type (Expr): {repr readableType}\nAccepted value (Expr): {repr readableValue}\n"
  let interfaceFVars ← IO.mkRef ({} : FVarNumbering)
  let mut declarations := "Trusted imported interface declarations.\nOpaque theorem bodies are not exported; transparent definitions retain values.\nBound names have compiler macro scopes erased; terms remain alpha-equivalent.\n"
  for constant in interface.signature do
    let some info := interface.ambient.toKernelEnv.find? constant
      | throwError "missing exported interface declaration {constant}"
    let shownType ← exportClosedExpr info.type interfaceFVars
      s!"cannot export open interface declaration type: {constant}"
    declarations := declarations ++ s!"\n{constant}, levels {info.levelParams}\nType (Expr): {repr shownType}\n"
    if let .defnInfo definition := info then
      let shownValue ← exportClosedExpr definition.value interfaceFVars
        s!"cannot export open interface declaration value: {constant}"
      declarations := declarations ++ s!"Transparent value (Expr): {repr shownValue}\n"
  let directory : System.FilePath := s!".cache/prototype/examples/{name}"
  IO.FS.createDirAll directory
  IO.FS.writeFile (directory / "checked.core") checkedCore
  IO.FS.writeFile (directory / "context.txt") contextTxt
  IO.FS.writeFile (directory / "closers.txt") theories
  IO.FS.writeFile (directory / "derivation.txt") derivation
  IO.FS.writeFile (directory / "checker-record.txt") readable
  IO.FS.writeFile (directory / "interface.txt") declarations

/-- A readable record of the parsed tree, using only the successful independent
pass. Keep leaf certificates exact without repeating their large Expr trees at
every enclosing judgment. This does not change or regenerate the published text.
Every rendered expression, universe level, and telescope is validated before
any file is written. -/
def exportParsedRecord (name commit digest : String) (inputBytes : Nat) (proof : Proof)
    (ctx : Telescope) (goal : Expr) (interface : Interface) (measurements : HostCache)
    (leaves : Array Leaf) : TermElabM Unit := do
  let goalText ← exportDisplayExpr ctx goal
  let readableFVars ← IO.mkRef ({} : FVarNumbering)
  let skeleton ← renderDerivationForExport proof readableFVars
  let mut readable := s!"ACCEPTED\nArta core derivation. Parsed-tree derivation.\nImplementation commit: {commit}\nInput: examples/{name}/proof.arta.lean\nInput SHA-256: {digest}\nInput bytes: {inputBytes}\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reconstructed this parsed tree and compared its closed\ntype and value structurally up to bound names with that accepted artifact.\nBoth comparisons passed; all {measurements.usedLeaves.size} leaf records were consumed.\nThe parsed heading and normalized surface assertions also passed.\nProof nodes: {measurements.sentences.size}; successful judgments: {measurements.judgments.size}.\nKernel calls: {measurements.kernelCalls}; distinct replay environments: {measurements.environments.size}.\nKernel calls include inference, type checks, reduction and definitional equality.\nThis readable diagnostic is not an independently replayable serialization.\nTerms below are display summaries; each recorded leaf has its complete closed\nExpr witness below, with no pretty-printer omissions.\n\nGoal: {goalText}\n\n{skeleton}\n\nCloser declarations (frozen before acceptance):\n"
  for closer in interface.closers do
    readable := readable ++ s!"closer {closer.name}, theory size {closer.theory.size}, theory {closer.theory}\n"
  readable := readable ++ "\nSuccessful recomputed judgments (postorder):\n"
  for judgment in measurements.judgments do
    let entry ← withExportDisplay judgment.telescope fun showExpr => do
      let telText ← formatTelescopeLines judgment.telescope showExpr
      pure s!"\n{judgment.path}: {judgment.rule}\nSignature: {judgment.signature.size} declarations\nTelescope:\n{telText}\nGoal: {← showExpr judgment.goal}\nTerm (display): {← showExpr judgment.value}\n"
    readable := readable ++ entry
    for closer in interface.closers do
      if judgment.rule == s!"J-Closer {closer.name}" then
        readable := readable ++ s!"Closer theory size: {closer.theory.size}\nKernel witness type check: passed in this restricted signature and telescope.\n"
  readable := readable ++ "\nRecorded witnesses (consumed by the independent checker):\n"
  for path in measurements.usedLeaves do
    let hits := measurements.judgments.filter fun j =>
      j.path == path && (j.rule.startsWith "J-Closer ")
    -- This bounded pilot has only closer leaves. Refuse to publish a witness
    -- with an invented telescope if a future input introduces another kind.
    unless hits.size == 1 do throwError "record requires one closer judgment at leaf {path}"
    let some judgment := hits[0]? | throwError "record missing closer judgment at {path}"
    let some leaf := leaves.find? (·.path == path) | throwError "record missing leaf {path}"
    if let .error message := validateExportExpr leaf.term then
      throwError "{message}"
    -- Certificates abstract the obligation's original telescope; the closer's
    -- successful judgment retains the smaller, bracket-restricted telescope.
    let some obligation := measurements.judgments.find? fun j =>
      j.path == path && j.rule == "O-Just"
      | throwError "record requires a direct closer obligation at {path}"
    let binders := variables judgment.telescope
    unless sameTerm (leaf.term.instantiateRev (variables obligation.telescope)) judgment.value do
      throwError "recorded witness differs from checked judgment at {path}"
    let type := judgment.telescope.mkForall binders judgment.goal false
    let value := judgment.telescope.mkLambda binders judgment.value false
    let shownType ← exportClosedExpr type readableFVars s!"cannot export open recorded witness at {path}"
    let shownValue ← exportClosedExpr value readableFVars s!"cannot export open recorded witness at {path}"
    readable := readable ++ s!"\nWITNESS {path}: {judgment.rule}\nKernel witness type check: passed.\nClosed type (Expr): {repr shownType}\nClosed witness (Expr): {repr shownValue}\n"
    let some (_, required) := measurements.leafRequirements.find? (·.1 == path)
      | throwError "record missing checked closer requirements at {path}"
    readable := readable ++ s!"Required theory results beyond carried scope: {required.toList}\n"
  readable := readable ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  for inserted in measurements.readInstances do
    let header ← exportReadInstanceHeader inserted
    let readableArg ← exportExpr inserted.argument readableFVars
    readable := readable ++ header ++ s!"Instance (Expr): {repr readableArg}\n"
  readable := readable ++ (← universeRecordsText measurements)
  IO.FS.createDirAll ".cache/prototype/parser"
  IO.FS.writeFile s!".cache/prototype/parser/{name}.record.txt" readable
end ArtaCore.Input
