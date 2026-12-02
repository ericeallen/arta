import ArtaCore.Input.Release
import ArtaCore.Input.Render
import ArtaCore.Host

/-! Publication exports come from the accepted AST and successful judgments,
never from the untrusted producer's claim of success. Expr representations are
constructor-level diagnostics, not a verified round-trip serialization format. -/
namespace ArtaCore.Input
open Lean Meta Elab Term

/-- Public diagnostics keep bound names readable, omitting compiler macro scopes.
The expression is alpha-equivalent: constants, indices and all other data stay exact. -/
private def publicBinderNames : Expr → Expr
  | .app f a => .app (publicBinderNames f) (publicBinderNames a)
  | .lam n t b i => .lam n.eraseMacroScopes (publicBinderNames t) (publicBinderNames b) i
  | .forallE n t b i => .forallE n.eraseMacroScopes (publicBinderNames t) (publicBinderNames b) i
  | .letE n t v b d => .letE n.eraseMacroScopes (publicBinderNames t)
      (publicBinderNames v) (publicBinderNames b) d
  | .mdata data e => .mdata data (publicBinderNames e)
  | .proj n i e => .proj n i (publicBinderNames e)
  | e => e

private def publicExpression (expression : Expr) : TermElabM Expr := do
  let displayed := publicBinderNames expression
  unless expression.eqv displayed do
    throwError "public diagnostic changed an expression beyond bound names"
  return displayed

private def variables (ctx : Telescope) : Array Expr :=
  ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr

private def telescopeText (ctx : Telescope) : TermElabM String :=
  withLCtx ctx #[] do
    let entries ← ctx.foldlM (init := #[]) fun lines d => do
      let ty ← ppExpr d.type
      let value ← match d.value? with
        | none => pure ""
        | some e => pure s!" := {← ppExpr e}"
      pure (lines.push s!"{d.userName} : {ty}{value}")
    pure (String.intercalate "\n" entries.toList)

private def judgmentText (j : CheckedJudgment) : TermElabM String :=
  withLCtx j.telescope #[] do
    let binders := variables j.telescope
    let type := j.telescope.mkForall binders j.goal false
    let value := j.telescope.mkLambda binders j.value false
    if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then
      throwError "cannot export an open or unresolved judgment at {j.path}"
    pure s!"\nRule {j.rule}, path {j.path}\nSignature: {j.signature.toList}\nTelescope:\n{← telescopeText j.telescope}\nGoal: {← ppExpr j.goal}\nTerm: {← ppExpr j.value}\nClosed type (Expr): {repr (← publicExpression type)}\nClosed term (Expr): {repr (← publicExpression value)}\n"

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
    text := text ++ s!"\nRULE_CONSTANT {record.path}: {record.name}, occurrence {record.ordinal}\nUniverse vector: {repr record.levels}\n"
  text := text ++ "\nVerified written readings (universe vectors in constant-occurrence preorder):\n"
  for index in [:readings.size] do
    let record := readings[index]!
    if record.levels.any (fun levels => levels.any Level.hasMVar) then
      throwError "cannot export an unresolved written universe vector {index}"
    text := text ++ s!"\nWRITTEN_READING {index}\nSource: {repr record.source}\nConstant-occurrence universe vectors: {repr record.levels}\n"
  return text

/-- Export only after independent kernel acceptance and structural comparison. -/
def exportExample (name commit : String) (proof : Proof) (ctx : Telescope) (goal : Expr)
    (levels : List Name) (type value : Expr) (interface : Interface)
    (measurements : HostCache) (locations : Array (Array Nat × Nat)) : TermElabM Unit := do
  let directory : System.FilePath := s!".cache/prototype/examples/{name}"
  IO.FS.createDirAll directory
  let context ← telescopeText ctx
  let goalText ← withLCtx ctx #[] (ppExpr goal)
  IO.FS.writeFile (directory / "checked.core")
    s!"-- Arta core derivation. Concrete text rendered from the checked AST.\n-- Direct AST input; no byte parser is claimed.\n-- Initial telescope and goal are in context.txt.\n{renderProof proof}\n"
  IO.FS.writeFile (directory / "context.txt")
    s!"Theorem {name}\nUniverses: {levels}\nInitial telescope:\n{context}\nGoal: {goalText}\n\nAmbient signature names:\n{interface.signature.toList}\n\nBase signature names:\n{interface.base.toList}\n\nResult names:\n{interface.results.toList}\n\nAllowed raw syntax kinds:\n{interface.rawKinds.toList}\n"
  let mut theories := "Closer declarations (frozen before acceptance).\nTheories are result names; their closed signatures are computed by cl.\n"
  for closer in interface.closers do
    theories := theories ++ s!"\ncloser {closer.name}, theory size {closer.theory.size}, theory {closer.theory}\n"
  for eliminator in interface.eliminators do
    theories := theories ++ s!"\neliminator {eliminator.name}\ncases {eliminator.cases}\npositions {eliminator.positions}\nhasMajor {eliminator.hasMajor}\n"
  IO.FS.writeFile (directory / "closers.txt") theories
  let mut derivation := s!"ACCEPTED\nArta core derivation.\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reread every written raw term, reconstructed every rule,\nand compared its assembled type and value structurally up to bound names with\nthat accepted artifact. Both comparisons passed; all leaf records were consumed.\nBound names have compiler macro scopes erased; terms remain alpha-equivalent.\n\nLevel parameters: {levels}\nAccepted type (Expr): {repr (← publicExpression type)}\nAccepted value (Expr): {repr (← publicExpression value)}\n\nAST rule skeleton:\n{renderDerivation proof}\n\nSuccessful recomputed judgments (postorder):\n"
  let mut readable := s!"ACCEPTED\nArta core derivation.\nImplementation commit: {commit}\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reconstructed the proof and compared its assembled\ntype and value structurally up to bound names with that accepted artifact.\nBoth comparisons passed; all {measurements.usedLeaves.size} leaf records were consumed.\nKernel calls: {measurements.kernelCalls}; distinct replay environments: {measurements.environments.size}.\nThe complete closed artifact and recorded universe inputs are included below.\n\n\nGoal: {goalText}\n\n{renderDerivation proof}\n\nSource origins (original source lines; local listing lines in source-map.tsv):\n"
  for (path, line) in locations do
    derivation := derivation ++ s!"SOURCE_NODE {path} LINE {line}\n"
    readable := readable ++ s!"SOURCE_NODE {path} LINE {line}\n"
  readable := readable ++ "\nSuccessful recomputed judgments (postorder):\n"
  for judgment in measurements.judgments do
    derivation := derivation ++ (← judgmentText judgment)
    let summary ← withLCtx judgment.telescope #[] do
      let names := judgment.telescope.foldl (init := #[]) fun ns d => ns.push d.userName
      pure s!"\n{judgment.path}: {judgment.rule}\nSignature: {judgment.signature.size} declarations; telescope: {names}\nGoal: {← ppExpr judgment.goal}\n"
    readable := readable ++ summary
  derivation := derivation ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  readable := readable ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  for inserted in measurements.readInstances do
    let entry ← withLCtx inserted.telescope #[] do
      pure s!"\nSource: {inserted.source}\nCallee: {← ppExpr inserted.callee}\nInstance type: {← ppExpr inserted.domain}\nInstance: {← ppExpr inserted.argument}\nInstance constants: {(constants inserted.argument).toList}\nInstance (Expr): {repr (← publicExpression inserted.argument)}\n"
    derivation := derivation ++ entry
    readable := readable ++ entry
  let universeRecords ← universeRecordsText measurements
  derivation := derivation ++ universeRecords
  readable := readable ++ universeRecords
  readable := readable ++ s!"\nComplete closed artifact (including all witness constant universe vectors):\nAccepted type (Expr): {repr (← publicExpression type)}\nAccepted value (Expr): {repr (← publicExpression value)}\n"
  IO.FS.writeFile (directory / "derivation.txt") derivation
  IO.FS.writeFile (directory / "checker-record.txt") readable
  let mut declarations := "Trusted imported interface declarations.\nOpaque theorem bodies are not exported; transparent definitions retain values.\nBound names have compiler macro scopes erased; terms remain alpha-equivalent.\n"
  for constant in interface.signature do
    let some info := interface.ambient.toKernelEnv.find? constant
      | throwError "missing exported interface declaration {constant}"
    unless info.type.eqv (publicBinderNames info.type) do
      throwError "public interface changed a declaration type beyond bound names: {constant}"
    if let .defnInfo definition := info then
      unless definition.value.eqv (publicBinderNames definition.value) do
        throwError "public interface changed a declaration value beyond bound names: {constant}"
    declarations := declarations ++ s!"\n{constant}, levels {info.levelParams}\nType (Expr): {repr (publicBinderNames info.type)}\n"
    if let .defnInfo definition := info then
      declarations := declarations ++ s!"Transparent value (Expr): {repr (publicBinderNames definition.value)}\n"
  IO.FS.writeFile (directory / "interface.txt") declarations

/-- A readable record of the parsed tree, using only the successful independent
pass. Keep leaf certificates exact without repeating their large Expr trees at
every enclosing judgment. This does not change or regenerate the published text. -/
def exportParsedRecord (name commit digest : String) (inputBytes : Nat) (proof : Proof)
    (ctx : Telescope) (goal : Expr) (interface : Interface) (measurements : HostCache)
    (leaves : Array Leaf) : TermElabM Unit := do
  let goalText ← withLCtx ctx #[] (ppExpr goal)
  let mut readable := s!"ACCEPTED\nArta core derivation. Parsed-tree derivation.\nImplementation commit: {commit}\nInput: examples/{name}/proof.arta.lean\nInput SHA-256: {digest}\nInput bytes: {inputBytes}\nThe complete closed term was accepted as a theorem by Lean's kernel.\nThe independent checker reconstructed this parsed tree and compared its closed\ntype and value structurally up to bound names with that accepted artifact.\nBoth comparisons passed; all {measurements.usedLeaves.size} leaf records were consumed.\nThe parsed heading and normalized surface assertions also passed.\nProof nodes: {measurements.sentences.size}; successful judgments: {measurements.judgments.size}.\nKernel calls: {measurements.kernelCalls}; distinct replay environments: {measurements.environments.size}.\nKernel calls include inference, type checks, reduction and definitional equality.\nThis readable diagnostic is not an independently replayable serialization.\nTerms below are display summaries; each recorded leaf has its complete closed\nExpr witness below, with no pretty-printer omissions.\n\nGoal: {goalText}\n\n{renderDerivation proof}\n\nCloser declarations (frozen before acceptance):\n"
  for closer in interface.closers do
    readable := readable ++ s!"closer {closer.name}, theory size {closer.theory.size}, theory {closer.theory}\n"
  readable := readable ++ "\nSuccessful recomputed judgments (postorder):\n"
  for judgment in measurements.judgments do
    let entry ← withLCtx judgment.telescope #[] do
      pure s!"\n{judgment.path}: {judgment.rule}\nSignature: {judgment.signature.size} declarations\nTelescope:\n{← telescopeText judgment.telescope}\nGoal: {← ppExpr judgment.goal}\nTerm (display): {← ppExpr judgment.value}\n"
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
    if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then
      throwError "cannot export open recorded witness at {path}"
    readable := readable ++ s!"\nWITNESS {path}: {judgment.rule}\nKernel witness type check: passed.\nClosed type (Expr): {repr (← publicExpression type)}\nClosed witness (Expr): {repr (← publicExpression value)}\n"
    let some (_, required) := measurements.leafRequirements.find? (·.1 == path)
      | throwError "record missing checked closer requirements at {path}"
    readable := readable ++ s!"Required theory results beyond carried scope: {required.toList}\n"
  readable := readable ++ "\nProp-valued instance arguments inserted by reading (H6):\n"
  for inserted in measurements.readInstances do
    let entry ← withLCtx inserted.telescope #[] do
      pure s!"\nSource: {inserted.source}\nCallee: {← ppExpr inserted.callee}\nInstance type: {← ppExpr inserted.domain}\nInstance: {← ppExpr inserted.argument}\nInstance constants: {(constants inserted.argument).toList}\nInstance (Expr): {repr (← publicExpression inserted.argument)}\n"
    readable := readable ++ entry
  readable := readable ++ (← universeRecordsText measurements)
  IO.FS.writeFile s!".cache/prototype/parser/{name}.record.txt" readable
end ArtaCore.Input
