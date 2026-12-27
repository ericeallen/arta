import ArtaReader.Certify.Certify
import ArtaReader.Certify.Quote
import ArtaReader.Obligations
import ArtaSemantics.Complete

/-!
# Replayable certificate theorems

`#certify_theorems native cmd` elaborates the original command in its live scope, assembles
and independently verifies its selected candidate, then emits closed certificate data, a
`checkDerivation` equality and conditional correspondence and completeness. `kernel` uses
`decide +kernel` instead. Native proofs belong in a separate replay module: their compiler
axiom must not become part of the companion's ordinary proof modules.

A text that leaves out a reason gets no theorem, though a draft supplies the reason and the certificate
accepts the proof (`requireReasons`).
-/
namespace Arta.Certify.Emission

open Lean Meta Elab
open ArtaSemantics hiding Term
open Certificates

-- These instances quote finite certificate data; no quotation asserts its correctness.
deriving instance ToExpr for EntryKind
deriving instance ToExpr for OpenImplication
deriving instance ToExpr for EntryMetadata
deriving instance ToExpr for Entry
deriving instance ToExpr for CitationSchema
deriving instance ToExpr for Auxiliaries
deriving instance ToExpr for ArtaSemantics.BindMetadata
deriving instance ToExpr for ArtaSemantics.Bind
deriving instance ToExpr for ArtaSemantics.SplitKind
deriving instance ToExpr for ReboundRoute
deriving instance ToExpr for SplitBindings
deriving instance ToExpr for Branch, Skeleton
deriving instance ToExpr for Transparency
deriving instance ToExpr for UseCopy
deriving instance ToExpr for TrustedClaim
deriving instance ToExpr for ByDefinitionWitness
deriving instance ToExpr for ReasonWitness
deriving instance ToExpr for Known
deriving instance ToExpr for ProofWhy
deriving instance ToExpr for CaseChangePlace
deriving instance ToExpr for CaseGoalChange
deriving instance ToExpr for CaseTaken
deriving instance ToExpr for CaseVariant
deriving instance ToExpr for DisjunctionKind
deriving instance ToExpr for Row
deriving instance ToExpr for ArtaSemantics.Derivation

/-- The proof-producing evaluator; both modes still require independent candidate verification. -/
inductive Mode where
  | native | kernel
  deriving BEq

/-- Count incoming edges once per distinct quoted expression, without expanding its DAG. -/
private partial def quoteReferences (e : Expr) : StateM (ExprMap Nat) Unit := do
  let count := ((← get)[e]?).getD 0
  modify (·.insert e (count + 1))
  if count == 0 then
    e.foldlM (fun _ child => quoteReferences child) ()

private structure QuotedNode where
  value : Expr
  size : Nat := 1
  depth : Nat := 1

private structure DataSharing where
  nodes : ExprMap QuotedNode := {}
  next : Nat := 0

/-- Retain sharing in the generated program, not just in the in-memory quotation. Each helper
is ordinary closed data, checked by the kernel and compiled before a caller can use it. -/
private partial def shareData (name : Name) (references : ExprMap Nat) (e : Expr) :
    StateRefT DataSharing TermElabM QuotedNode := do
  if let some node := (← get).nodes[e]? then return node
  let node : QuotedNode ← match e with
    | .app f a => do
      let f ← shareData name references f
      let a ← shareData name references a
      pure {
        value := e.updateApp! f.value a.value
        size := f.size + a.size + 1
        depth := max f.depth a.depth + 1 }
    | .const .. | .sort .. | .lit .. => pure { value := e }
    | _ => throwError "unsupported certificate data quotation"
  let node ← if node.size ≥ 256 || node.depth ≥ 32 ||
      (node.size ≥ 8 && (references[e]?).getD 0 > 1) then do
    let index := (← get).next
    modify fun state => { state with next := index + 1 }
    let helper := name ++ Name.num `_shared index
    -- As for separate source declarations, one helper's compilation must not consume the
    -- next helper's allowance. Each helper itself retains the configured finite limit.
    withCurrHeartbeats do
      let type ← inferType node.value
      withOptions (Elab.async.set · false) do
        addAndCompile (.defnDecl {
          name := helper, levelParams := [], type, value := node.value
          hints := .regular 0, safety := .safe })
    pure { value := mkConst helper }
  else pure node
  modify fun state => { state with nodes := state.nodes.insert e node }
  return node

/-- Eight named data declarations keep the assertion readable; their closed helpers preserve
repeated subexpressions and bound the size and depth of each compiled definition. -/
private def dataDecl {α : Type} [ToExpr α] (name : Name) (value : α) :
    StateRefT DataSharing TermElabM Expr := withCurrHeartbeats do
  Progress.report name "quoting certificate data"
  let value := ShareCommon.shareCommon (toExpr value)
  if value.hasFVar || value.hasMVar then
    throwError "certificate data {name} is not closed"
  let (_, references) := (quoteReferences value).run {}
  let before := (← get).next
  let node ← shareData name references value
  let added := (← get).next - before
  Progress.report name s!"checking and compiling certificate data ({added} new shared helpers)"
  withCurrHeartbeats do
    withOptions (Elab.async.set · false) do
      addAndCompile (.defnDecl {
        name, levelParams := [], type := toTypeExpr α, value := node.value,
        hints := .regular 0, safety := .safe })
  Progress.report name "compiled certificate data"
  return mkConst name

/-- Emit only the actual selected candidate after every independent check has accepted it.
The conclusion quantifies over judgments satisfying the exact claims returned by the checker;
Lean's reconstruction of those claims is a separate, already required verifier stage. -/
private def emit (name : Name) (mode : Mode) (assembled : Assembly) (candidate : Candidate)
    (verdict : Certificates.Verdict) : TermElabM (Name × Name) := do
  unless verdict.stage == .checked && verdict.validatorKnown && verdict.mismatches == 0 do
    throwError "certificate emission requires independent acceptance: {verdict.line}"
  -- The emitted declarations name the checker's data types and its completeness theorem, so
  -- they must be in the source's environment; otherwise the kernel meets an unknown constant
  -- partway through emission (`certificateSource --emit` on a source without the semantics).
  unless (← getEnv).contains ``checkDerivation_complete do
    throwError "certificate emission needs `ArtaSemantics.Complete` among the source's \
      imports: the certificate theorems state its checker and completeness theorem"
  let namespaceName := name ++ `certificate
  let (sig, sharing) ← (dataDecl (namespaceName ++ `signature) assembled.signature).run {}
  let (aux, sharing) ← (dataDecl (namespaceName ++ `auxiliaries) assembled.auxiliaries).run sharing
  let (ctx, sharing) ← (dataDecl (namespaceName ++ `context) candidate.context).run sharing
  let (goal, sharing) ← (dataDecl (namespaceName ++ `goal) candidate.goal).run sharing
  let (text, sharing) ← (dataDecl (namespaceName ++ `text) candidate.text).run sharing
  let (skeleton, sharing) ← (dataDecl (namespaceName ++ `skeleton) candidate.skeleton).run sharing
  let (derivation, sharing) ← (dataDecl (namespaceName ++ `derivation) candidate.derivation).run sharing
  let some claims := ArtaSemantics.checkDerivation assembled.signature assembled.auxiliaries
      candidate.context candidate.goal candidate.text candidate.skeleton candidate.derivation
      (complete := true)
    | throwError "verified candidate no longer passes the checker"
  let (claims, _) ← (dataDecl (namespaceName ++ `claims) claims).run sharing
  -- Compilation of closed data has its own per-declaration allowances; the proof phases
  -- receive the configured finite allowance afresh after those declarations finish.
  withCurrHeartbeats do
    let checked ← mkAppM ``ArtaSemantics.checkDerivation
      #[sig, aux, ctx, goal, text, skeleton, derivation, toExpr true]
    let assertion ← mkEq checked (← mkAppM ``Option.some #[claims])
    Progress.report name "proving checker equality"
    let tactic ← match mode with
      | .native => `(by native_decide)
      | .kernel => `(by decide +kernel)
    let proof ← Term.elabTermEnsuringType tactic assertion
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    let accepted := namespaceName ++ `accepted
    addAndCompile (.thmDecl {
      name := accepted, levelParams := [], type := assertion, value := proof
    }) (logCompileErrors := false)
    -- Lean 4.33 creates a fresh native axiom. Check that its proposition is this
    -- closed checker's Boolean equality.
    let standard := #[``propext, ``Classical.choice, ``Quot.sound]
    let compilerAxioms := (← collectAxioms accepted).filter (fun ax => !standard.contains ax)
    let expectedCount := if mode == .native then 1 else 0
    unless compilerAxioms.size == expectedCount do
      throwError "unexpected certificate compiler axioms: {compilerAxioms}"
    Progress.report name "checking compiler trust"
    withCurrHeartbeats do
      let booleanEquality ← mkEq (← mkDecide assertion) (toExpr true)
      for ax in compilerAxioms do
        let info ← getConstInfo ax
        unless info.isAxiom && !info.type.hasFVar && !info.type.hasMVar &&
            (ax.toString.splitOn "._native.native_decide.ax_").length == 2 do
          throwError "unexpected native certificate axiom {ax}"
        unless ← isDefEq info.type booleanEquality do
          throwError "native axiom {ax} does not assert this closed checker equality"
        logInfo m!"native compiler axiom {ax} : {info.type}"
      Progress.report name "proving conditional correspondence"
      withCurrHeartbeats do
        let (value, type) ← withLocalDeclD `J (mkConst ``Judgments) fun J => do
          let value ← mkAppOptM ``checkDerivation_complete
            #[some J, some sig, some aux, some ctx, some goal, some text, some skeleton,
              some derivation, some claims, some (mkConst accepted)]
          let value ← mkLambdaFVars #[J] value
          return (value, ← inferType value)
        let correspondence := namespaceName ++ `correspondence
        addAndCompile (.thmDecl {
          name := correspondence, levelParams := [], type, value
        }) (logCompileErrors := false)
        let axioms ← collectAxioms correspondence
        unless axioms.all (fun ax => standard.contains ax || compilerAxioms.contains ax) do
          throwError "unexpected correspondence axioms: {axioms}"
        return (accepted, correspondence)

/-- Verify and refine an actual assembly before producing any theorem declarations. -/
def certifyAndEmit (name : Name) (mode : Mode) (assembled : Assembly) :
    TermElabM (Name × Name) := do
  let (verdict, candidate) ← verifyRefined assembled
  logInfo verdict.line
  Progress.report name "verified; theorem emission"
  -- Emission has the same finite allowance as other phases. Work already spent validating
  -- the source and candidate must not consume the theorem producer's own allowance.
  withCurrHeartbeats do
    Progress.report name "theorem emission (fresh allowance)"
    emit name mode assembled candidate verdict

/-- Refuse `cmd`, elaborated already, if its text gives no reason for an obligation, as `arta-lean check`
and `arta-lean dev certify` do (`Obligations.unjustifiedIn`): a draft can prove the obligation, and then
only the text shows the gap. -/
def requireReasons (cmd : Syntax) : Command.CommandElabM Unit := do
  let some recorded ← unjustifiedObligations.get
    | throwError "certificate theorem emission needs the record of the obligations that the text gives no \
        reason for (`Arta.unjustifiedObligations`), kept while the text is elaborated"
  let own := recorded.filter (·.position?.all fun place => cmd.getRange?.any (·.contains place))
  let fileMap ← getFileMap
  let places := (Obligations.unjustifiedIn (← getEnv) #[cmd] own).toList.map fun obligation =>
    match obligation.position? with
    | some place => s!"on line {(fileMap.toPosition place).line}"
    | none => "for an obligation without a place in the source"
  unless places.isEmpty do
    throwError "certificate theorem emission requires every reason, and this text gives no reason \
      {", ".intercalate places.eraseDups}"

/-- Emit the certificate theorems of the theorem named `id`, which `statement` writes, with ArtaReader proof
`block`, which the current command `cmd` has already elaborated in the current scope, recovering exactly the
theorem and section variables the production certifier uses. The generated declarations contain no free
section variables. Returns the theorem's name, or `none` if its proof is not built from ArtaReader's
rules. -/
def emitTheorem (cmd id : Syntax) (statement : Validate.StatementSource) (block : Syntax) (mode : Mode) :
    Command.CommandElabM (Option Name) := do
  let some name ← Validate.declarationName? id
    | throwError "certificate theorem emission cannot resolve declaration {id}"
  let some (.thmInfo info) := (← getEnv).find? name
    | throwError "certificate theorem emission cannot find {name}"
  unless Validate.builtFromRules (.thmInfo info) do return none
  if info.value.hasSorry then
    throwError "certificate theorem emission requires an actual ArtaReader proof"
  -- The proof is there, so what it left without a reason is recorded.
  requireReasons cmd
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let sourceAxioms ← collectAxioms name
  unless sourceAxioms.all standard.contains do
    throwError "the original source proof has nonstandard axioms: {sourceAxioms}"
  let scope ← Command.getScope
  let names ← Command.runTermElabM fun xs => do
    let sections ← (scope.varUIds.zip xs).mapM fun (uid, x) =>
      return (uid, (← x.fvarId!.getUserName).eraseMacroScopes)
    match ← assemble name statement block info.type info.value sections with
    | .error verdict => throwError "{verdict.line}"
    | .ok assembled => certifyAndEmit name mode assembled
  let acceptedAxioms ← collectAxioms names.1
  let correspondenceAxioms ← collectAxioms names.2
  logInfo m!"{names.1}: axioms {acceptedAxioms}\n{names.2}: axioms {correspondenceAxioms}"
  let compilerAxioms := acceptedAxioms.filter (fun ax => !standard.contains ax)
  let report := json% { "kind": "certificate-theorem",
    "name": $(((privateToUserName? name).getD name).toString),
    "mode": $(if mode == .native then "native" else "kernel"),
    "source_axioms": $(sourceAxioms.map (·.toString)),
    "accepted": $(names.1.toString), "correspondence": $(names.2.toString),
    "compiler_axioms": $(compilerAxioms.map (·.toString)),
    "accepted_axioms": $(acceptedAxioms.map (·.toString)),
    "correspondence_axioms": $(correspondenceAxioms.map (·.toString)) }
  logInfo report.compress
  return some name

/-- Emit the certificate theorems of every theorem with a ArtaReader proof that `cmd`, a command
already elaborated in the current scope, declares, finding them as `Certificates.certifyCommand`
does after the reader's frontend elaborates a command. Returns their names.

Emission is tooling, not mathematics: a book must not import it (`Libraries.importRefusals`).
The companion replay (`certificateSource --emit`, `scripts/CertifyCompanion.lean`) therefore
elaborates the original book unchanged, its header and scope checks included, and calls this
after each command from a tool that links this module, never through the book's imports. The tool sets
`unjustifiedObligations` to `some #[]` before it elaborates the book (`requireReasons`). -/
partial def emitElaborated (cmd : Syntax) (mode : Mode) : Command.CommandElabM (Array Name) := do
  if cmd.getKind == ``Lean.Parser.Command.in then
    Command.elabCommand (← `(command| section))
    try
      Command.elabCommand cmd[0]
      return ← emitElaborated cmd[2] mode
    finally
      Command.elabCommand (← `(command| end))
  let blocks := Validate.theoremBlocksIn (← getEnv) cmd
  unless blocks.isEmpty do
    let env ← getEnv
    return ← blocks.filterMapM fun (id, block) =>
      emitTheorem cmd id (Validate.statementSource env cmd id) block mode
  cmd.getArgs.foldlM (init := #[]) fun acc arg => return acc ++ (← emitElaborated arg mode)

/-- Elaborate `cmd` in the current scope, then emit the certificate theorems of the one theorem
with a ArtaReader proof it declares (`emitElaborated`). For tests and diagnostics outside a book. -/
def emitCommand (cmd : Syntax) (mode : Mode) : Command.CommandElabM Unit := do
  let kept := (← unjustifiedObligations.get).isSome
  unless kept do unjustifiedObligations.set (some #[])
  try
    Command.elabCommand cmd
    if ← MonadLog.hasErrors then
      throwError "certificate theorem emission requires source elaboration without errors"
    let emitted ← emitElaborated cmd mode
    unless emitted.size == 1 do
      throwError "certificate theorem emission expects one ArtaReader theorem declaration with an \
        actual ArtaReader proof; found {emitted.size}"
  finally unless kept do unjustifiedObligations.set none

syntax (name := emitNative) "#certify_theorems " &"native " command : command
syntax (name := emitKernel) "#certify_theorems " &"kernel " command : command
@[command_elab emitNative] def elabNative : Command.CommandElab := fun stx =>
  emitCommand stx[2] .native
@[command_elab emitKernel] def elabKernel : Command.CommandElab := fun stx =>
  emitCommand stx[2] .kernel

end Arta.Certify.Emission
