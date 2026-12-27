import Lean

/-!
# Structures inherited from stated predicates

`@[inherits_structure]` registers a checked constructor with one proof argument.
Ordinary elaboration runs first. On a failed instance request, a constructor may
use a definitionally matching local hypothesis; it never searches for a proof.
A class and target-shape index filters constructors before supply checks; incompatible
choices are refused. The resulting local instance is substituted into the term,
including its proof argument, before returning to the ordinary elaborator.

The term extension is shared by statements, proofs, validation and certificate
replay. It neither changes the instance-synthesis cache nor exempts dependencies
from the reader's scope checks.
-/
namespace Arta.InheritedStructures
open Lean Meta Elab Term

initialize registerTraceClass `Arta.inheritance
initialize registerTraceClass `Arta.inheritance.cost

/-- A checked constructor and the position of its stated predicate. -/
structure Derivation where
  name : Name
  predicateIndex : Nat
  resultClass : Name
  resultKeys : Array DiscrTree.Key
  deriving Inhabited, BEq

/-- Internal evidence for a single already stated proposition; it has no global instances. -/
class Evidence (p : Prop) : Prop where
  proof : p

/-- Registration order is retained for the conservative fallback and ambiguity checks. -/
structure Derivations where
  entries : Array Derivation := #[]
  byClass : NameMap (DiscrTree Derivation) := {}
  deriving Inhabited

/-- Lean 4.36 puts the applied arguments before the receiver in a projection
path. Skip whole argument trees, counting the children still to visit. -/
private def afterArguments : Nat → List DiscrTree.Key → List DiscrTree.Key
  | 0, keys => keys
  | _ + 1, [] => []
  | n + 1, key :: keys => afterArguments (n + key.arity) keys

/-- A field on an unknown receiver can reduce to any value, even when applied.
Fold from the right so the receiver has already been normalized. Its wildcard
then replaces the entire application, leaving all following siblings intact. -/
private def wildcardUnresolvedProjections (keys : List DiscrTree.Key) : List DiscrTree.Key :=
  keys.foldr (fun key rest =>
    match key with
    | .proj _ _ n =>
      match afterArguments n rest with
      | .star :: siblings => .star :: siblings
      | _ => key :: rest
    | _ => key :: rest) []

private def indexPath (type : Expr) : MetaM (Array DiscrTree.Key) :=
  withCanUnfoldPred
    (fun config info => canUnfoldDefault { config with transparency := .default } info)
    (DiscrTree.mkPath type)

initialize registry : SimpleScopedEnvExtension Derivation Derivations ←
  registerSimpleScopedEnvExtension {
    initial := {}
    -- Imported and newly registered constructors build the same in-memory index.
    addEntry := fun state decl =>
      let entry := { decl with resultKeys := (wildcardUnresolvedProjections decl.resultKeys.toList).toArray }
      { entries := state.entries.push entry
        byClass := state.byClass.insert entry.resultClass
          ((state.byClass.find? entry.resultClass).getD {} |>.insertKeyValue entry.resultKeys entry) }
  }

initialize registerBuiltinAttribute {
  name := `inherits_structure
  descr := "derive a structure from a stated predicate"
  applicationTime := .afterTypeChecking
  add := fun name _ kind => do
    let entry ← MetaM.run' do
      forallTelescope (← getConstInfo name).type fun xs result => do
        let some resultClass ← isClass? result
          | throwError "an inheritance declaration must return a class"
        let proofs ← xs.filterM fun x => do
          return !(← x.fvarId!.getBinderInfo).isInstImplicit && (← isProp (← inferType x))
        unless proofs.size == 1 do
          throwError "an inheritance declaration must take one stated predicate"
        let (_, _, indexedResult) ← forallMetaTelescopeReducing (← getConstInfo name).type
        let resultKeys ← indexPath indexedResult
        return { name, predicateIndex := xs.idxOf proofs[0]!, resultClass, resultKeys : Derivation }
    registry.add entry kind
}

private inductive PredicateHead where
  | inductiveType (name : Name)
  | localPredicate (id : FVarId)
  | function (resultHead : Option Name)
  deriving BEq

/-- These weak-head forms cannot change when metavariable arguments are filled.
Definitions and local lets are unfolded first; stuck computations and predicate
metavariables deliberately give no answer. -/
private def rigidPredicateHead? (type : Expr) : MetaM (Option PredicateHead) := do
  match (← withTransparency .default <| whnf type).getAppFn with
  | .const name _ =>
    return if (← getConstInfo name) matches .inductInfo _ then
      some (.inductiveType name) else none
  | .fvar id => return some (.localPredicate id)
  | .forallE .. =>
    forallTelescopeReducing type fun _ result => do
      let head := (← withTransparency .default <| whnf result).getAppFn
      let resultHead ← match head with
        | .const name _ => pure <| if (← getConstInfo name) matches .inductInfo _ then some name else none
        | _ => pure none
      return some (.function resultHead)
  | _ => return none


/-- Unknown result heads remain eligible. Distinct rigid inductive result heads
cannot become definitionally equal when constructor parameters are instantiated. -/
private def compatibleHeads (left right : PredicateHead) : Bool :=
  match left, right with
  | .function (some a), .function (some b) => a == b
  | .function _, .function _ => true
  | _, _ => left == right

/-- Either matching order may determine a higher-order family. A result-first
match must not discard a constructor whose family is fixed by the stated fact. -/
private def canProduce (entry : Derivation) (fact requested : Expr) : MetaM Bool := do
  let saved ← saveState
  try
    let constructor ← mkConstWithFreshMVarLevels entry.name
    let (args, _, result) ← forallMetaTelescopeReducing (← inferType constructor)
    let predicate ← inferType args[entry.predicateIndex]!
    let factType ← inferType fact
    if let some predicateHead ← rigidPredicateHead? predicate then
      if let some factHead ← rigidPredicateHead? factType then
        unless compatibleHeads predicateHead factHead do return false
    let parameters ← saveState
    for predicateFirst in #[false, true] do
      parameters.restore
      if predicateFirst then
        if (← isDefEq predicate factType) && (← isDefEq requested result) then return true
      else
        if (← isDefEq requested result) && (← isDefEq predicate factType) then return true
    return false
  finally saved.restore

/-- Follow ordinary instance premises from the concrete target, without synthesizing
any of them. Its class head selects registered constructors and stated facts whose
result and predicate can both match. Lean's own table keys identify repeated routes within this
walk, including unresolved output parameters. Unknown class heads, unresolved
receiver projections or an unusually deep route retain every constructor. The discrimination tree records the reached
target types with metavariables as wildcards, so directly derived values on unrelated
carriers need no supply probe. All assignments are discarded; no result is cached
across requests. -/
private def relevantDerivations (facts : Array Expr) (requested : Expr) : MetaM (Array (Derivation × Array Expr) × Option (DiscrTree Unit)) := do
  let registered := registry.getState (← getEnv)
  let saved ← saveState
  try
    let rec visit (fuel : Nat) (requested : Expr) (seen : Array Expr)
        (constructors : NameMap (Array Expr)) (targets : DiscrTree Unit) : MetaM (Option (Array Expr × NameMap (Array Expr) × DiscrTree Unit)) := do
      let requested ← instantiateMVars requested
      let key ← SynthInstance.mkTableKey requested
      if seen.contains key then return some (seen, constructors, targets)
      let fuel + 1 := fuel | return none
      let some className ← isClass? requested | return none
      let targetKeys ← indexPath requested
      -- An earlier instance premise can determine this receiver later. Neither
      -- getUnify nor canProduce can yet compare its projection to a fixed index.
      if requested.hasExprMVar && wildcardUnresolvedProjections targetKeys.toList != targetKeys.toList then
        return none
      let mut seen := seen.push key
      let mut constructors := constructors
      let indexed ← withCanUnfoldPred
        (fun config info => canUnfoldDefault { config with transparency := .default } info)
        ((registered.byClass.find? className).getD {} |>.getUnify requested)
      for entry in indexed do
        for fact in facts do
          if ← canProduce entry fact requested then
            let matching := (constructors.find? entry.name).getD #[]
            unless matching.contains fact do
              constructors := constructors.insert entry.name (matching.push fact)
      let mut targets := targets.insertKeyValue targetKeys ()
      for candidate in ← SynthInstance.getInstances requested do
        let probe ← saveState
        try
          let (args, _, result) ← forallMetaTelescopeReducing (← inferType candidate.val)
          unless ← isDefEq requested result do continue
          for i in candidate.synthOrder do
            let some (nextSeen, nextConstructors, nextTargets) ← visit fuel (← inferType args[i]!) seen constructors targets
              | return none
            seen := nextSeen
            constructors := nextConstructors
            targets := nextTargets
        finally probe.restore
      return some (seen, constructors, targets)
    let some (_, constructors, targets) ← withTransparency .default <| visit 32 requested #[] {} {}
      | return (registered.entries.map (fun entry => (entry, facts)), none)
    return (registered.entries.filterMap (fun entry =>
      (constructors.find? entry.name).map fun matching =>
        (entry, facts.filter matching.contains)), some targets)
  finally saved.restore

/-- A probe restores its metavariable context. Move any remaining fresh universe
variables into the caller's context, then recheck the value to recover the universe
constraints imposed by its arguments. Existing variables retain their identities.
Expression metavariables never cross this boundary. -/
private def checkTransportedValue (value : Expr) : MetaM Expr := do
  let mut universes : Std.HashMap LMVarId Level := {}
  for id in (collectLevelMVars {} value).result do
    unless (← getMCtx).lDecls.contains id do
      universes := universes.insert id (← mkFreshLevelMVar)
  let value := value.replaceLevel fun
    | .mvar id => universes[id]?
    | _ => none
  Meta.check value
  instantiateMVars value

/-- Instantiate a constructor using one already stated fact, without theorem search. -/
private def instantiateFromFact (entry : Derivation) (fact : Expr) : MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels entry.name
  let (args, bis, _) ← forallMetaTelescopeReducing (← inferType c)
  let premise := args[entry.predicateIndex]!
  unless ← isDefEq (← inferType premise) (← inferType fact) do return none
  premise.mvarId!.assign fact
  for arg in args, bi in bis do
    if bi.isInstImplicit && !(← arg.mvarId!.isAssigned) then
      let some value ← synthInstance? (← instantiateMVars (← inferType arg)) | return none
      arg.mvarId!.assign value
  return some (← instantiateMVars (mkAppN c args))

private def probeDerivation (entry : Derivation) (fact : Expr) : MetaM (Option Expr) :=
    withNewMCtxDepth do
  let some value ← instantiateFromFact entry fact | return none
  -- Declaration elaboration generalizes universe metavariables afterwards.
  if value.hasExprMVar then return none
  return some value

private def derive (entry : Derivation) (fact : Expr) : MetaM (Option Expr) := do
  (← probeDerivation entry fact).mapM checkTransportedValue

private def withEvidence {α : Type} (facts : List Expr)
    (k : Array Expr → Array Expr → MetaM α) : MetaM α := do
  match facts with
  | [] => k #[] #[]
  | fact :: rest =>
    let evidence := mkApp2 (mkConst ``Evidence.mk) (← inferType fact) fact
    withLetDecl `evidence (← inferType evidence) evidence fun localEvidence =>
      withEvidence rest fun locals values =>
        k (locals.push localEvidence) (values.push evidence)

/-- Let ordinary instance unification determine parameters using only the supplied
facts as predicate evidence. One failed search covers all the nonmatching facts.
The returned index identifies the stated proof retained in the checked value. -/
private def probeAt (entry : Derivation) (facts : Array Expr) (requested : Expr) :
    MetaM (Option (Expr × Fin facts.size)) := do
  let saved ← saveState
  try
    let constructor ← mkConstWithFreshMVarLevels entry.name
    let constructorType ← inferType constructor
    let (parameters, _, _) ← forallMetaTelescopeReducing constructorType
    let predicate ← inferType parameters[entry.predicateIndex]!
    let predicateHead ← rigidPredicateHead? predicate
    let eligible ← facts.filterM fun fact => do
      if let some predicateHead := predicateHead then
        if let some factHead ← rigidPredicateHead? (← inferType fact) then
          return compatibleHeads predicateHead factHead
      return true
    if eligible.isEmpty then return none
    let rec rule (fuel : Nat) (type : Expr) (args : Array Expr) (i : Nat) : MetaM Expr := do
      match fuel, type with
      | fuel + 1, .forallE name domain body bi =>
        if i == entry.predicateIndex then
          withLocalDecl name .instImplicit (mkApp (mkConst ``Evidence) domain) fun evidence => do
            let proof := mkApp2 (mkConst ``Evidence.proof) domain evidence
            mkLambdaFVars #[evidence] (← rule fuel (body.instantiate1 proof) (args.push proof) (i + 1))
        else
          withLocalDecl name bi domain fun arg => do
            mkLambdaFVars #[arg] (← rule fuel (body.instantiate1 arg) (args.push arg) (i + 1))
      | _, _ => pure (mkAppN constructor args)
    let value ← rule constructorType.getNumHeadForalls constructorType #[] 0
    withEvidence eligible.toList fun locals evidence => do
      withLetDecl `derivation (← inferType value) value fun instanceValue => do
        let resolved ← trySynthInstance requested
        -- Class matching unfolds fewer definitions than `assumption`. A stated
        -- predicate may become definitionally equal only after the requested
        -- carrier fixes a parameter, so retry that matching with ordinary
        -- definitional transparency. The temporary cache is discarded.
        let resolved ← match resolved with
          | .some _ => pure resolved
          | _ => withFreshCache (withCanUnfoldPred
              (fun config info => canUnfoldDefault { config with transparency := .default } info)
              (trySynthInstance requested))
        let .some result := resolved | return none
        let result ← instantiateMVars result
        let result ← result.replaceFVarsM (locals.push instanceValue) (evidence.push value)
        let result ← Meta.transform result (pre := fun part =>
          pure <| if part.headBeta == part then .continue else .visit part.headBeta)
        let result ← instantiateMVars result
        let some applied := result.find? fun part =>
            part.getAppFn.isConstOf entry.name &&
              part.getAppNumArgs == constructorType.getNumHeadForalls &&
              !part.hasExprMVar && !part.hasLooseBVars
          | return none
        let arguments := applied.getAppArgs
        let predicateType ← inferType arguments[entry.predicateIndex]!
        for i in Array.finRange facts.size do
          if ← isDefEq predicateType (← inferType facts[i]) then
            let value ← instantiateMVars
              (mkAppN applied.getAppFn (arguments.set! entry.predicateIndex facts[i]))
            return some (value, i)
        return none
  finally saved.restore

private def deriveAt (entry : Derivation) (facts : Array Expr) (requested : Expr) :
    MetaM (Option (Expr × Fin facts.size)) := do
  (← probeAt entry facts requested).mapM fun (value, index) => do
    return (← checkTransportedValue value, index)

/-- Test a candidate using ordinary synthesis, then discard all probe assignments. -/
private def probeSupply (value type : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    withLetDecl `inherited (← inferType value) value fun localValue => do
      let .some result ← trySynthInstance type | return none
      let result ← instantiateMVars result
      if result.hasExprMVar then return none
      return some (← instantiateMVars (← result.replaceFVarsM #[localValue] #[value]))
  finally saved.restore

private def supplies? (value type : Expr) : MetaM (Option Expr) := do
  (← probeSupply value type).mapM checkTransportedValue

/-- Specialize a family from its stated predicate before ordinary synthesis fixes
its remaining indices. Abstract only this probe's unresolved parameters; no
metavariables or temporary local instances cross the boundary. -/
private def probeSuppliedFromFact (entry : Derivation) (fact requested : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let saved ← saveState
  try
    withNewMCtxDepth do
      let some partialValue ← instantiateFromFact entry fact | return none
      if !partialValue.hasExprMVar then return none
      let rule := (← abstractMVars partialValue (levels := false)).expr
      withLetDecl `derivation (← inferType rule) rule fun localRule => do
        let .some result ← trySynthInstance requested | return none
        let result ← instantiateMVars result
        let result ← result.replaceFVarsM #[localRule] #[rule]
        let result ← Meta.transform result (pre := fun part =>
          pure <| if part.headBeta == part then .continue else .visit part.headBeta)
        let result ← instantiateMVars result
        if result.hasExprMVar then return none
        let arity := (← getConstInfo entry.name).type.getNumHeadForalls
        let some value := result.find? fun part =>
            part.getAppFn.isConstOf entry.name && part.getAppNumArgs == arity &&
              !part.hasLooseBVars
          | return none
        return some (value, result)
  finally saved.restore

private def suppliedFromFact (entry : Derivation) (fact requested : Expr) :
    MetaM (Option (Expr × Expr)) := do
  (← probeSuppliedFromFact entry fact requested).mapM fun (value, result) => do
    return (← checkTransportedValue value, ← checkTransportedValue result)

private def available (requested : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut facts := #[]
  for fact in ← getLCtx do
    if !fact.isImplementationDetail && (← isProp fact.type) then
      facts := facts.push fact.toExpr
  let (entries, targets?) ← relevantDerivations facts requested
  let mut values : Array (Expr × Expr) := #[]
  for (entry, eligible) in entries do
    let mut remaining := eligible
    for fact in eligible do
      if let some value ← derive entry fact then
        if let some targets := targets? then
          let matchingTargets ← withCanUnfoldPred
            (fun config info => canUnfoldDefault { config with transparency := .default } info)
            (targets.getUnify (← inferType value))
          if matchingTargets.isEmpty then continue
        if let some result ← supplies? value requested then
          values := values.push (value, result)
      else if let some pair ← suppliedFromFact entry fact requested then
        values := values.push pair
    while !remaining.isEmpty do
      let some (value, index) ← deriveAt entry remaining requested | break
      unless values.any (fun candidate => candidate.1 == value) do
        if let some result ← supplies? value requested then
          values := values.push (value, result)
      remaining := remaining.eraseIdx index.val index.isLt
  return values

/-- Failed synthetic class requests created by the native attempt. -/
private def requests (start : Nat) (includingAssigned : Bool) (onlyFailed := true) :
    TermElabM (Array Expr) := withTraceNode `Arta.inheritance.cost
      (fun _ => pure m!"instance requests (assigned: {includingAssigned})") do
  let mut found := #[]
  let pending := (← get).pendingMVars
  for (id, decl) in (← getMCtx).decls.toList do
    if (decl.index < start && !pending.contains id) ||
        !(decl.kind matches .synthetic) || (!includingAssigned && (← id.isAssigned)) then continue
    let type ← instantiateMVars decl.type
    -- Nested elaboration can leave requests whose binders have already closed.
    -- They belong to that inner reader; an outer replay cannot install their
    -- structures without capturing variables that are no longer in scope.
    let context ← getLCtx
    if type.hasAnyFVar (fun id => !context.contains id) then continue
    -- Preserve pending proof arguments for ordinary elaboration. Reducing a
    -- compatibility abbreviation here could turn an ordinary or undetermined
    -- request into an artificial failure on its bare carrier.
    unless (← isClass? type).isSome do continue
    if onlyFailed then
      let outcome ← trySynthInstance type
      trace[Arta.inheritance] "request {type}: {match outcome with
        | .none => "failed" | .undef => "undetermined" | .some _ => "ordinary"}"
      let .none := outcome | continue
    found := found.push type
  return found

/-- Resolve a failed request using only stated predicates, retaining the checked projection. -/
private def resolveFromStated? (type : Expr) : MetaM (Option (Expr × Expr)) := do
  let mut candidates : Array (Expr × Expr) := #[]
  for (value, result) in ← available type do
    for (previous, recovered) in candidates do
      let sameStructure ← isDefEq (← inferType previous) (← inferType value)
      unless (← isDefEq recovered result) && (!sameStructure || (← isDefEq previous value)) do
        throwError "ambiguous inherited structure for {type}"
    candidates := candidates.push (value, result)
  return candidates[0]?

/-- Ordinary synthesis has priority. A fallback uses only registered constructors,
explicitly stated predicates and the same ambiguity checks as term elaboration. -/
def synthesizeFromStated? (type : Expr) : MetaM (Option Expr) := do
  if let some result ← synthInstance? type then return some result
  return (← resolveFromStated? type).map Prod.snd

/-- Ambiguity matters only for the structures used by a failed request. -/
private def needed (types : Array Expr) : MetaM (Array Expr) :=
    withTraceNode `Arta.inheritance.cost (fun _ => pure m!"needed structures") do
  let mut chosen := #[]
  for type in types do
    if let some (value, _) ← resolveFromStated? type then
      unless chosen.contains value do chosen := chosen.push value
  return chosen

/-- Candidates whose parameters are determined by stated predicates alone. These
also allow native overload resolution and numeral defaulting to run with the
missing structures present. The requests actually used by that replay are checked
for ambiguity afterwards, so an unrelated ambiguous carrier is immaterial. -/
private def statedValues : MetaM (Array Expr) :=
    withTraceNode `Arta.inheritance.cost (fun _ => pure m!"stated structures") do
  let mut values := #[]
  for fact in ← getLCtx do
    if fact.isImplementationDetail || !(← isProp fact.type) then continue
    for entry in (registry.getState (← getEnv)).entries do
      if let some value ← derive entry fact.toExpr then
        let installed ← (← getLocalInstances).anyM fun localInstance =>
          withNewMCtxDepth <| isDefEq localInstance.fvar value
        if installed then continue
        -- Erase compatibility abbreviations before asking whether this carrier
        -- already has an ordinary structure; their unused proof parameters can
        -- otherwise make synthesis succeed only for the compatibility spelling.
        let type ← Meta.transform (← inferType value) (pre := fun part => do
          let reduced ← whnfR part
          return if reduced == part then .continue else .visit reduced)
        if (← synthInstance? type).isSome then continue
        unless values.contains value do values := values.push value
  return values

private def withValues (values : List Expr) (k : TermElabM (Expr × Array Expr)) :
    TermElabM (Expr × Array Expr) := do
  match values with
  | [] => k
  | value :: rest =>
    let type ← inferType value
    let some className ← isClass? type | throwError "inherited constructor returned no class"
    withLetDecl `inherited type value (kind := .implDetail) fun localValue => do
      -- The checked value participates in ordinary synthesis, but is not another
      -- stated predicate from which inheritance may chain further derivations.
      let (term, types) ← mapMetaM (fun action =>
        withReader (fun (ctx : Meta.Context) =>
          { ctx with localInstances := ctx.localInstances.push { className, fvar := localValue } }) action) <|
        withValues rest k
      return (← term.replaceFVarsM #[localValue] #[value],
        ← types.mapM (·.replaceFVarsM #[localValue] #[value]))

/-- Overload failures retain the named instance error inside a structured message. -/
private partial def instanceFailure : MessageData → Bool
  | .tagged name message => errorNameOfKind? name == some `lean.synthInstanceFailed ||
      instanceFailure message
  | .withContext _ message | .withNamingContext _ message | .nest _ message |
      .group message | .ofOriginatingSyntax _ message | .ofWidget _ message => instanceFailure message
  | .compose left right => instanceFailure left || instanceFailure right
  | .trace _ message children => instanceFailure message || children.any instanceFailure
  | _ => false

/-- Compose with the other registered readers of this term form. -/
private def native (stx : Syntax) (expected : Option Expr) : TermElabM Expr := do
  let saved ← saveState
  for entry in termElabAttribute.getEntries (← getEnv) stx.getKind do
    if entry.declName == `Arta.InheritedStructures.elabInherited then continue
    try
      return ← withTermInfoContext' entry.declName stx
        (entry.value stx expected) (expectedType? := expected)
    catch ex =>
      match ex with
      | .internal id _ =>
        if id == unsupportedSyntaxExceptionId then saved.restore (restoreInfo := true)
        else throw ex
      | _ => throw ex
  throwUnsupportedSyntax

/-- Defaulting must not constrain variables belonging to a surrounding application.
Only a binary expression with a known result and entirely local pending holes can
be tested here. In particular, an untyped lambda parameter blocks this probe. -/
private def canProbeDefaults (stx : Syntax) (value : Expr) (start : Nat) : TermElabM Bool := do
  unless stx.isOfKind ``Lean.Parser.Term.binop || stx.isOfKind ``Lean.Parser.Term.binrel do
    return false
  if (← instantiateMVars (← inferType value)).hasExprMVar then return false
  for id in ← value.getMVarDependencies do
    if (← id.getDecl).index < start then
      trace[Arta.inheritance] "default probe blocked by dependency {id.name}: {(← id.getDecl).type}"
      return false
  for id in (← get).pendingMVars do
    if !(← id.isAssigned) && (← id.getDecl).index < start then
      trace[Arta.inheritance] "default probe blocked by pending {id.name}: {(← id.getDecl).type}"
      return false
  trace[Arta.inheritance] "default probe enabled for {stx}"
  return true

/-- Where `message` was logged, as a reference an exception can carry: a thrown error is reported
at its reference, and a logged error knows its place only as a line and column. -/
private def loggedAt (message : Message) : CoreM Syntax := do
  let fileMap ← getFileMap
  let start := fileMap.ofPosition message.pos
  let stop := (message.endPos.map fileMap.ofPosition).getD start
  return .atom (.synthetic start stop) ""

/-- Lean's pending-instance pass logs failures instead of throwing them. A probe
must observe those diagnostics, and a replay must never return apparent success. The error thrown
for one stays where it was logged, at the sentence or justification it is about, rather than at
the proof's `by`, where all a proof's sentences would report it. -/
private def finishPending (start : Nat) : TermElabM Unit :=
    withTraceNode `Arta.inheritance.cost (fun _ => pure m!"default probe") do
  -- A nested justification must not force the surrounding application's still
  -- undetermined arguments. Complete only work introduced by this native attempt.
  let pending := (← get).pendingMVars
  let older ← pending.filterM fun id => return (← id.getDecl).index < start
  modify fun state => { state with pendingMVars := pending.filter (!older.contains ·) }
  try
    let before ← Core.getMessageLog
    synthesizeSyntheticMVarsNoPostponing
    let added := (← Core.getMessageLog).toList.drop before.toList.length
    if let some message := added.find? (·.severity == .error) then
      Core.setMessageLog before
      throw (.error (← loggedAt message) message.data)
  finally
    modify fun state => { state with pendingMVars := state.pendingMVars ++ older }

@[term_elab Lean.Parser.Term.app, term_elab ident, term_elab num, term_elab Lean.Parser.Term.byTactic,
  term_elab Lean.Parser.Term.binop, term_elab Lean.Parser.Term.binrel,
  term_elab Lean.Parser.Term.leftact]
def elabInherited : TermElab := fun stx expected => do
  if (registry.getState (← getEnv)).entries.isEmpty then throwUnsupportedSyntax
  let isTactic := stx.isOfKind ``Lean.Parser.Term.byTactic
  if isTactic then
    let some type := expected | throwUnsupportedSyntax
    if (← instantiateMVars type).hasExprMVar then throwUnsupportedSyntax
  let saved ← saveState
  let start := (← getMCtx).mvarCounter
  let mut result : Except Exception Expr ← try
    withoutErrToSorry do
      let value ← native stx expected
      if isTactic then finishPending start
      pure (.ok value)
  catch ex => do
    let .error _ msg := ex | throw ex
    unless instanceFailure msg do
      -- Meta tactics such as `apply` report an untagged synthesis error. Only
      -- retry one when its state contains a concrete failed class request.
      unless isTactic && !(← requests start (includingAssigned := true)).isEmpty do throw ex
    trace[Arta.inheritance] "native failure in {stx}: {msg}"
    pure (.error ex)
  let mut useDefaults := isTactic
  if let .ok value := result then
    let instantiated ← instantiateMVars value
    -- Keep the native expression: a tactic metavariable carries its expected
    -- binder information, even when its assigned proof has different binders.
    unless instantiated.hasExprMVar do return value
    if ← canProbeDefaults stx instantiated start then
      let probe ← saveState
      try
        withoutErrToSorry (finishPending start)
        probe.restore (restoreInfo := true)
      catch ex =>
        if let .error _ message := ex then
          if instanceFailure message then
            result := .error ex
            useDefaults := true
          else probe.restore (restoreInfo := true)
        else
          probe.restore (restoreInfo := true)
          throw ex
  -- Native elaboration may postpone an instance until a surrounding binder or
  -- relation supplies its inputs. Test those requests before that reader logs
  -- their failure outside this term's elaboration.
  -- Lean also rechecks instances already fixed by the expected type; a failed
  -- coherence check still has an assigned synthetic metavariable.
  let types ← requests start (includingAssigned := result matches .error _)
  let mut values ← if types.isEmpty then pure #[] else needed types
  if result matches .error _ then
    -- Local instance search tries the last installed value first. Keep values
    -- supplied by the stated facts in context order, even when the index also
    -- found one of them for a particular request.
    let stated ← statedValues
    values := values.filter (!stated.contains ·) ++ stated
  trace[Arta.inheritance] "{types.size} failed requests, {values.size} inherited structures"
  if values.isEmpty then
    match result with
    | .ok value => return value
    | .error ex => throw ex
  values ← values.mapM instantiateMVars
  saved.restore (restoreInfo := true)
  values ← values.mapM fun value => do return ← checkTransportedValue value
  let (value, used) ← withValues values.toList do
    let value ← withoutErrToSorry <| native stx expected
    if useDefaults then withoutErrToSorry (finishPending start)
    return (← instantiateMVars value,
      ← requests start (includingAssigned := true) (onlyFailed := false))
  let failed ← used.filterM fun type => return (← trySynthInstance type) matches .none
  discard <| needed failed
  if isTactic then
    if let some expected := expected then
      -- Keep the expected binders during elaboration without storing an `id`
      -- around the proof's ArtaReader rules. Native tactics return this same shape.
      let typedProof ← mkFreshExprMVar expected .syntheticOpaque
      typedProof.mvarId!.assign value
      return typedProof
  return value

end Arta.InheritedStructures
