import ArtaCore.Raw
import ArtaCore.Rules
import ArtaCore.Translations
import ArtaCore.Surface

namespace ArtaCore
open Lean Meta Elab Term

/-- A goal can inherit names from an inspected formula, from separate
constructor fields, or through a computed binder. A missing source grants none. -/
inductive GoalSource where
  | inherited (source : Option Expr)
  | fields (sources : Array (Option Expr))
  | underBinder (body : GoalSource)
  deriving Inhabited

/-- A manuscript body carries the binder names of its verified conclusion.
A core proof can also inherit an explicitly supplied source from its context. -/
structure ProofInput where
  tree : Proof
  headingBinders : Option (Array Name) := none
  /-- The source names of the aggregate formula for a multipart proof. -/
  partBinders : Option (String × Array Name) := none
  deriving Inhabited

instance : Coe Proof ProofInput := ⟨fun tree => {tree}⟩
instance : Coe ProofInput Proof := ⟨ProofInput.tree⟩

namespace ProofInput
export Proof («have» «show» «suffices» «let» suppose choose take letDef «split» «cases» casesFor)
end ProofInput

/-- An induction bridge can prefix the old goal with computed binders. Only
the suffix that is the old goal inherits its source. -/
def GoalSource.withPrefix? (written : GoalSource) (goal : Expr) (formula : Expr) : Option GoalSource :=
  if formula.equal goal then some written else
    match formula with
    | .forallE _ _ body _ => .underBinder <$> written.withPrefix? goal body
    | _ => none

def GoalSource.source? (written : GoalSource) (_goal : Expr) : MetaM (Option Expr) :=
  match written with
  | .inherited source => source.mapM instantiateMVars
  | .fields _ | .underBinder _ => pure none

def GoalSource.afterBinder (written : GoalSource) (goal value : Expr) : MetaM GoalSource := do
  if let .underBinder body := written then return body
  let source ← written.source? goal
  return .inherited (source.bind fun e => match e.consumeMData with
    | .forallE _ _ body _ => some (body.instantiate1 (anonymousBinders value))
    | _ => none)

def GoalSource.replaceFVars (written : GoalSource) (fromExprs toExprs : Array Expr) : GoalSource :=
  let replace := fun (e : Option Expr) => e.map (·.replaceFVars fromExprs (toExprs.map anonymousBinders))
  match written with
  | .inherited source => .inherited (replace source)
  | .fields sources => .fields (sources.map replace)
  | .underBinder body => .underBinder (body.replaceFVars fromExprs toExprs)

/-- Read the field in the constructor declaration before substituting its
parameters. A field ending in a parameter inherits that parameter's source.
This also handles the two implications of `Iff.intro`. -/
def GoalSource.splitField (written : GoalSource) (env : Environment) (goal constructor : Expr)
    (index : Nat) : MetaM GoalSource := do
  if let .fields sources := written then return .inherited (sources[index]?.join)
  let some source ← written.source? goal | return .inherited none
  let source := source.consumeMData
  let some (.ctorInfo ctor) := env.find? constructor.getAppFn.constName!
    | return .inherited none
  unless source.getAppFn.isConstOf ctor.induct do return .inherited none
  let preceding := ctor.numParams + index
  let mut type := ctor.type
  for _ in [:preceding] do
    let .forallE _ _ body _ := type.consumeMData | return .inherited none
    type := body
  let .forallE _ domain _ _ := type.consumeMData | return .inherited none
  return fieldSource (source.getAppArgs.extract 0 ctor.numParams) preceding domain
where
  fieldSource (parameters : Array Expr) (depth : Nat) : Expr → GoalSource
    | .mdata _ e => fieldSource parameters depth e
    | .forallE _ _ body _ => .underBinder (fieldSource parameters (depth + 1) body)
    | .bvar n => .inherited (if n < depth then parameters[depth - 1 - n]? else none)
    | _ => .inherited none

structure Context where
  interface : Interface
  signature : Signature
  telescope : Telescope
  leaves : Array Leaf
  goalSource : GoalSource := .inherited none
  partBinders : Option (Array Name) := none
  /-- A restated part may give an existential a different name just above its proof. -/
  suggestPartWitness : Bool := false
  constantInstances : Array ConstantInstance := #[]
  readingInstances : Array RecordedReading := #[]
  universeParams : List Name := []
  /-- Explicit untrusted universe production, independently of closer production. -/
  produceUniverses : Bool := false
  path : Array Nat := #[]
  recordDerivation : Bool := false
  referenceTelescope : Option Telescope := none
  referenceSignature : Option Signature := none
  equationMarks : Array (FVarId × FVarId) := #[]
  /-- The conventional spellings supplied by the enclosing induction arms. -/
  inductionNames : NameSet := {}
  producer : Option (Name → Telescope → Array Expr → Expr → TermElabM Expr) := none
  cachedClosures : Array (SignatureClosure interface.ambient) := #[]

def Context.withHeadingBinders (c : Context) (names : Option (Array Name)) (goal : Expr) : MetaM Context := do
  let some names := names | return c
  let written ← IO.ofExcept (withWrittenBinderNames (← instantiateMVars goal) names)
  return {c with goalSource := .inherited (some written)}

def Context.withProofBinders (c : Context) (input : ProofInput) (goal : Expr) : MetaM Context := do
  let c ← c.withHeadingBinders input.headingBinders goal
  let some (source, names) := input.partBinders | return c
  let .suffices _ (.text text) _ _ := input.tree
    | throwError "parts: binder names require a multipart bridge"
  unless text == source do
    throwError "parts: binder names must belong to the aggregate part formula"
  return {c with partBinders := some names}

def Context.child (c : Context) (n : Nat) : Context := { c with path := c.path.push n, partBinders := none }

/-- Every induction issues its singular name anew. A field's name is issued only by an arm
that binds that field. Both the source reader and the native telescope use this rule. -/
def armOwnsInductionName (fields : Array Name) (name : Name) : Bool :=
  name == `ih || fields.any fun field => !field.isAnonymous && field.eraseMacroScopes.appendBefore "ih" == name

/-- Hide the spelling, keeping the local's identity and formula for quotations and for any
author-given alias. The immutable parent context restores its names on leaving the arm. -/
def Context.enterInductionArm (c : Context) (telescope : Telescope) (principle : Eliminator)
    (fields hypotheses : Array Name) : Context := Id.run do
  unless principle.scopesHypotheses do return {c with telescope}
  let owns := armOwnsInductionName fields
  let expired := c.inductionNames.filter owns
  let inherited := expired.foldl (init := c.inductionNames) fun names n => names.erase n
  let names := (hypotheses.filter owns).foldl (init := inherited) fun names n => names.insert n
  let telescope := if expired.isEmpty then telescope else
    c.telescope.foldl (init := telescope) fun ctx d =>
      if expired.contains d.userName then ctx.setUserName d.fvarId (d.userName.appendAfter "✝") else ctx
  return {c with telescope, inductionNames := names}

/-- Read a minor premise against the fresh motive to identify its induction hypotheses
and, for a single target, the field to which a hypothesis belongs. -/
def inductionHypothesisRole (domain motive : Expr) (fields : Array Expr) (targets : Nat) :
    MetaM (Bool × Option Nat) :=
  forallTelescopeReducing domain fun _ result => do
    let result ← whnf result
    if result.getAppFn != motive then return (false, none)
    if targets != 1 then return (true, none)
    return (true, result.getAppArgs.back?.bind fun target =>
      fields.findIdx? fun field => field == target || field == target.getAppFn)

def Context.record (c : Context) (rule : String) (goal value : Expr)
    (citedFacts : Array FVarId := #[]) (contradiction : Option ContradictionSelection := none)
    (inductionSubject : Option RecordedReading := none)
    (citedDefinitions : FVarIdSet := {}) (citedGlobals : Signature := {}) : CheckM Unit := do
  if c.recordDerivation then
    modify fun st => { st with judgments := st.judgments.push {
      path := c.path, rule, signature := c.signature, telescope := c.telescope,
      equationMarks := c.equationMarks, citedFacts, citedDefinitions, citedGlobals, contradiction, inductionSubject, goal, value } }

def withTelescope {α : Type} (ctx : Telescope) (action : CheckM α) : CheckM α :=
  withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 action

/-- P0 Const consumes a mandatory instance. Only an explicitly untrusted
production pass may create a fresh vector to be fixed before acceptance. -/
def Context.constant (c : Context) (name : Name) (computed : Option (List Level) := none)
    (normalizeComputed : Bool := true) : CheckM Expr := do
  let ordinal := ((← get).constantCalls.filter (fun (path, called) => path == c.path && called == name)).size
  modify fun state => {state with constantCalls := state.constantCalls.push (c.path, name)}
  let recorded := c.constantInstances.filter (fun chosen =>
    chosen.path == c.path && chosen.name == name && chosen.ordinal == ordinal)
  if recorded.size > 1 then throwError "repeated constant universe instance for {name} at {c.path}"
  if let some chosen := recorded[0]? then
    if let some computed := computed then
      let expected := if normalizeComputed then computed.map Level.normalize else computed
      unless chosen.levels == expected do
        throwError "computed rule universe instance differs from record"
    let value := Lean.mkConst name chosen.levels
    checkRecordedUniverses c.interface.ambient
      (c.universeParams ++ (← get).universeParams ++ universeParameters c.telescope (.sort .zero)) value
    let _ ← ArtaCore.infer c.interface.ambient c.signature c.telescope value
    let some index := c.constantInstances.findIdx? (fun entry => entry.path == c.path && entry.name == name && entry.ordinal == ordinal)
      | throwError "missing constant universe instance for {name} at {c.path}"
    modify fun state => {state with usedConstantInstances :=
      if state.usedConstantInstances.contains index then state.usedConstantInstances
      else state.usedConstantInstances.push index}
    if c.produceUniverses || c.producer.isSome then
      modify fun state => {state with generatedConstantInstances := state.generatedConstantInstances.push chosen}
    return value
  unless c.produceUniverses || c.producer.isSome do
    throwError "missing constant universe instance for {name} at {c.path}"
  let value ← match computed with
    | some levels => pure (Lean.mkConst name
        (if normalizeComputed then levels.map Level.normalize else levels))
    | none => withEnv c.interface.ambient <| withTelescope c.telescope <| mkConstWithFreshMVarLevels name
  modify fun state => {state with generatedConstantInstances := state.generatedConstantInstances.push {
    path := c.path, name, levels := value.constLevels!, ordinal }}
  return value

def ruleApp (c : Context) (name : Name) (args : Array Expr) : CheckM Expr := do
  let value ← withEnv c.interface.ambient <| withTelescope c.telescope <| mkAppM name args
  let value ← instantiateMVars value
  let head ← c.constant name (some value.getAppFn.constLevels!)
  return mkAppN head value.getAppArgs

/-- Reconstruct implicit positions natively before checking the canonical head.
A record cannot select a different implicit argument or universe expression. -/
def ruleAppOptions (c : Context) (name : Name) (args : Array (Option Expr)) : CheckM Expr := do
  let value ← withEnv c.interface.ambient <| withTelescope c.telescope <| mkAppOptM name args
  let value ← instantiateMVars value
  let head ← c.constant name (some value.getAppFn.constLevels!)
  return mkAppN head value.getAppArgs

/-- The rule's formulas are the readings, rather than inferred aliases of them. -/
def ruleAppFull (c : Context) (name : Name) (args : Array Expr) : CheckM Expr :=
  ruleAppOptions c name (args.map some)

/-- Every public judgment starts in verification mode unless its caller
explicitly requested untrusted production. Reader-only APIs remain elaborators. -/
def Context.beginJudgment (c : Context) (goal : Expr) : CheckM Unit := do
  if !c.produceUniverses && c.producer.isNone && (← get).readingInstances.isNone then
    let parameters := c.universeParams ++ universeParameters c.telescope goal
    modify fun state => {state with
      readingInstances := some c.readingInstances
      constantInstances := c.constantInstances
      universeParams := parameters}

def Context.equationFacts (c : Context) : FVarIdSet :=
  c.equationMarks.foldl (fun facts mark => facts.insert mark.1) {}

def Context.readLeanTerm (c : Context) (text : String) (expected : Option Expr := none) : CheckM Expr := do
  try
    ArtaCore.readLeanTerm c.interface c.signature c.telescope text expected c.referenceTelescope
      c.equationFacts (if c.recordDerivation then some c.path else none)
  catch error => throwError "read at {c.path}, `{text}`: {error.toMessageData}"

/-- Recorded data, like read data, can determine a result's universe instance.
This elaboration step is followed by kernel typing at the instantiated type. -/
def Context.instantiateArgumentType (c : Context) (value expected : Expr) : CheckM Expr := do
  let expected ← instantiateMVars expected
  if expected.hasExprMVar then throwError "unfinished reading at record boundary"
  if value.hasMVar || expected.hasMVar then
    -- Kernel replay environments contain kernel declarations, not the frontend
    -- table Meta reads. Elaborate in the ambient environment; the completed
    -- premise is independently kernel-checked in the item's exact signature.
    withEnv c.interface.ambient <| withLCtx c.telescope #[] do
      unless ← isDefEq (← inferType value) expected do throwError "argument type mismatch"
  instantiateMVars expected

/-- Supplied values are checked at exactly the position where a reading would stand. -/
def Context.supplied (c : Context) (term : Expr) (expected : Option Expr := none) : CheckM Expr := do
  let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let value := term.instantiateRev locals
  checkRecordedUniverses c.interface.ambient
    (c.universeParams ++ (← get).universeParams ++ universeParameters c.telescope (expected.getD (.sort .zero))) value
  if let some ty := expected then
    ArtaCore.typed c.interface.ambient c.signature c.telescope value (← c.instantiateArgumentType value ty)
  else
    let _ ← infer c.interface.ambient c.signature c.telescope value
  return value

def Context.prop (c : Context) (e : Expr) : CheckM Bool :=
  proposition c.interface.ambient c.signature c.telescope e

/-- Apply membership to a collection already read in its original telescope. -/
private def membershipIn (c : Context) (collection element : Expr) : CheckM Expr := do
  withEnv c.interface.ambient <| withTelescope c.telescope do
    instantiateMVars (← mkAppM ``Membership.mem #[collection, element])

def resolveFactUsing (reading : FormulaReading) (c : Context) (reference : Reference) : CheckM Expr := do
  let original := c.referenceTelescope.getD c.telescope
  let source := { c with
    telescope := original
    signature := c.referenceSignature.getD c.signature }
  let selected ← match reference with
    | .telescopeFact index => do
      let some d := original.getAt? index | throwError "missing contradiction witness"
      unless !d.isLet && (← reading.isProp source.interface source.signature source.telescope d.type) do throwError "contradiction witness is not a fact"
      pure d.toExpr
    | .label name => do
      let some d := original.findFromUserName? name | throwError "unknown fact {name}"
      if d.isLet then throwError "reference names a definition: {name}"
      unless ← reading.isProp source.interface source.signature source.telescope d.type do throwError "reference names data: {name}"
      pure d.toExpr
    | .this => do
      let mut last : Option Expr := none
      for d in original do
        if !d.isLet && !c.equationFacts.contains d.fvarId && (← reading.isProp source.interface source.signature source.telescope d.type) then last := some d.toExpr
      match last with
      | some e => pure e
      | none => throwError "this has no preceding fact"
    | .formula text => do
      let some fact ← withStatedSource text do
        let tree ← parseRaw source.interface source.signature original text (stated := true)
        readQuotedFact? source.interface source.signature original tree (some text)
        | throwError "no fact has the quoted formula"
      pure fact.toExpr
  unless c.telescope.contains selected.fvarId! do
    throwError "reference absent after restriction: {selected}"
  return selected

def Context.readWrittenUsing (c : Context) (reading : FormulaReading) (value : Written)
    (expected : Option Expr := none) (formulaRoot : Option Bool := none) : CheckM Expr := do
  let checkExpected (e : Expr) : CheckM Expr := do
    if let some ty := expected then
      match reading with
      | .checked => ArtaCore.typed c.interface.ambient c.signature c.telescope e ty
      | .provisional => withReadingContext c.interface c.telescope do
        unless ← isDefEq (← inferType e) ty do throwError "written term does not have its expected type"
    return e
  let supplied (e : Expr) := match reading with
    | .checked => c.supplied e expected
    | .provisional => checkExpected (e.instantiateRev c.telescope.getFVars)
  let head := match reading with
    | .checked => some fun n us => c.constant n (some us)
    | .provisional => none
  match value with
  | .goalBinderDomain | .doubleNegatedGoal | .currentGoal | .namedWitness .. =>
    throwError "this reading needs its current proof goal"
  | .contradictionGoal => throwError "a contradiction ending needs its current proof goal"
  | .factType name =>
    let some fact := c.telescope.findFromUserName? name | throwError "missing pointwise source {name}"
    unless !fact.isLet && (← reading.isProp c.interface c.signature c.telescope fact.type) do throwError "pointwise source must be a fact"
    supplied (fact.type.abstract c.telescope.getFVars)
  | .pointwiseProperty fn index fact property =>
    let source : NativeOracle.PointwiseSource := {index, fact, property}
    withStatedSource source.formula do
      let some d := c.telescope.findFromUserName? fn | throwError "missing pointwise function {fn}"
      let .forallE _ indexType _ _ := d.type.consumeMData | throwError "pointwise choice needs a function"
      withEnv c.interface.ambient <| withTelescope c.telescope do
        let body ← match Parser.runParserCategory c.interface.ambient `term property with
          | .ok s => pure s | .error e => throwError "pointwise property: {e}"
        checkReadingPhase do
          NativeReading.checkKinds c.interface body
          NativeReading.checkTermNames c.interface c.signature c.telescope (({} : NameSet).insert index) true body
        let body ← (NativeReading.restrictIdentifiers c.interface c.signature body).run' {}
        let type ← Term.exprToSyntax indexType
        let formula ← `(∀ $(mkIdent index):ident : $type, $(⟨body⟩):term)
        reading.statedSyntax c.interface c.signature c.telescope formula expected source.formula
          (pointwise := some source)
  | .inductionSubject .. | .inductionEquation | .pointwiseRange .. | .statedCases ..
  | .refusedSubject .. | .authoredClaim .. | .bareEnding .. => throwError "unresolved surface claim"
  | .typedDefinition type value =>
    let annotation ← reading.stated c.interface c.signature c.telescope type none c.referenceTelescope
    let term ← reading.stated c.interface c.signature c.telescope value (some annotation) c.referenceTelescope (formulaRoot := some false)
    checkExpected term
  | .text source =>
    reading.stated c.interface c.signature c.telescope source expected c.referenceTelescope formulaRoot
  | .supplied term => supplied term
  | .operationResult functionText operand =>
    let selected ← operand.mapM (fun ref => Expr.fvarId! <$> resolveFactUsing reading c ref)
    let e ← Surface.operationResult c.interface c.signature c.telescope c.equationFacts functionText reading selected
    checkExpected e
  | .binderMembership binder source =>
    let some element := c.telescope.findFromUserName? binder | throwError "membership binder is absent"
    let outer := c.telescope.pop
    if outer.contains element.fvarId then throwError "membership does not follow its binder"
    let collection ← reading.stated c.interface c.signature outer source (formulaRoot := some false)
    let member ← membershipIn c collection element.toExpr
    checkExpected member
  | .carrier source => do
    let sortLevel ← mkFreshLevelMVar
    let domain ← reading.stated c.interface c.signature c.telescope source
      (some (.sort sortLevel)) c.referenceTelescope
    checkExpected domain
  | .chain previous suffix =>
    let e ← Surface.readChain c.interface c.signature c.telescope c.equationFacts previous suffix reading
    checkExpected e
  | .chainFormula links =>
    let e ← Surface.readChainFormula c.interface c.signature c.telescope c.equationFacts links head (reading := reading)
    checkExpected e
  | .chainEntry links index =>
    let e ← Surface.readChainEntry c.interface c.signature c.telescope c.equationFacts links index (reading := reading)
    checkExpected e
  | .displayedFormula first =>
    let e ← Surface.readDisplayed c.interface c.signature c.telescope first reading
    checkExpected e
  | .displayedChain first later entry =>
    let links := #[first.spelling] ++ later
    let e ← match entry with
      | some index => Surface.readChainEntry c.interface c.signature c.telescope c.equationFacts links index first reading
      | none => Surface.readChainFormula c.interface c.signature c.telescope c.equationFacts links head first reading
    checkExpected e

/-- The source copy retains precisely the names that the stated syntax binds.
Computed expressions can contribute structure, but introduce no names. -/
def Context.writtenSource (c : Context) (text : Written) (formula : Expr)
    (expected : Option Expr := some (.sort .zero)) : CheckM Expr := do
  let formula ← instantiateMVars formula
  let text := match text with | .authoredClaim inner => inner | other => other
  let .text source := text | return anonymousBinders formula
  unless (formula.find? (·.isLambda)).isSome do return anonymousBinders formula
  -- Use the same kernel environments as the reading whose syntax we inspect.
  let environments := (← get).environments
  let tree := (NativeReading.parseRaw c.interface c.signature c.telescope source c.referenceTelescope true).run' {environments}
  NativeReading.writtenBinderSource c.interface c.telescope tree formula expected

def Context.formulaSource (c : Context) (text : Written) (formula : Expr) : CheckM GoalSource := do
  unless NativeReading.hasWitnessBinder (← instantiateMVars formula) do return .inherited none
  return .inherited (some (← c.writtenSource text formula))

/-- A multipart bridge inherits its verified part names. An induction bridge
can retain the old goal as a suffix. An author's sufficiency states a new goal. -/
def Context.sufficesSource (c : Context) (text : Written) (formula goal : Expr) : CheckM GoalSource := do
  if let some names := c.partBinders then
    return .inherited (some (← IO.ofExcept (withWrittenBinderNames formula names)))
  if text matches .supplied _ then return (c.goalSource.withPrefix? goal formula).getD (.inherited none)
  c.formulaSource text formula

def Context.readWritten (c : Context) (value : Written) (expected : Option Expr := none)
    (formulaRoot : Option Bool := none) : CheckM Expr :=
  c.readWrittenUsing .checked value expected formulaRoot

/-- Core binder domains are read without an expected type, then checked at a sort.
The surface layer supplies a computed carrier for membership binders. -/
def Context.readTypeUsing (c : Context) (reading : FormulaReading) (text : Written) : CheckM Expr := do
  let e ← c.readWrittenUsing reading text
  let ty ← reading.infer c.interface c.signature c.telescope e
  if reading == .provisional then
    unless (← withReadingContext c.interface c.telescope (Meta.whnf ty)).isSort do
      throwError "binder domain is not a type"
    return e
  let env ← kernelEnv c.interface.ambient c.signature
  modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
  let reduced ← match Kernel.whnf env c.telescope ty with
    | .ok e => pure e
    | .error error => Arta.throwKernelError error
  unless reduced.isSort do throwError "binder domain is not a type"
  return e

def Context.readType (c : Context) (text : Written) : CheckM Expr :=
  c.readTypeUsing .checked text

def addVariable (ctx : Telescope) (name : Name) (ty : Expr) : CheckM (Telescope × Expr) := do
  let id ← mkFreshFVarId
  return (ctx.mkLocalDecl id name ty, .fvar id)

def addDefinition (ctx : Telescope) (name : Name) (ty value : Expr) : CheckM (Telescope × Expr) := do
  let id ← mkFreshFVarId
  return (ctx.mkLetDecl id name ty value, .fvar id)

def Context.closed (c : Context) (seeds : Signature) : CheckM Signature := do
  if c.producer.isSome then return c.signature
  if let some inputs := (← get).closureInputs then
    modify fun s => {s with closureInputs := some (inputs.push seeds)}
  if let some entry := c.cachedClosures.find? (fun e => sameSignature e.seeds seeds) then
    return entry.scope
  ArtaCore.closed c.interface.ambient seeds

def Context.typed (c : Context) (e ty : Expr) : CheckM Unit :=
  ArtaCore.typed c.interface.ambient c.signature c.telescope e ty

def Context.defeq (c : Context) (a b : Expr) : CheckM Bool :=
  equivalent c.interface.ambient c.signature c.telescope a b

/-- The host records reducibility on the imported environment. The unfolding
predicate permits only definitions of the signature, even in that environment. -/
def Context.withReducibleFormulas {α : Type} (c : Context) (action : MetaM α) : CheckM α :=
  withReadingContext c.interface c.telescope <| liftM (m := MetaM) <|
    withReducible <| withCanUnfoldPred (fun cfg info => do
      if !c.signature.contains info.name || cfg.transparency == .none then return false
      canUnfoldDefault { cfg with transparency := .reducible } info) <|
    withoutModifyingState action

def Context.whnf (c : Context) (e : Expr) : CheckM Expr := do
  let _ ← infer c.interface.ambient c.signature c.telescope e
  let env ← kernelEnv c.interface.ambient c.signature
  modify fun st => { st with kernelCalls := st.kernelCalls + 1 }
  match Kernel.whnf env c.telescope e with
  | .ok out =>
    ensureScoped c.signature c.telescope out
    pure out
  | .error ex => Arta.throwKernelError ex

def Context.whnfUsing (c : Context) (reading : FormulaReading) (e : Expr) : CheckM Expr :=
  match reading with
  | .checked => c.whnf e
  | .provisional => withReadingContext c.interface c.telescope do Meta.whnf (← instantiateMVars e)

def resolveFact (c : Context) (reference : Reference) : CheckM Expr :=
  resolveFactUsing .checked c reference

/-- The semantic goal and its source reach Take together. Reducing the former
cannot replace the latter with binders from a library definition. -/
structure WrittenGoal where
  private mk ::
  private formula : Expr
  private source : Option Expr

def GoalSource.bindGoal (origin : GoalSource) (goal : Expr) : MetaM WrittenGoal := do
  let formula ← instantiateMVars goal
  return ⟨formula, ← origin.source? formula⟩

private def WrittenGoal.predicate? (goal : WrittenGoal) : Option Expr :=
  goal.source.bind fun e =>
    let e := e.consumeMData
    if e.isAppOfArity ``Exists 2 || e.isAppOfArity `ExistsUnique 2 then
      some e.appArg!.consumeMData
    else none

def WrittenGoal.afterWitness (goal : WrittenGoal) (witness : Expr) : GoalSource :=
  let property := goal.predicate?.bind fun p =>
    if p.isLambda then some (p.bindingBody!.instantiate1 witness) else none
  -- Unfolding ∃! introduces a conjunction. Only the first field is the
  -- author's predicate at this witness.
  if goal.source.any (·.consumeMData.isAppOfArity `ExistsUnique 2) then .fields #[property, none]
  else .inherited property

/-- Only the exposed existential, with a lambda predicate, supplies the witness
type and obligation. The binder name comes from the source before reduction. -/
def Context.readTakeUsing (c : Context) (reading : FormulaReading) (goal : WrittenGoal) (text : Written) :
    CheckM (Expr × Expr × Expr × GoalSource) := do
  let value ← match text with
    | .namedWitness binder value => do
      let some (.lam name ..) := goal.predicate?
        | throwError "Take has no visible existential binder here; write `Take a`"
      if name.isAnonymous then
        throwError "Take has no visible existential binder here; write `Take a`"
      unless binder == name do
        let hint := if c.suggestPartWitness then s!"; write `Take {name} = {value}`" else ""
        throwError "Take names {binder}, but the existential binder is {name}{hint}"
      pure (Written.text value)
    | witness => pure witness
  let target ← c.whnfUsing reading goal.formula
  unless target.isAppOfArity ``Exists 2 do throwError "Take requires an existential"
  let domain := target.getAppArgs[0]!
  let predicate := target.appArg!.consumeMData
  unless predicate.isLambda do throwError "Take requires the exposed existential predicate to be a lambda"
  let witness ← c.readWrittenUsing reading value (some domain) (formulaRoot := some false)
  let source ← c.writtenSource value witness (some domain)
  return (domain, predicate, witness, goal.afterWitness source)

/-- The obligation of a choice binds the name in `Choose` around the
property the author stated. Membership and pointwise notation add structure. -/
structure ChoiceReading where
  telescope : Telescope
  element : Expr
  property : Expr
  writtenPredicate : Expr

def ChoiceReading.goalSource (choice : ChoiceReading) (goal : Expr) : GoalSource :=
  .inherited (some (mkApp2 goal.getAppFn choice.writtenPredicate.bindingDomain! choice.writtenPredicate))

/-- The domain, witness and property of Choose share one reading of the written range.
For a pointwise choice that reading takes place under the index binder. -/
def Context.readChoiceUsing (c : Context) (reading : FormulaReading) (binder : Name) (type formula : Written) :
    CheckM ChoiceReading := do
  let introduce (domain writtenDomain : Expr) (condition : Context → Expr → CheckM (Expr × Expr)) := do
    let (telescope, element) ← addVariable c.telescope binder domain
    let inside := {c with telescope, referenceTelescope := some telescope}
    let (property, written) ← condition inside element
    let writtenPredicate := Expr.lam binder writtenDomain (written.abstract #[element]) .default
    return {telescope, element, property, writtenPredicate : ChoiceReading}
  let readProperty (inside : Context) (text : Written) : CheckM (Expr × Expr) := do
    let property ← inside.readWrittenUsing reading text (some (.sort .zero))
    return (property, ← inside.writtenSource text property)
  match type, formula with
  | .pointwiseRange asCollection source, .pointwiseProperty fn index fact property =>
    unless fn == binder do throwError "pointwise property names a different witness"
    let premise ← resolveFactUsing reading c (.label fact)
    let .forallE _ indexType _ _ ← c.whnfUsing reading (c.telescope.get! premise.fvarId!).type
      | throwError "pointwise choice must cite a universal fact"
    let (indexed, k) ← addVariable c.telescope index indexType
    let before := {c with telescope := indexed, referenceTelescope := some indexed}
    let range ← before.readWrittenUsing reading (.text source)
    let rangeType ← reading.infer c.interface c.signature indexed range
    let isType := (← before.whnfUsing reading rangeType).isSort
    unless isType || (asCollection && rangeType.isAppOfArity `Set 1) do
      throwError "pointwise choice needs a type or a set"
    let domain := indexed.mkForall #[k] (if isType then range else rangeType.appArg!) false
    let sourceRange ← if isType then before.writtenSource (.text source) range none else pure (anonymousBinders rangeType.appArg!)
    let sourceDomain := Expr.forallE index (anonymousBinders indexType) (sourceRange.abstract #[k]) .default
    if isType then
      return ← introduce domain sourceDomain fun inside _ => do
        let condition ← inside.readWrittenUsing reading formula (some (.sort .zero))
        unless NativeReading.hasWitnessBinder condition do return (condition, anonymousBinders condition)
        let (ctx, i) ← addVariable inside.telescope index indexType
        let underIndex := {inside with telescope := ctx, referenceTelescope := some ctx}
        let body ← underIndex.writtenSource (.text property) (condition.bindingBody!.instantiate1 i)
        return (condition, ctx.mkForall #[i] body false)
    introduce domain sourceDomain fun inside f => do
      let (telescope, i) ← addVariable inside.telescope index indexType
      let underIndex := {inside with telescope, referenceTelescope := some telescope}
      let membership ← membershipIn underIndex (range.replaceFVar k i) (mkApp f i)
      let (condition, written) ← readProperty underIndex (.text property)
      let wrap := fun member p => telescope.mkForall #[i] (mkAnd member p) false
      return (wrap membership condition, wrap (anonymousBinders membership) written)
  | .carrier source, .text _ =>
    let collection ← c.readWrittenUsing reading (.text source)
    let collectionType ← reading.infer c.interface c.signature c.telescope collection
    if (← c.whnfUsing reading collectionType).isSort then
      return ← introduce collection (← c.writtenSource (.text source) collection none) fun inside _ => readProperty inside formula
    unless collectionType.isAppOfArity `Set 1 do
      throwError MessageData.tagged unsupportedTag m!"pilot contextual reader: `Choose {binder} ∈ {source}` \
        ranges over a type or a set `Set α`; the pilot reads no other collection"
    introduce collectionType.appArg! (anonymousBinders collectionType.appArg!) fun inside element => do
      let membership ← membershipIn inside collection element
      let (property, written) ← readProperty inside formula
      return (mkAnd membership property, mkAnd (anonymousBinders membership) written)
  | _, _ =>
    let domain ← c.readTypeUsing reading type
    introduce domain (← c.writtenSource type domain none) fun inside _ => readProperty inside formula

def Context.readChoice (c : Context) (binder : Name) (type formula : Written) : CheckM ChoiceReading :=
  c.readChoiceUsing .checked binder type formula

def recorded (c : Context) (goal : Expr) (producerName : Name := .anonymous) (premises : Array Expr := #[])
    (productionContext : Option Telescope := none) : CheckM Expr := do
  if let some produce := c.producer then
    let e ← produce producerName (productionContext.getD c.telescope) premises goal
    let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
    modify fun st => { st with
      generatedLeaves := st.generatedLeaves.push (c.path, e.abstract locals)
      generatedNames := st.generatedNames.push (c.path, producerName) }
    return e
  let hits := c.leaves.filter (·.path == c.path)
  unless hits.size == 1 do throwError "expected exactly one leaf at {c.path}"
  if (← get).usedLeaves.contains c.path then throwError "leaf used twice at {c.path}"
  modify fun st => { st with usedLeaves := st.usedLeaves.push c.path }
  let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let value := hits[0]!.term.instantiateRev locals
  checkRecordedUniverses c.interface.ambient
    (c.universeParams ++ (← get).universeParams ++ universeParameters c.telescope goal) value
  modify fun state => {state with leafInputs := state.leafInputs.push {
    path := c.path, rule := "record", signature := c.signature,
    telescope := c.telescope, goal, value }}
  return value

def result (c : Context) (goal e : Expr) (theory : Signature := {}) : CheckM Result := do
  let e ← instantiateMVars e
  let goal ← instantiateMVars goal
  checkRecordedUniverses c.interface.ambient
    (c.universeParams ++ (← get).universeParams ++ universeParameters c.telescope goal) e
  ArtaCore.typed c.interface.ambient c.signature c.telescope e goal
  return { term := e, theory }

/-- Citation occurrence never normalizes or follows the values of definitions. -/
def occurrences (c : Context) (e : Expr) : CheckM (FVarIdSet × Signature) := do
  let mut facts : FVarIdSet := {}
  for id in freeVars e do
    if let some d := c.telescope.find? id then
      if !d.isLet && (← c.prop d.type) then facts := facts.insert id
  return (facts, (constants e).foldl (fun ns n =>
    if c.interface.results.contains n then ns.insert n else ns) {})

/-- Resolve written citations once. Bracketed results already have constant
identities and never pass through local name resolution. -/
structure RequiredOccurrences where
  facts : Array FVarId := #[]
  definitions : FVarIdSet := {}
  globals : Signature := {}

def requireOccurrences (c : Context) (e : Expr) (required : RequiredOccurrences) (hence : Bool) : CheckM Unit := do
  let (usedFacts, _) ← occurrences c e
  let usedLocals := freeVars e
  let usedConstants := constants e
  for id in required.facts do
    unless usedFacts.contains id do throwError "cited fact does not occur: {id.name}"
  for id in required.definitions do
    unless usedLocals.contains id ||
        c.equationMarks.any (fun (fact, owner) => owner == id && usedFacts.contains fact) do
      throwError "cited definition does not occur: {(c.telescope.get! id).userName}"
  for n in required.globals do
    unless usedConstants.contains n do
      let equationUsed := c.interface.equations.any
        (fun (owner, equations) => owner == n && equations.any usedConstants.contains)
      unless equationUsed && !(← c.prop (← getConstInfo n).type) do
        throwError "cited result or definition does not occur: {n}"
  if hence && usedFacts.isEmpty then throwError "hence has no fact occurrence"

/-- Reasons assert use; only J-Closer restricts the telescope or signature. -/
def resolveCitations (c : Context) (r : Reason) : CheckM RequiredOccurrences := do
  let mut required : RequiredOccurrences := {}
  if let .only refs := r.facts then
    for ref in refs do
      required := {required with facts := required.facts.push (← resolveFact c ref).fvarId!}
  if let .only names := r.results then
    for n in names do
      if let some d := c.telescope.findFromUserName? n then
        unless d.isLet do throwError "citation is not a current result or definition: {n}"
        required := {required with definitions := required.definitions.insert d.fvarId}
      else
        unless c.signature.contains n do throwError "citation is outside current signature: {n}"
        required := {required with globals := required.globals.insert n}
  return required

/-- Recover the one constructor and its fully instantiated field telescope. -/
def constructorHead (c : Context) (goal : Expr) (propOnly : Bool)
    (reading : FormulaReading := .checked) : CheckM (Expr × Nat) := do
  let target ← c.whnfUsing reading goal
  let .const name levels := target.getAppFn | throwError "goal is not an inductive application"
  let some (.inductInfo info) := c.interface.ambient.toKernelEnv.find? name | throwError "not an inductive"
  unless info.numIndices == 0 && info.ctors.length == 1 do
    throwError "constructor rule requires one constructor and no indices"
  if propOnly && !(← reading.isProp c.interface c.signature c.telescope goal) then throwError "Split requires a proposition"
  unless target.getAppArgs.size == info.numParams do throwError "constructor rule parameter arity differs"
  let ctor := info.ctors.head!
  let some (.ctorInfo ci) := c.interface.ambient.toKernelEnv.find? ctor | throwError "missing constructor"
  let head ← match reading with
    | .checked => c.constant ctor (some levels) false
    | .provisional => pure (Lean.mkConst ctor levels)
  unless head.constLevels! == levels do throwError "constructor universe instance differs from goal"
  return (mkAppN head target.getAppArgs, ci.numFields)

/-- Bracket readings have completed before the witness enters the context.
All derived sets use completed readings and their instantiated universes. -/
private def validateCloserTerms (c : Context) (name : Name) (ds : Array Expr) (goal : Expr)
    (witness : Option Expr := none) : CheckM Result := do
  let some closer := c.interface.closers.find? (·.name == name) | throwError "undeclared closer {name}"
  unless closer.theory.all c.signature.contains do
    throwError "closer theory outside item signature: {name}"
  let goal ← instantiateMVars goal
  let ds ← ds.mapM instantiateMVars
  let mut facts : FVarIdSet := {}
  let mut results : Signature := {}
  for d in ds do
    let (fs, rs) ← occurrences c d
    facts := facts.union fs
    for r in rs do if !c.interface.base.contains r then results := results.insert r
  let ctx ← restrictFacts c.interface.ambient c.signature c.telescope facts goal
  let theory : Signature := closer.theory.foldl (·.insert ·) {}
  let sig ← c.closed (c.interface.base ++ theory ++ results ++ telescopeConstants ctx goal)
  wellFormed c.interface.ambient sig ctx
  let e ← match witness with
    | some e => pure e
    | none => recorded c goal name ds (some ctx)
  let goal ← c.instantiateArgumentType e goal
  let e ← requireUniverseInstance e
  ArtaCore.typed c.interface.ambient sig ctx e goal
  requireOccurrences c e {facts := facts.toList.toArray, globals := results} false
  if c.producer.isNone then
    let carried ← c.closed (c.interface.base ++ results ++ telescopeConstants ctx goal)
    let required := ((constants e) ∩ c.interface.results) \ carried
    modify fun st => {st with leafRequirements := st.leafRequirements.push (c.path, required)}
  ({c with signature := sig, telescope := ctx} : Context).record s!"J-Closer {name}" goal e facts.toList.toArray (citedGlobals := results)
  return {term := e, theory}

/-- Rules share one normalized universe computed from the domain's sort. -/
def Context.domainLevel (c : Context) (type : Expr) : CheckM Level := do
  let sort ← c.whnf (← infer c.interface.ambient c.signature c.telescope type)
  let .sort level := sort | throwError "rule domain is not a type"
  return level.normalize

def computedRuleApp (c : Context) (name : Name) (level : Level)
    (args : Array Expr) : CheckM Expr := do
  let head ← c.constant name (some [level])
  return mkAppN head args


/-- A rule may offer the producer a written argument or an existing witness
at a formal position. The second index counts only explicit binders. -/
private abbrev HeadArgument := Nat → Option Nat → Option (Expr → CheckM Expr)

private def applicationHeadArgument (c : Context) (args : Array Argument) : HeadArgument :=
  fun position explicit => do
    match explicit.bind (args[·]?) with
    | some (.term text) => return fun domain => c.readLeanTerm text (some domain)
    | some (.supplied value) => return fun _ => c.supplied value
    | _ =>
      let leaf ← c.leaves.find? (·.path == (c.child position).path)
      return fun _ => c.supplied leaf.term

private def casesHeadArgument (c : Context) (decl : Eliminator)
    (parameters : Array Written) (targets : Array Name) : HeadArgument :=
  fun position _ => do
    let slot ← decl.positions[position]?
    if let some parameter := parameters[slot]? then
      return fun domain => c.readWritten parameter (some domain) (formulaRoot := some targets.isEmpty)
    let firstTarget := parameters.size + 1 + decl.cases.size
    guard (slot >= firstTarget)
    let target ← targets[slot - firstTarget]?
    let localDecl ← c.telescope.findFromUserName? target
    return fun _ => pure localDecl.toExpr

/-- Only the untrusted producer has a head with unknown levels. A later
argument or target may suggest its instance. Retain only fixed head levels
from the trial, then check every premise anew in source order. -/
private def proposeHead (c : Context) (head : Expr) (goal : Option Expr)
    (argument : HeadArgument) : CheckM Expr := do
  unless head.hasLevelMVar do return head
  let saved ← Term.saveState
  let proposed ← try
    withEnv c.interface.ambient <| withLCtx c.telescope #[] do
      let (vars, infos, conclusion) ← forallMetaTelescope (← inferType head)
      if let some goal := goal then discard <| isDefEq conclusion goal
      let mut explicit := 0
      for i in [:vars.size] do
        unless (← instantiateMVars head).hasLevelMVar do break
        let read := argument i (if infos[i]!.isExplicit then some explicit else none)
        if infos[i]!.isExplicit then explicit := explicit + 1
        let some read := read | continue
        let var := vars[i]!
        let domain ← instantiateMVars (← inferType var)
        -- A written argument may have no reading at a still-unknown domain.
        discard <| observing? (m := TermElabM) do
          let term ← (read domain).run' {}
          unless ← isDefEq (← inferType term) domain <&&> isDefEq var term do
            throwError "argument does not determine this head"
      pure (← instantiateMVars head).constLevels!
  finally saved.restore (restoreInfo := true)
  for (native, fixed) in head.constLevels!.zip proposed do
    unless fixed.hasMVar do
      unless ← isLevelDefEq native fixed do throwError "inconsistent proposed head universe"
  instantiateMVars head

/-- The statement, bridge and equation of S11 use the same value. These
expressions are abstracted over the telescope at their respective core nodes. -/
structure InductionEquality where
  telescope : Telescope
  statement : Expr
  bridge : Expr
  equation : Expr

def inductionEquality (c : Context) (valueName equationName : Name) (value goal : Expr) :
    CheckM InductionEquality := do
  let (withValue, subject) ← addVariable c.telescope valueName (mkConst ``Nat)
  let equation ← withTelescope withValue <| mkEq subject value
  let (withEquation, fact) ← addVariable withValue equationName equation
  let statement := withEquation.mkForall #[subject, fact] goal false
  let bridge ← withTelescope c.telescope <| withLocalDeclD `h statement fun h => do
    let reflexivity ← mkEqRefl value
    mkLambdaFVars #[h] (mkAppN h #[value, reflexivity])
  return {
    telescope := withEquation
    statement := statement.abstract c.telescope.getFVars
    bridge := bridge.abstract c.telescope.getFVars
    equation := equation.abstract withValue.getFVars }

/-- The facts a written claim restates at its recorded universe levels. An
explicit term justification may also be the fact itself. -/
def restatedFacts (telescope : Telescope) (formula : Expr)
    (justification : Justification) (proof : Expr) : TermElabM (Array FVarId) :=
  withLCtx telescope #[] do
    let formula ← instantiateMVars formula
    let direct := match justification, (← instantiateMVars proof).consumeMData with
      | .term _, .fvar id => some id
      | _, _ => none
    let mut found := #[]
    for fact in telescope do
      if !fact.isLet && (sameTerm (← instantiateMVars fact.type) formula || direct == some fact.fvarId) then
        found := found.push fact.fvarId
    return found

mutual
private partial def checkProofTree (c : Context) (p : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let start ← IO.monoNanosNow
  let preceding := (← get).sentences.size
  let c := { c with referenceTelescope := some c.telescope, referenceSignature := some c.signature }
  unless ← c.prop goal do throwError "proof goal is not a proposition"
  let checked ← match p with
    | .have remark r name text j rest => checkHave c remark r name text j rest goal
    | .show r text j => checkShow c r text j goal
    | .suffices r text j rest => checkSuffices c r text j rest goal
    | .let name text rest => checkLet c name text rest goal
    | .suppose name text rest => checkSuppose c name text rest goal
    | .choose r name ty label text j rest => checkChoose c r name ty label text j rest goal
    | .take text rest => checkTake c text rest goal
    | .letDef name text rest => checkLetDef c name text rest goal
    | .split parts => checkSplit c parts goal
    | .cases targets elim parameters side arms => checkCases c targets #[] elim parameters side arms goal
    | .casesFor targets generalized elim parameters side arms => checkCases c targets generalized elim parameters side arms goal
  let elapsed := (← IO.monoNanosNow) - start
  -- Descendants have already recorded their exclusive costs.
  let childCost := ((← get).sentences.extract preceding).foldl (fun total entry => total + entry.2) 0
  modify fun st => { st with sentences := st.sentences.push (c.path, elapsed - childCost) }
  c.record p.ruleName goal checked.term (contradiction := checked.contradiction)
    (inductionSubject := checked.inductionSubject)
  return checked

partial def checkObligation (c : Context) (r : Reason) (j : Justification) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  checkResolvedObligation c r j goal (← resolveCitations c r)

private partial def checkResolvedObligation (c : Context) (r : Reason) (j : Justification) (goal : Expr)
    (citations : RequiredOccurrences) : CheckM Result := do
  let value ← match j with
    | .block p => checkProofTree c p goal
    | _ => checkJustification c j goal
  requireOccurrences c value.term citations r.hence
  let rule := match j with | .block _ => "O-Block" | _ => "O-Just"
  c.record rule goal value.term citations.facts
    (citedDefinitions := citations.definitions) (citedGlobals := citations.globals)
  return value

partial def checkJustification (c : Context) (j : Justification) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  match j with
  | .inductionBridge => throwError "an induction bridge requires its written subject"
  | .term text => result c goal (← c.readLeanTerm text (some goal))
  | .supplied term => result c goal (← c.supplied term (some goal))
  | .contradictionByInspection =>
    unless c.interface.closers.any (·.name == `evident) do throwError "undeclared closer evident"
    let latest ← resolveFact c .this
    let witness ← recorded c goal `evident #[latest]
    let (used, _) ← occurrences c witness
    let premises := c.telescope.foldl (init := #[latest]) fun ds d =>
      if d.fvarId != latest.fvarId! && used.contains d.fvarId then ds.push d.toExpr else ds
    validateCloserTerms c `evident premises goal (some witness)
  | .bridge witness => checkBridge c witness goal
  | .operation functionText operand =>
    let selected ← operand.mapM (fun ref => Expr.fvarId! <$> resolveFact c ref)
    result c goal (← Surface.operation c.interface c.signature c.telescope c.equationFacts functionText goal (some (ruleApp c)) selected)
  | .contradiction partner order latestPath partnerPath =>
    let latest ← resolveFact c .this
    let other ← resolveFact c partner
    result c goal (← Surface.contradiction c.interface c.signature c.telescope latest other order latestPath partnerPath goal
      (some (ruleAppOptions c)))
  | .contradictionList partners negator positive =>
    let facts ← (#[Reference.this] ++ partners).mapM (resolveFact c)
    let term ← Surface.contradictionFromFacts c.interface c.signature c.telescope facts negator positive #[] goal
      (some (ruleAppOptions c))
    requireOccurrences c term {facts := facts.map Expr.fvarId!} false
    result c goal term
  | .closerSupplied name premises => checkCloserTerms c name (← premises.mapM (c.supplied ·)) goal
  | .closer name premises => checkCloser c name premises goal
  | .app head args => checkApplication c head args goal
  | .tuple components => checkTuple c components goal
  | .block _ => throwError "block occurs only at an obligation"

partial def checkBridge (c : Context) (witness : BridgeWitness) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  match witness with
  | .fact reference path =>
    let fact ← resolveFact c reference
    let term ← path.foldlM (fun value right => ruleApp c
      (if right then ``And.right else ``And.left) #[value]) fact
    result c goal term
  | .exists data rest =>
    let target ← c.whnf goal
    unless target.isAppOfArity ``Exists 2 do throwError "bridge: data outside an existential"
    let args := target.getAppArgs
    let value ← c.supplied data (some args[0]!)
    let tail ← checkBridge c rest (mkApp args[1]! value)
    let term ← ruleAppFull c ``Exists.intro #[args[0]!, args[1]!, value, tail.term]
    result c goal term tail.theory
  | .conjunction left right =>
    let target ← c.whnf goal
    unless target.isAppOfArity ``And 2 do throwError "bridge: tuple outside a conjunction"
    let args := target.getAppArgs
    let lhs ← checkBridge c left args[0]!
    let rhs ← checkBridge c right args[1]!
    let term ← ruleAppFull c ``And.intro #[args[0]!, args[1]!, lhs.term, rhs.term]
    result c goal term (lhs.theory ++ rhs.theory)

partial def checkCloser (c : Context) (name : Name) (premises : Array String) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  checkCloserTerms c name (← premises.mapM (c.readLeanTerm ·)) goal

partial def checkCloserTerms (c : Context) (name : Name) (ds : Array Expr) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  validateCloserTerms c name ds goal

partial def checkArgument (c : Context) (a : Argument) (ty : Expr) (component : Bool) : CheckM Result := do
  c.beginJudgment ty
  match a with
  | .term text => result c ty (← c.readLeanTerm text (some ty))
  | .supplied term => result c ty (← c.supplied term (some ty))
  | .hole =>
    let value ← recorded c ty
    let ty ← c.instantiateArgumentType value ty
    if ← c.prop ty then throwError "a hole may supply data only"
    result c ty value
  | .closer n ps =>
    let value ← checkCloser c n ps ty
    unless ← c.prop (← instantiateMVars ty) do throwError "a closer argument must prove a proposition"
    return value
  | .closerSupplied n ps =>
    let value ← checkCloserTerms c n (← ps.mapM (c.supplied ·)) ty
    unless ← c.prop (← instantiateMVars ty) do throwError "a closer argument must prove a proposition"
    return value
  | .justification j =>
    unless component && (← c.prop ty) do throwError "A-Just occurs at proposition tuple fields only"
    checkJustification c j ty

partial def checkApplication (c : Context) (head : Reference) (args : Array Argument) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let f ← match head with
    | .label n =>
      if ((c.referenceTelescope.getD c.telescope).findFromUserName? n).isSome then resolveFact c head
      else
        unless c.signature.contains n && c.interface.results.contains n do throwError "not a result: {n}"
        if c.interface.eliminators.any (·.name == n) then throwError "eliminator in J-App"
        proposeHead c (← c.constant n) (some goal) (applicationHeadArgument c args)
    | _ => resolveFact c head
  let mut e := f
  let mut ty ← withEnv c.interface.ambient <| withTelescope c.telescope <| inferType f
  let mut theory : Signature := {}
  let mut pos := 0
  let mut explicit := 0
  while explicit < args.size do
    let .forallE _ domain body bi ← withEnv c.interface.ambient <| withTelescope c.telescope <| Meta.whnf (← instantiateMVars ty)
      | throwError "too many explicit arguments"
    let ac := c.child pos
    let value ← if bi.isExplicit then
        checkArgument ac args[explicit]! domain false
      else do
        let term ← recorded ac domain
        result ac (← ac.instantiateArgumentType term domain) term
    e := mkApp e value.term
    ty := body.instantiate1 value.term
    theory := theory ++ value.theory
    if bi.isExplicit then explicit := explicit + 1
    pos := pos + 1
  -- Recorded trailing implicits are consumed even when the conclusion already
  -- matches; no recorded argument can silently disappear.
  while c.leaves.any (·.path == (c.child pos).path) ||
      !(← withEnv c.interface.ambient <| withTelescope c.telescope <| isDefEq ty goal) do
    let .forallE _ domain body bi ← withEnv c.interface.ambient <| withTelescope c.telescope <| Meta.whnf (← instantiateMVars ty)
      | throwError "application does not prove goal"
    if bi.isExplicit then throwError "missing explicit argument"
    let value ← recorded (c.child pos) domain
    let _ ← result (c.child pos) (← c.instantiateArgumentType value domain) value
    e := mkApp e value
    ty := body.instantiate1 value
    pos := pos + 1
  result c goal e theory

partial def checkTuple (c : Context) (parts : Array Argument) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let (head, count) ← constructorHead c goal false
  unless parts.size == count do throwError "wrong number of tuple fields"
  let mut e := head
  let mut ty ← infer c.interface.ambient c.signature c.telescope head
  let mut theory : Signature := {}
  for idx in [:count] do
    let .forallE _ domain body _ ← c.whnf ty | throwError "missing constructor field"
    -- The grammar's components are `b ::= t | j`; the hole `_` is an argument
    -- of J-App (A-Hole), never a component, so no record supplies a field.
    if let .hole := parts[idx]! then throwError "J-Tuple: a component is a term or a justification, not a hole"
    let value ← checkArgument (c.child idx) parts[idx]! domain true
    e := mkApp e value.term
    ty := body.instantiate1 value.term
    theory := theory ++ value.theory
  result c goal e theory

partial def checkHave (c : Context) (remark : Bool) (r : Reason) (name : Name)
    (text : Written) (j : Justification) (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let (text, authored) := match text with
    | .authoredClaim formula => (formula, true)
    | _ => (text, false)
  let formula ← c.readWritten text (some (.sort .zero))
  unless ← c.prop formula do throwError "Have: the claim is not a proposition"
  let origin ← c.formulaSource text formula
  let first ← checkObligation {c.child 0 with goalSource := origin} r j formula
  let remark ← if authored then
      pure (!(← restatedFacts c.telescope formula j first.term).isEmpty)
    else pure remark
  let (ctx, h) ← addVariable c.telescope name formula
  let bodyContext := { c.child 1 with telescope := ctx }
  let body ← checkProofTree bodyContext rest goal
  unless remark || (freeVars body.term).contains h.fvarId! do throwError "Have: the label of a claim marked arg is unused"
  let continuation := ctx.mkLambda #[h] body.term false
  let e ← ruleAppFull c ``Rule.note #[formula, goal, first.term, continuation]
  result c goal e (first.theory ++ body.theory)

partial def checkShow (c : Context) (r : Reason) (written : Written) (j : Justification)
    (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let (text, bare) := match written with
    | .bareEnding ref formula => (formula, some ref)
    | other => (other, none)
  if text matches .authoredClaim .contradictionGoal then
    let obligation := c.child 0
    let cited ← resolveCitations obligation r
    let latest ← resolveFact obligation .this
    unless cited.facts[0]? == some latest.fvarId! do throwError "missing latest contradiction fact"
    let selection ← withEnv c.interface.ambient <| Surface.selectContradiction c.telescope cited.facts
    if selection matches .inspection then
      unless c.interface.closers.any (·.name == `evident) do throwError "no fact has the quoted formula"
    let witness ← ofExcept <| Surface.contradictionWitness c.telescope r selection
    let value ← checkResolvedObligation obligation r witness goal cited
    let checked ← result c goal value.term value.theory
    return {checked with contradiction := some selection}
  let (formula, obligation) ← match text, j, c.producer, text.chainSource? with
    | .currentGoal, _, _, _ => pure (goal, c.child 0)
    | .contradictionGoal, .contradiction .., _, _ | .contradictionGoal, .contradictionList .., _, _
    | .contradictionGoal, .contradictionByInspection, _, _ => pure (goal, c.child 0)
    | _, .closerSupplied `trans premises, some produce, some (links, displayed) => do
      let facts ← premises.mapM (c.supplied ·)
      let (formula, some proof) ← Surface.readChainResult c.interface c.signature c.telescope
          links (some fun n us => c.constant n (some us)) displayed facts | throwError "surface: no transitivity proof"
      -- An interface may already produce this leaf (for example with Eq.trans).
      -- When its producer cannot infer the relations from the proofs alone,
      -- use the instances selected by the text. Both go through the same checks.
      let trans := fun name ctx ds expected => do
        if let some value ← observing? (produce name ctx ds expected) then return value
        return proof
      pure (formula, {c.child 0 with producer := some trans})
    | _, _, _, _ => pure (← c.readWritten text (some (.sort .zero)), c.child 0)
  let equivalent ← c.defeq formula goal
  if let some ref := bare then
    unless equivalent && (← c.withReducibleFormulas (isDefEq formula goal)) do
      throwErrorAt ref "Show states a different goal: the bare ending does not state the goal by reducible conversion"
  else unless equivalent do throwError "Show states a different goal"
  let origin ← if text matches .currentGoal | .contradictionGoal then pure c.goalSource else c.formulaSource text formula
  let value ← checkObligation {obligation with goalSource := origin} r j formula
  result c goal value.term value.theory

partial def checkSuffices (c : Context) (r : Reason) (text : Written) (j : Justification)
    (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  if let .inductionSubject source := text then
    let .inductionBridge := j | throwError "missing expression-induction bridge"
    let .let valueName (.carrier "Nat") (.suppose equationName .inductionEquation body) := rest
      | throwError "missing expression-induction binders"
    let value ← c.readWritten (.text source) (some (mkConst ``Nat))
    let equality ← inductionEquality c valueName equationName value goal
    let checked ← checkSuffices c r (.supplied equality.statement) (.supplied equality.bridge)
      (.let valueName (.carrier "Nat") (.suppose equationName (.supplied equality.equation) body)) goal
    return {checked with inductionSubject := some {source, levels := constantUniverseVectors value}}
  let formula ← match text with
    | .doubleNegatedGoal => pure (mkNot (mkNot goal))
    | _ => c.readWritten text (some (.sort .zero))
  unless ← c.prop formula do throwError "Suffices formula is not a proposition"
  let bridge := fun (g : Expr) => Expr.forallE `h formula (g.liftLooseBVars 0 1) .default
  let reduction ← checkObligation {c.child 0 with goalSource := .underBinder c.goalSource} r j (bridge goal)
  let written ← c.sufficesSource text formula goal
  let body ← checkProofTree {c.child 1 with goalSource := written} rest formula
  let e ← ruleAppFull c ``Rule.suffices #[formula, goal, reduction.term, body.term]
  result c goal e (reduction.theory ++ body.theory)

partial def checkBinder (c : Context) (fact : Bool) (name : Name) (text : Written)
    (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let .forallE _ domain body bi ← c.whnf goal | throwError "Let/Suppose requires a binder"
  let stated ← match text with
    | .goalBinderDomain => pure domain
    | _ => if fact then c.readWritten text (some (.sort .zero)) else c.readType text
  unless (← c.prop stated) == fact do throwError "Let/Suppose data/proposition mismatch"
  unless ← c.defeq stated domain do
    throwError "Let/Suppose states a different domain at {c.path}, {name}: stated {stated}, expected {domain}"
  let (ctx, x) ← addVariable c.telescope name stated
  let ctx := ctx.setBinderInfo x.fvarId! bi
  let written ← c.goalSource.afterBinder goal x
  let value ← checkProofTree { c.child 0 with telescope := ctx, goalSource := written } rest (body.instantiate1 x)
  result c goal (ctx.mkLambda #[x] value.term false) value.theory

partial def checkLet (c : Context) (name : Name) (text : Written)
    (rest : Proof) (goal : Expr) : CheckM Result :=
  checkBinder c false name text rest goal

partial def checkSuppose (c : Context) (name : Name) (text : Written)
    (rest : Proof) (goal : Expr) : CheckM Result :=
  checkBinder c true name text rest goal

partial def checkChoose (c : Context) (r : Reason) (name : Name) (type : Written)
    (label : Name) (text : Written) (j : Justification) (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let choice ← c.readChoice name type text
  let ⟨ctx, x, formula, _⟩ := choice
  let ty := (ctx.get! x.fvarId!).type
  ArtaCore.typed c.interface.ambient c.signature ctx formula (.sort .zero)
  let predicate := ctx.mkLambda #[x] formula false
  let level ← c.domainLevel ty
  let existsType ← computedRuleApp c ``Exists level #[ty, predicate]
  let witness ← checkObligation {c.child 0 with goalSource := choice.goalSource existsType} r j existsType
  let (ctx, h) ← addVariable ctx label formula
  let body ← checkProofTree { c.child 1 with telescope := ctx } rest goal
  unless (freeVars body.term).contains x.fvarId! || (freeVars body.term).contains h.fvarId! do
    throwError "Choose binds neither a used witness nor a used fact"
  let continuation := ctx.mkLambda #[x, h] body.term false
  let e ← computedRuleApp c ``Rule.choose level #[ty, predicate, goal, witness.term, continuation]
  result c goal e (witness.theory ++ body.theory)

partial def checkTake (c : Context) (text : Written) (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let written ← c.goalSource.bindGoal goal
  let (domain, predicate, witness, next) ← c.readTakeUsing .checked written text
  let body ← checkProofTree {c.child 0 with goalSource := next} rest (predicate.bindingBody!.instantiate1 witness)
  let level ← c.domainLevel domain
  let e ← computedRuleApp c ``Rule.take level #[domain, predicate, witness, body.term]
  result c goal e body.theory

partial def checkLetDef (c : Context) (name : Name) (text : Written)
    (rest : Proof) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let value ← c.readWritten text (formulaRoot := some false)
  let ty ← infer c.interface.ambient c.signature c.telescope value
  let (definitionCtx, x) ← addDefinition c.telescope name ty value
  let definitionContext := {c with telescope := definitionCtx}
  let level ← c.domainLevel ty
  let equation ← computedRuleApp definitionContext ``Eq level #[ty, x, value]
  let (ctx, h) ← addVariable definitionCtx (name.appendAfter "_def") equation
  let bodyContext := { c.child 0 with telescope := ctx, equationMarks := c.equationMarks.push (h.fvarId!, x.fvarId!) }
  let body ← checkProofTree bodyContext rest goal
  let refl ← computedRuleApp definitionContext ``Eq.refl level #[ty, x]
  let noted ← ruleAppFull definitionContext ``Rule.note
    #[equation, goal, refl, ctx.mkLambda #[h] body.term false]
  result c goal (definitionCtx.mkLambda #[x] noted false) body.theory

partial def splitFields (c : Context) (parts : Array (Name × Proof)) (idx : Nat)
    (constructor ty goal : Expr) : CheckM Result := do
  if idx == parts.size then return ← result c goal constructor
  let .forallE _ domain body _ ← c.whnf ty | throwError "missing Split field"
  unless ← c.prop domain do throwError "Split field is data; use Take"
  let (name, proof) := parts[idx]!
  let written ← c.goalSource.splitField c.interface.ambient goal constructor idx
  let first ← checkProofTree {c.child idx with goalSource := written} proof domain
  let (ctx, h) ← addVariable c.telescope name domain
  let rest ← splitFields { c with telescope := ctx } parts (idx + 1)
    (mkApp constructor h) (body.instantiate1 h) goal
  let e ← ruleAppFull c ``Rule.note #[domain, goal, first.term, ctx.mkLambda #[h] rest.term false]
  result c goal e (first.theory ++ rest.theory)

partial def checkSplit (c : Context) (parts : Array (Name × Proof)) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let (head, count) ← constructorHead c goal true
  unless parts.size == count do throwError "wrong number of Split parts"
  splitFields c parts 0 head
    (← infer c.interface.ambient c.signature c.telescope head) (← c.whnf goal)

partial def checkCases (c : Context) (targetNames generalizedNames : Array Name) (elim : Name) (parameters : Array Written)
    (side : Option (Reason × Justification)) (arms : Array (Name × Array Name × Proof)) (goal : Expr) : CheckM Result := do
  c.beginJudgment goal
  let some decl := c.interface.eliminatorRules.find? (·.name == elim) | throwError "undeclared eliminator"
  unless side.isSome == decl.hasMajor do throwError "Cases side premise presence differs from declaration"
  unless arms.size == decl.cases.size do throwError "wrong number of Cases arms"
  let f ← proposeHead c (← c.constant elim) none (casesHeadArgument c decl parameters targetNames)
  let ftype ← withEnv c.interface.ambient <| withTelescope c.telescope <| inferType f
  withEnv c.interface.ambient <| withTelescope c.telescope <| forallTelescope ftype fun formal conclusionType => do
    let count := parameters.size + 1 + decl.cases.size + targetNames.size + if decl.hasMajor then 1 else 0
    unless formal.size == count && decl.positions.size == count do throwError "invalid eliminator positions"
    let mut positions : Array Nat := Array.replicate count 0
    let mut seen : Array Nat := #[]
    for actual in [:count] do
      let canonical := decl.positions[actual]!
      if canonical >= count || seen.contains canonical then throwError "eliminator positions are not a permutation"
      seen := seen.push canonical
      positions := positions.set! canonical actual
    let canonical := positions.map (fun idx => formal[idx]!)
    let parameterIds := FVarIdSet.ofArray (canonical.extract 0 parameters.size |>.map Expr.fvarId!)
    let allIds := FVarIdSet.ofArray (formal.map Expr.fvarId!)
    let motivePos := positions[parameters.size]!
    let minorStart := parameters.size + 1
    let minorEnd := minorStart + decl.cases.size
    let minorIds := FVarIdSet.ofArray (canonical.extract minorStart minorEnd |>.map Expr.fvarId!)
    let forbidden := FVarIdSet.ofArray (canonical.extract minorEnd count |>.map Expr.fvarId!)
    for idx in [:formal.size] do
      let domain ← formal[idx]!.fvarId!.getType
      let dependencies := freeVars domain
      let canonicalPosition := decl.positions[idx]!
      if canonicalPosition < parameters.size then
        if dependencies.toList.any (fun id => allIds.contains id && !parameterIds.contains id) then
          throwError "eliminator D0: parameter depends on a nonparameter"
      if idx == motivePos || (canonicalPosition >= minorStart && canonicalPosition < minorEnd) then
        if dependencies.toList.any forbidden.contains then
          throwError "eliminator D1: target or side premise occurs in motive or minor"
      if dependencies.toList.any minorIds.contains then
        throwError "eliminator D2: a minor occurs in a later binder type"
    let displayed ← mkLambdaFVars canonical (mkAppN f formal)
    let displayedType ← mkForallFVars canonical conclusionType
    let mut replacements := formal
    for (parameter, index) in parameters.zipIdx do
      let position := positions[index]!
      let domain ← instantiateMVars <| (← formal[position]!.fvarId!.getType).replaceFVars formal replacements
      let term ← c.readWritten parameter (some domain) (formulaRoot := some targetNames.isEmpty)
      replacements := replacements.set! position term
    let specialize := fun e => e.replaceFVars formal replacements
    let motivePosition := positions[parameters.size]!
    let motiveType ← instantiateMVars <| specialize (← formal[motivePosition]!.fvarId!.getType)
    let mut targets : Array Expr := #[]
    let mut targetChecks : Array (Expr × Expr) := #[]
    let mut targetType := motiveType
    for name in targetNames do
      let some d := c.telescope.findFromUserName? name | throwError "unknown Cases target {name}"
      unless !d.isLet && !(← c.prop d.type) do throwError "Cases target is not a variable"
      if targets.contains d.toExpr then throwError "duplicate Cases target"
      let .forallE _ domain body _ ← withEnv c.interface.ambient <| withTelescope c.telescope (whnf targetType)
        | throwError "too many Cases targets"
      unless ← withEnv c.interface.ambient <| withTelescope c.telescope (isDefEq d.type domain) do throwError "Cases target has the wrong type"
      targetChecks := targetChecks.push (d.type, domain)
      targets := targets.push d.toExpr
      targetType := body.instantiate1 d.toExpr
    unless ← withEnv c.interface.ambient <| withTelescope c.telescope (isDefEq targetType (.sort .zero)) do
      throwError "motive is not proposition valued"
    let f ← requireUniverseInstance f
    let motiveType ← instantiateMVars motiveType
    for (actual, expected) in targetChecks do
      unless ← c.defeq actual (← instantiateMVars expected) do throwError "Cases target has the wrong type"
    let _ ← infer c.interface.ambient c.signature c.telescope f
    c.typed (← instantiateMVars displayed) (← instantiateMVars displayedType)
    unless ← c.defeq (← instantiateMVars targetType) (.sort .zero) do
      throwError "motive is not proposition valued"
    let mut generalized : Array Expr := #[]
    if targets.isEmpty && !generalizedNames.isEmpty then throwError "Cases for-list requires targets"
    for name in generalizedNames do
      let some d := c.telescope.findFromUserName? name | throwError "unknown Cases generalized variable {name}"
      unless !d.isLet && !(← c.prop d.type) do throwError "Cases for-list contains a nonvariable"
      if targets.contains d.toExpr then throwError "Cases for-list contains a target"
      generalized := generalized.push d.toExpr
    let mut needed := FVarIdSet.ofArray ((targets ++ generalized).map Expr.fvarId!)
    let mut dependents : Array Expr := #[]
    for d in c.telescope do
      let ds := (freeVars d.type).union (d.value?.map freeVars |>.getD {})
      if !targets.contains d.toExpr && (generalized.contains d.toExpr || ds.toList.any needed.contains) then
        dependents := dependents.push d.toExpr
        needed := needed.insert d.fvarId
    -- R5 is checked before replacing the motive by the computed C₀.
    let (schemaCtx, schemaC) ← addVariable c.telescope `C motiveType
    let mut qContext := { c with telescope := schemaCtx }
    let mut qReplacements := replacements.set! motivePosition schemaC
    let mut schemaTargets : Array Expr := #[]
    for idx in [:targets.size] do
      let pos := positions[parameters.size + 1 + decl.cases.size + idx]!
      let domain ← instantiateMVars <| (← formal[pos]!.fvarId!.getType).replaceFVars formal qReplacements
      let (ctx, z) ← addVariable qContext.telescope `z domain
      qContext := { qContext with telescope := ctx }
      qReplacements := qReplacements.set! pos z
      schemaTargets := schemaTargets.push z
    let genericConclusion ← instantiateMVars <| conclusionType.replaceFVars formal qReplacements
    unless ← qContext.defeq genericConclusion (mkAppN schemaC schemaTargets) do
      throwError "Cases conclusion is not the generic motive"
    if decl.hasMajor then
      let q ← instantiateMVars <| (← formal[positions[count - 1]!]!.fvarId!.getType).replaceFVars formal qReplacements
      if (freeVars q).contains schemaC.fvarId! then throwError "Cases side premise depends on motive"
      qContext.typed q (.sort .zero)
    let generalizedGoal := c.telescope.mkForall dependents goal false
    -- The motive binds the eliminator's declared domains, which may only be
    -- definitionally equal to the target variables' domains in Γ.
    let mut motiveCtx := c.telescope
    let mut motiveTargets : Array Expr := #[]
    let mut motiveDomain := motiveType
    for target in targets do
      let .forallE _ domain body binderInfo ←
          withEnv c.interface.ambient <| withTelescope motiveCtx (whnf motiveDomain)
        | throwError "motive has too few target domains"
      let original := c.telescope.get! target.fvarId!
      let (nextCtx, fresh) ← addVariable motiveCtx original.userName domain
      motiveCtx := nextCtx.setBinderInfo fresh.fvarId! binderInfo
      motiveTargets := motiveTargets.push fresh
      motiveDomain := body.instantiate1 fresh
    let motive := motiveCtx.mkLambda motiveTargets
      (generalizedGoal.replaceFVars targets motiveTargets) false
    c.typed motive motiveType
    replacements := replacements.set! motivePosition motive
    let mut theories : Signature := {}
    let mut armTerms : Array Expr := #[]
    for idx in [:decl.cases.size] do
      let (caseName, binderCount) := decl.cases[idx]!
      let matching := arms.filter (fun arm => arm.1 == caseName)
      unless matching.size == 1 do throwError "Cases arm missing or repeated: {caseName}"
      let (_, names, proof) := matching[0]!
      unless names.size == binderCount do throwError "Cases arm binder count differs"
      -- Check the declared minor with a fresh motive variable before substituting C₀.
      let (schemaCtx, schemaMotive) ← addVariable c.telescope `C motiveType
      let schemaReplacements := replacements.set! motivePosition schemaMotive
      let originalMinorType ← formal[positions[parameters.size + 1 + idx]!]!.fvarId!.getType
      let minorSchema ← instantiateMVars <| originalMinorType.replaceFVars formal schemaReplacements
      let mut sc := { c with telescope := schemaCtx }
      let mut branchCtx := c.telescope
      let mut fields := #[]
      let mut hypotheses := #[]
      let mut schemaTy := minorSchema
      let mut schemaBinders : Array Expr := #[]
      let mut branchBinders : Array Expr := #[]
      for name in names do
        let .forallE _ domain body binderInfo ← sc.whnf schemaTy | throwError "minor has too few binders"
        if decl.scopesHypotheses then
          let (isHypothesis, _) ← withTelescope sc.telescope <|
            inductionHypothesisRole domain schemaMotive schemaBinders targets.size
          if isHypothesis then hypotheses := hypotheses.push name else fields := fields.push name
        let (newSchemaCtx, y) ← addVariable sc.telescope name domain
        let branchDomain := (domain.replaceFVar schemaMotive motive).replaceFVars schemaBinders branchBinders
        let (newBranchCtx, branchY) ← addVariable branchCtx name branchDomain
        sc := { sc with telescope := newSchemaCtx.setBinderInfo y.fvarId! binderInfo }
        branchCtx := newBranchCtx.setBinderInfo branchY.fvarId! binderInfo
        schemaBinders := schemaBinders.push y
        branchBinders := branchBinders.push branchY
        schemaTy := body.instantiate1 y
      let conclusion ← sc.whnf schemaTy
      unless sameTerm conclusion.getAppFn schemaMotive && conclusion.getAppArgs.size == targets.size do
        throwError "minor does not end in the declared motive"
      let taus := conclusion.getAppArgs.map fun e => e.replaceFVars schemaBinders branchBinders
      if taus.any (fun e => (freeVars e).contains schemaMotive.fvarId!) then
        throwError "Cases targets in a minor depend on motive"
      let armContext := c.enterInductionArm branchCtx decl fields hypotheses
      branchCtx := armContext.telescope
      let mut oldDeps : Array Expr := #[]
      let mut newDeps : Array Expr := #[]
      for dep in dependents do
        let d := armContext.telescope.get! dep.fvarId!
        let domain := d.type.replaceFVars (targets ++ oldDeps) (taus ++ newDeps)
        let (newCtx, y) ← match d.value? with
          | some value =>
            addDefinition branchCtx d.userName domain (value.replaceFVars (targets ++ oldDeps) (taus ++ newDeps))
          | none => addVariable branchCtx d.userName domain
        branchCtx := if d.isLet then newCtx else newCtx.setBinderInfo y.fvarId! d.binderInfo
        oldDeps := oldDeps.push dep
        newDeps := newDeps.push y
      let mut branchMarks := c.equationMarks
      for (fact, owner) in c.equationMarks do
        if let some factIndex := oldDeps.findIdx? (· == .fvar fact) then
          let some ownerIndex := oldDeps.findIdx? (· == .fvar owner)
            | throwError "Cases equation copy has no definition copy"
          branchMarks := branchMarks.push (newDeps[factIndex]!.fvarId!, newDeps[ownerIndex]!.fvarId!)
      let branchGoal := goal.replaceFVars (targets ++ oldDeps) (taus ++ newDeps)
      let written := c.goalSource.replaceFVars (targets ++ oldDeps) (taus ++ newDeps)
      let branch ← checkProofTree { armContext.child (idx + 1) with
        telescope := branchCtx, equationMarks := branchMarks, goalSource := written } proof branchGoal
      let term := branchCtx.mkLambda branchBinders (branchCtx.mkLambda newDeps branch.term false) false
      let expected ← instantiateMVars <| originalMinorType.replaceFVars formal replacements
      ArtaCore.typed c.interface.ambient c.signature c.telescope term expected
      armTerms := armTerms.push term
      theories := theories ++ branch.theory
    for idx in [:armTerms.size] do
      replacements := replacements.set! positions[parameters.size + 1 + idx]! armTerms[idx]!
    for idx in [:targets.size] do
      replacements := replacements.set! positions[parameters.size + 1 + armTerms.size + idx]! targets[idx]!
    if decl.hasMajor then
      let some (r, j) := side | throwError "Cases side premise missing"
      let majorPos := positions[count - 1]!
      let obligation ← instantiateMVars <| (← formal[majorPos]!.fvarId!.getType).replaceFVars formal replacements
      let major ← checkObligation {c.child 0 with goalSource := .inherited none} r j obligation
      replacements := replacements.set! majorPos major.term
      theories := theories ++ major.theory
    let applied := mkAppN f replacements
    let pass := dependents.filter fun e => !(c.telescope.get! e.fvarId!).isLet
    let e ← instantiateMVars (mkAppN applied pass)
    result c goal e theories

end

/-- Only the source of a heading's binder names may differ from its kernel goal. -/
def checkProof (c : Context) (input : ProofInput) (goal : Expr) : CheckM Result := do
  checkProofTree (← c.withProofBinders input goal) input.tree goal

/-- Compare closed kernel declarations, abstracting the complete heading telescope.
The comparison is structural, after all nodes and leaf records align. -/
def checkArtifact (c : Context) (p : ProofInput) (statement acceptedType acceptedValue : Expr) : CheckM Result := do
  if c.producer.isSome || c.produceUniverses then throwError "an untrusted production pass cannot accept an artifact"
  let parameters := c.universeParams ++ universeParameters c.telescope statement
  modify fun state => {state with
    readingInstances := some c.readingInstances
    readingCursor := 0
    completedReadings := #[]
    universeParams := parameters
    constantInstances := c.constantInstances
    constantCalls := #[]
    usedLeaves := #[]}
  let binders := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let closedType := c.telescope.mkForall binders statement false
  unless sameTerm closedType acceptedType do throwError "artifact statement differs"
  modify fun state => {state with usedConstantInstances := #[]}
  let checked ← checkProof c p statement
  let closedValue := c.telescope.mkLambda binders checked.term false
  unless sameTerm closedValue acceptedValue do throwError "artifact value differs structurally"
  unless (← get).usedLeaves.size == c.leaves.size do throwError "extra leaf records"
  unless (← get).usedConstantInstances.size == c.constantInstances.size do
    throwError "unused constant universe instance records"
  unless (← get).readingCursor == c.readingInstances.size do
    throwError "unused recorded readings"
  return checked
/-- Freeze producer assignments before crossing the checker boundary. -/
def Context.withUniverseRecords (c : Context) (measurements : HostCache) : CheckM Context := do
  let constantInstances ← measurements.generatedConstantInstances.mapM fun record => do
    let value ← requireUniverseInstance (Lean.mkConst record.name record.levels)
    return {record with levels := value.constLevels!}
  let readingInstances := measurements.completedReadings.map fun reading =>
    {source := reading.source, levels := constantUniverseVectors reading.term : RecordedReading}
  return {c with constantInstances, readingInstances, produceUniverses := false}

/-- Produce records using the original proof text and existing leaf witnesses.
This is untrusted elaboration; its result must still pass a fresh checker. -/
def produceContext {α : Type} (c : Context) (action : Context → CheckM α) : CheckM Context := do
  let (_, measurements) ← (action {c with produceUniverses := true}).run {}
  c.withUniverseRecords measurements

private def verifyProduced (c : Context) (goal : Expr) (action : Context → CheckM Result) : CheckM Result := do
  if c.producer.isSome then throwError "an untrusted production pass cannot accept a derivation"
  let c ← produceContext c action
  let parameters := c.universeParams ++ universeParameters c.telescope goal
  let (checked, measurements) ← (action c).run {
    readingInstances := some c.readingInstances, universeParams := parameters,
    constantInstances := c.constantInstances}
  unless measurements.usedConstantInstances.size == c.constantInstances.size do
    throwError "unused constant universe instance records"
  unless measurements.readingCursor == c.readingInstances.size do throwError "unused recorded readings"
  modify fun state => {measurements with
    environments := state.environments ++ measurements.environments
    readingInstances := state.readingInstances
    readingCursor := state.readingCursor
    universeParams := state.universeParams}
  return checked

/-- Test/producer convenience: an untrusted pass followed by independent checking. -/
def checkProducedProof (c : Context) (proof : ProofInput) (goal : Expr) : CheckM Result :=
  verifyProduced c goal (fun c => checkProof c proof goal)

def checkProducedJustification (c : Context) (justification : Justification) (goal : Expr) : CheckM Result :=
  verifyProduced c goal (fun c => checkJustification c justification goal)

def checkProducedObligation (c : Context) (reason : Reason) (justification : Justification) (goal : Expr) : CheckM Result :=
  verifyProduced c goal (fun c => checkObligation c reason justification goal)

end ArtaCore
