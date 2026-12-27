import ArtaReader.IdentificationProof
import ArtaReader.Definitions
import ArtaReader.Validate
import ArtaReader.SkippedKernel

/-!
# Identifications by defined relations

The definition supplies every obligation. A checked injectivity implication makes its map an
isomorphism onto its image, never an assertion about points outside that image. An adoption
finds exactly one ArtaReader theorem of the defined relation and specializes its clauses.
-/

namespace Arta.Identification

open Lean Meta Elab Command Parser

/-- `arta_identification relation`: mark a ArtaReader property definition whose final explicit
argument is its map. Its clauses must imply that map is injective. The definition's phrase,
ending in `via f`, supplies the term an adoption uses. -/
syntax (name := declareIdentification) "arta_identification " ident : command

/-- Split conjunctions without unfolding the mathematical predicates in their clauses. -/
private partial def clauseProofs (proof : Expr) : MetaM (Array Expr) := do
  let type ← inferType proof
  let type ← whnfD type
  if type.isAppOfArity ``And 2 then
    return (← clauseProofs (← mkAppM ``And.left #[proof])) ++
      (← clauseProofs (← mkAppM ``And.right #[proof]))
  return #[proof]

private def addTheorem (name : Name) (value : Expr) : Term.TermElabM Unit := do
  refuseSkippedKernel
  let value ← Term.levelMVarToParam (← instantiateMVars value)
  let type ← instantiateMVars (← inferType value)
  if value.hasExprMVar || type.hasExprMVar || value.hasFVar || type.hasFVar || value.hasSorry then
    throwError "an identification's generated proof must be closed and fully determined"
  addDecl <| .thmDecl {
    name, type, value
    levelParams := (collectLevelParams (collectLevelParams {} type) value).params.toList }

@[command_elab declareIdentification] def elabDeclareIdentification : CommandElab := fun stx => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload stx[1]
  let env ← getEnv
  unless propertyDefinitions.isTagged env name do
    throwErrorAt stx[1] "an identification relation must be an ArtaReader Definition with an iff clause"
  if (relations.getState env).contains name then
    throwErrorAt stx[1] "this definition is already an identification relation"
  let phrases := Phrases.complementPhrases env (← getScope).openDecls
  let matching := phrases.filter (·.constant == name)
  let #[phrase] := matching
    | throwErrorAt stx[1] "an identification definition must have one phrase in scope"
  unless phrase.parts.size ≥ 3 && phrase.parts[phrase.parts.size - 2]! == .word "via" do
    throwErrorAt stx[1] "an identification definition's phrase ends in `via f`"
  let relation ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescope info.type fun xs result => do
      unless result.isProp do throwError "an identification relation is a proposition"
      let explicit ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
      let some map := explicit.back? | throwError "an identification relation needs a map"
      let .forallE _ source target _ ← whnfR (← inferType map)
        | throwError "the final explicit argument must be a map X → Y"
      if target.hasLooseBVars || !(← Meta.isType source) || !(← Meta.isType target) then
        throwError "an identification needs a nondependent map between types"
      let proposition := mkAppN (mkConst name (info.levelParams.map Level.param)) xs
      withLocalDeclD `identification proposition fun h => do
        let clauses ← clauseProofs h
        let injectivity ← mkAppM ``Function.Injective #[map]
        let some injective ← clauses.findM? fun proof => do
            withDefault <| isDefEq (← inferType proof) injectivity
          | throwError "the definition's clauses do not establish injectivity of its map"
        -- Check the implication before installing any clause or registry entry.
        let injectiveValue ← mkLambdaFVars (xs.push h) injective
        let values ← clauses.mapM (mkLambdaFVars (xs.push h) ·)
        let names := (List.range clauses.size).toArray.map fun i => name ++ Name.mkSimple s!"clause_{i + 1}"
        for clauseName in names do
          if (← getEnv).contains clauseName then throwError "already declared: {clauseName}"
        let injectiveName := name ++ `injective
        if (← getEnv).contains injectiveName then throwError "already declared: {injectiveName}"
        for clauseName in names, value in values do addTheorem clauseName value
        addTheorem injectiveName injectiveValue
        return ({
          name, mapPosition := xs.findIdx (· == map), clauses := names
          injective := injectiveName } : Relation)
  modifyEnv (relations.addEntry · relation)

/-- Index only instances whose written ArtaReader proof has passed correspondence checking.
Ordinary library theorems and imports of relations alone cannot supply an adoption. -/
partial def indexInstances : CommandElab := fun cmd => do
  let env ← getEnv
  if (relations.getState env).isEmpty then return
  let declarations := Theorems.lower env cmd
  if declarations.isEmpty then
    for arg in cmd.getArgs do indexInstances arg
    return
  for declaration in declarations do
    let some name ← DeclarationNames.declarationName? declaration.name | continue
    let some (.thmInfo info) := env.find? name | continue
    let mut conclusion := info.type
    while conclusion.isForall do conclusion := conclusion.bindingBody!
    -- A conclusion headed by no constant, such as one opening with `let`, states no relation.
    let some head := conclusion.getAppFn.constName? | continue
    let some relation := (relations.getState env).find? head | continue
    if (instances.getState (← getEnv)).find? relation.name |>.getD #[] |>.contains name then continue
    unless declaration.block?.isSome && Validate.builtFromRules (.thmInfo info) do
      throwError "an identification instance must have an ArtaReader proof"
    if info.value.hasSorry then throwError "an identification instance cannot contain admissions"
    let (_, failures) ← Validate.validateCommand cmd
    unless failures.isEmpty do
      for failure in failures do logErrorAt failure.ref failure.message
      return
    modifyEnv (instances.addEntry · (relation.name, name))

attribute [identification_index] indexInstances

/-- Read the declared wording as tokens up to its sentence's layout stop (`c.endPos`), keeping the
original source syntax. No part of the phrase is a hard-coded type name or reserved word. -/
def identificationWording : Parser :=
  node `Arta.Identification.identificationWording {
    fn := fun c s => Id.run do
      let mut s := s
      let start := s.pos
      while !c.atEnd s.pos do
        if c.quotDepth > 0 && String.Pos.Raw.get c.inputString s.pos == ')' then
          break
        let next := tokenFn [] c s
        if next.hasError then return next
        if next.pos == s.pos then return s.mkError "expected a declared identification"
        s := next
      if s.pos == start then return s.mkError "expected a declared identification"
      return s }

open PrettyPrinter.Formatter Syntax.MonadTraverser in
@[combinator_formatter identificationWording] def identificationWording.formatter :
    PrettyPrinter.Formatter := do
  let wording ← getCur
  visitArgs do
    for token in wording.getArgs.reverse do
      if token.isIdent then PrettyPrinter.Formatter.ident.formatter else visitAtom .anonymous
      pushLine

open PrettyPrinter.Parenthesizer Syntax.MonadTraverser in
@[combinator_parenthesizer identificationWording] def identificationWording.parenthesizer :
    PrettyPrinter.Parenthesizer := do
  let wording ← getCur
  visitArgs do
    for _ in wording.getArgs do visitToken

attribute [run_parser_attribute_hooks] identificationWording

/-- Whether a registered relation's phrase starts with the words `words` begin with, up to its
first hole: then a failure to read the adoption is in a term, not in the relation's words. -/
private def namesRegisteredWords (env : Environment) (openDecls : List OpenDecl)
    (words : Array String) : Bool :=
  let relations := relations.getState env
  (Phrases.complementPhrases env openDecls).any fun phrase =>
    relations.contains phrase.constant &&
      let leading := (phrase.parts.toList.drop 1).takeWhile (· matches .word _)
      leading.length ≤ words.size && (leading.zip words.toList).all fun
        | (.word w, token) => w == token
        | _ => false

/-- Return ascending split indices `i` in `(0, toks.size)` where `toks[0..i)` already forms a
complete registered identification `<subject> as <relationWords>` in context `c`, used to detect
a second top-level command joined onto the end of raw wording. Checks registered relations, `"as"`,
subject parsing, and leading relation words once up front so long non-matching inputs stay linear. -/
def completeIdentificationSplits (c : ParserContext) (toks : Array (String.Pos.Raw × String)) :
    Array Nat := Id.run do
  let rels := relations.getState c.env
  if rels.isEmpty || toks.size < 3 then return #[]
  let some split := toks.findIdx? (·.2 == "as") | return #[]
  if split == 0 || split + 2 ≥ toks.size then return #[]
  let restWords := (toks.extract (split + 1) toks.size).map Prod.snd
  let mut minLeading := restWords.size + 1
  for phrase in Phrases.complementPhrases c.env c.openDecls do
    if rels.contains phrase.constant then
      let leading := (phrase.parts.toList.drop 1).takeWhile (· matches .word _)
      if leading.length ≤ restWords.size && ((leading.zip restWords.toList).all fun
          | (.word w, token) => w == token
          | _ => false) then
        if leading.length < minLeading then
          minLeading := leading.length
  if minLeading > restWords.size then return #[]
  let pmctx : ParserModuleContext := {
    env := c.env
    options := c.options
    currNamespace := c.currNamespace
    openDecls := c.openDecls }
  let subjectText := " ".intercalate ((toks.extract 0 split).toList.map Prod.snd)
  let subjParser := andthenFn (categoryParser `term 0).fn (andthenFn whitespace eoiFn)
  let subjState := subjParser.run (mkInputContext subjectText "<ident-prefix-subject>") pmctx
    (getTokenTable c.env) (mkParserState subjectText)
  if subjState.hasError then return #[]
  let phraseParser := andthenFn Phrases.phraseBodyFn (andthenFn whitespace eoiFn)
  let mut splits : Array Nat := #[]
  let mut phraseBuf := "is"
  for idx in [0:restWords.size - 1] do
    phraseBuf := phraseBuf ++ " " ++ restWords[idx]!
    let len := idx + 1
    if len ≥ minLeading then
      let phraseText := phraseBuf ++ " via _"
      let phraseState := phraseParser.run (mkInputContext phraseText "<ident-prefix-phrase>") pmctx
        (getTokenTable c.env) (mkParserState phraseText)
      if !phraseState.hasError then
        splits := splits.push (split + 1 + len)
  return splits

/-- `Throughout, we think of X as a <defined term> of Y`: adopt the unique ArtaReader-proved
instance of the defined relation via a specific injective map, scoped to this section,
namespace or file. The definition's equations normalize that map; other clauses are facts. -/
@[command_parser] def adoptIdentification := leading_parser
  Preamble.guardedBookBoundary
    (Standing.throughoutWord >> symbol ", " >> nonReservedSymbol "we" >>
      nonReservedSymbol "think" >> nonReservedSymbol "of")
    (Standing.throughoutWord >> symbol ", " >> nonReservedSymbol "we" >>
      nonReservedSymbol "think" >> nonReservedSymbol "of" >> identificationWording)
    (some completeIdentificationSplits)

/-- The identification relations registered here, each with its phrase if one is in force:
"`M is an ordered submonoid of N via f` (Arta.Almanac.Identifications.orderedSubmonoid)". -/
private def registeredRelations (env : Environment) (openDecls : List OpenDecl) :
    List String :=
  let phrases := Phrases.complementPhrases env openDecls
  let names := ((relations.getState env).toList.map (·.1)).mergeSort
    fun a b => a.toString ≤ b.toString
  names.map fun name =>
    match phrases.find? (·.constant == name) with
    | some phrase => s!"`{phrase.text}` ({name})"
    | none => s!"{name}, whose phrase is not in scope here: open its namespace"

/-- The refusal of an adoption `X as <wording>` whose wording names no identification relation,
with the relations that are registered. -/
private def notARelation (wording : String) : CommandElabM MessageData := do
  let registered := registeredRelations (← getEnv) (← getScope).openDecls
  let head := m!"`{wording}` is not a registered identification relation"
  if registered.isEmpty then
    return m!"{head}, and none is registered here: import the book or chunk that declares one \
      with `arta_identification`"
  return m!"{head}. The registered identification relations are:\
    {String.join (registered.map (s!"\n  " ++ ·))}"

/-- Read the adoption `subjectText as relationWords` as the proposition `subjectText is
relationWords via _`. A wording that no registered relation's phrase begins with is refused as
no relation's (`notARelation`), rather than with the error of the phrase it read furthest. -/
private def parseProposition (subjectText : String) (relationWords : Array String) :
    CommandElabM Syntax := do
  let phraseText := " ".intercalate (["is"] ++ relationWords.toList ++ ["via", "_"])
  let env ← getEnv
  let scope ← getScope
  let context : ParserModuleContext := {
    env, options := scope.opts
    currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let parser := andthenFn (categoryParser `term 0).fn (andthenFn whitespace eoiFn)
  let state := parser.run (mkInputContext subjectText "<identification subject>") context
    (getTokenTable env) (mkParserState subjectText)
  if let some error := state.errorMsg then throwError "{error}"
  let subject := state.stxStack.back
  -- The adoption has already delimited its subject with `as`. Read the defined phrase
  -- directly, so ambiguity cannot backtrack into an ordinary application of `X is …`.
  let parser := andthenFn Phrases.phraseBodyFn (andthenFn whitespace eoiFn)
  let state := parser.run (mkInputContext phraseText "<identification phrase>") context
    (getTokenTable env) (mkParserState phraseText)
  if let some error := state.errorMsg then
    -- A phrase that shares its first words with a registered one fails where they part,
    -- `expected 'submonoid'`; say instead that this wording is no relation's.
    unless namesRegisteredWords env scope.openDecls relationWords do
      throwError (← notARelation (" ".intercalate relationWords.toList))
    throwError "{error}"
  return .node .none ``Phrases.phrase
    #[subject, state.stxStack.get! 0, state.stxStack.get! 1, state.stxStack.get! 2]

/-- Syntactic containment deliberately does not unfold operations or use equations. A proof is
not part of the term a rewrite matches: the simplifier accepts any proof in its place, so what a
proof argument mentions is not a smaller input. -/
private partial def containsTerm (whole part : Expr) : MetaM Bool := do
  let whole := whole.consumeMData.eta
  let part := part.consumeMData.eta
  if whole == part then return true
  if ← isProof whole then return false
  match whole with
  -- A function prefix is not a smaller input: `g` in `g n` does not authorize
  -- replacing `f (g n)` by a fold over fresh calls `f (g i)`.
  | .app .. => whole.getAppArgs.anyM (containsTerm · part)
  | .lam name type body binderInfo | .forallE name type body binderInfo =>
    if ← containsTerm type part then return true
    withLocalDecl name binderInfo type fun x => containsTerm (body.instantiate1 x) part
  | .letE _ type value body _ =>
    return (← containsTerm type part) || (← containsTerm value part) ||
      (← containsTerm (body.instantiate1 value) part)
  | .proj _ _ value => containsTerm value part
  | _ => return false

private def properSubterm (whole part : Expr) : MetaM Bool := do
  if whole.consumeMData.eta == part.consumeMData.eta then return false
  containsTerm whole part

/-- A finite fold's function may be applied to the indices bound on the output side.
The function must occur strictly inside the original input; arbitrary new arguments do not
qualify. This admits `f (∑ i ∈ s, g i)` to `∑ i ∈ s, f (g i)` without admitting `f a`
to an expression still containing `f a`. -/
private def inwardArgument (input argument : Expr) (indices : Array Expr) : MetaM Bool := do
  if ← withReducible <| isDefEq input argument then return false
  let mut argument := argument.consumeMData
  if ← properSubterm input argument then return true
  while argument.isApp && indices.contains argument.appArg! do
    argument := argument.appFn!.consumeMData
    if ← properSubterm input argument then return true
  return false

private def isMap (map term : Expr) : MetaM Bool :=
  withReducible <| isDefEq term map

/-- Expose one computational step that simplification may take. Recheck the map between
steps: fully reducing the result could unfold a reducible map before inspecting its input.
In particular, a projection must not hide an expansive equation behind a stored function. -/
private def exposeNormalizationStep? (term : Expr) : MetaM (Option Expr) := withReducible do
  let beta := term.headBeta
  if beta != term then return some beta
  if let some field ← reduceProj? term.getAppFn then
    return some (mkAppN field term.getAppArgs)
  if let .const name _ := term.getAppFn then
    if let some info ← getProjectionFnInfo? name then
      let args := term.getAppArgs
      if args.size > info.numParams then
        if let some field ← project? args[info.numParams]! info.i then
          return some (mkAppN field (args.extract (info.numParams + 1) args.size))
  reduceRecMatcher? term

/-- Check every occurrence, including maps passed as functions to `List.map`. Other bare
occurrences are refused: their eventual input is not structurally known here. -/
private partial def mapsMoveInward (map input term : Expr)
    (indices : Array Expr := #[]) : MetaM Bool := do
  let term := term.consumeMData
  if ← isMap map term then return false
  if term.isApp then
    if ← isMap map term.appFn! then
      return ← inwardArgument input term.appArg! indices
  if term.isAppOfArity ``List.map 4 then
    if ← isMap map term.getAppArgs[2]! then
      return ← inwardArgument input term.getAppArgs[3]! #[]
  if let some reduced ← exposeNormalizationStep? term then
    if reduced != term then return ← mapsMoveInward map input reduced indices
  match term with
  | .app fn arg =>
    return (← mapsMoveInward map input fn indices) &&
      (← mapsMoveInward map input arg indices)
  | .lam name type body bi | .forallE name type body bi =>
    unless ← mapsMoveInward map input type indices do return false
    withLocalDecl name bi type fun index =>
      mapsMoveInward map input (body.instantiate1 index) (indices.push index)
  | .letE _ type value body _ =>
    unless ← mapsMoveInward map input type indices do return false
    mapsMoveInward map input (body.instantiate1 value) indices
  | .proj _ _ value => mapsMoveInward map input value indices
  | _ => return true

/-- List composition moves the outer element map inside the inner map, keeping its function
and list exactly. It is the higher-order counterpart of an outer `f` application. -/
private def listComposition (map lhs rhs : Expr) : MetaM Bool := do
  unless lhs.isAppOfArity ``List.map 4 && rhs.isAppOfArity ``List.map 4 do return false
  let left := lhs.getAppArgs
  let right := rhs.getAppArgs
  unless ← isMap map left[2]! do return false
  let inner := left[3]!
  unless inner.isAppOfArity ``List.map 4 do return false
  let args := inner.getAppArgs
  unless right[3]! == args[3]! do return false
  withLocalDeclD `index args[0]! fun index => do
    withReducible <| isDefEq (mkApp right[2]! index) (mkApp map (mkApp args[2]! index))

private def movesInward (map lhs rhs : Expr) : MetaM Bool := do
  if lhs.isApp then
    if ← isMap map lhs.appFn! then
      return ← mapsMoveInward map (← whnfR lhs.appArg!) rhs
  return ← listComposition map lhs rhs

/-- Orient only a structural inward move, for clauses and derived laws alike. -/
private def normalizationProof? (map proof : Expr) : MetaM (Option Expr) := do
  forallTelescope (← inferType proof) fun xs type => do
    let some (_, lhs, rhs) := type.eq? | return none
    if ← movesInward map lhs rhs then return some proof
    if ← movesInward map rhs lhs then
      return some (← mkLambdaFVars xs (← mkEqSymm (mkAppN proof xs)))
    return none

/-- Apply the first explicit argument without requiring later universes to be determined.
`mkAppM` rejects the independent index universe of a partially applied finite-sum law. Here
the map determines its source and target first; instance arguments are then synthesized,
while trailing binders and their universes remain available for the generated theorem. -/
private def applyDerivationMap (name : Name) (map : Expr) : MetaM Expr := do
  let mut proof ← mkConstWithFreshMVarLevels name
  let mut type ← inferType proof
  let mut instanceArguments : Array Expr := #[]
  while true do
    let .forallE _ domain body binderInfo ← whnfR type
      | throwError "an identification derivation must take its map as its first explicit argument"
    if binderInfo.isExplicit then
      unless ← isDefEq domain (← inferType map) do
        throwError "the derivation's first explicit argument does not accept this map"
      proof := mkApp proof map
      break
    let argument ← mkFreshExprMVar domain
    if binderInfo.isInstImplicit then
      instanceArguments := instanceArguments.push argument
    proof := mkApp proof argument
    type := body.instantiate1 argument
  for argument in instanceArguments do
    let argument ← instantiateMVars argument
    if let .mvar id := argument then
      let instanceType ← instantiateMVars (← inferType argument)
      id.assign (← synthInstance instanceType)
  return ← instantiateMVars proof

/-- Apply a generic consequence to this map and its clauses. No ambient facts participate. -/
private def derive? (name : Name) (map : Expr) (clauses : Array Expr) : Term.TermElabM (Option Expr) := do
  let saved ← saveState
  try
    let info ← getConstInfo name
    unless info matches .thmInfo _ do throwError "a derivation must be a theorem"
    let mut proof ← applyDerivationMap name map
    -- Only the map and the initial implicit parameters have been supplied.
    let mut type ← inferType proof
    while type.isForall && (← isProp type.bindingDomain!) do
      let needed := type.bindingDomain!
      let some clause ← clauses.findM? fun fact => do
          withReducible <| isDefEq (← inferType fact) needed
        | throwError "the definition does not provide this derivation's premise"
      proof := mkApp proof clause
      type ← inferType proof
    -- An absent typeclass means this consequence is not available for these operations.
    Term.synthesizeSyntheticMVarsNoPostponing
    proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "undetermined derivation"
    return some proof
  catch _ =>
    saved.restore
    return none

private def neededVariables (xs : Array Expr) (value : Expr) : MetaM (Array Expr) := do
  let mut needed := (collectFVars {} value).fvarSet
  for x in xs.reverse do
    if needed.contains x.fvarId! then
      needed := (collectFVars { fvarSet := needed } (← inferType x)).fvarSet
  return xs.filter (fun x => needed.contains x.fvarId!)

/-- Whether two adoptions' statements, each closed over its standing variables, are the same up
to their universe levels, which each adoption names for itself. -/
private def sameStatement (recorded current : Expr) : TermElabM Bool := do
  let levels := (collectLevelParams {} recorded).params.toList
  let fresh ← levels.mapM fun _ => mkFreshLevelMVar
  withoutModifyingState <| withReducible <|
    isDefEq (recorded.instantiateLevelParams levels fresh) current

@[command_elab adoptIdentification] def elabAdoptIdentification : CommandElab := fun stx => do
  let tokens := stx[5].getArgs.map Layout.tokenText
  let some split := tokens.findIdx? (· == "as")
    | throwError "write `Throughout, we think of X as a <defined term> of Y`"
  let subject := " ".intercalate (tokens.extract 0 split).toList
  let relationWords := tokens.extract (split + 1) tokens.size
  let proposition ← parseProposition subject relationWords
  let notRelation ← notARelation (" ".intercalate relationWords.toList)
  let wording := " ".intercalate tokens.toList
  let env ← getEnv
  let scope ← getScope
  runTermElabM fun xs => Term.withoutErrToSorry do
    let query ← Term.elabTerm proposition (some (mkSort .zero))
    let some relation := query.getAppFn.constName?.bind (relations.getState env).find?
      | throwError notRelation
    let candidates := (instances.getState env).find? relation.name |>.getD #[]
    let mut foundInstances : Array (Name × Expr × Expr) := #[]
    for candidate in candidates do
      let saved ← saveState
      try
        let head ← mkConstWithFreshMVarLevels candidate
        let (args, binders, conclusion) ← forallMetaTelescope (← inferType head)
        unless ← isDefEq conclusion query do throwError "different relation instance"
        for arg in args, binder in binders do
          if binder.isInstImplicit && (← instantiateMVars arg).isMVar then
            arg.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType arg)))
        let proof ← instantiateMVars (mkAppN head args)
        let statement ← instantiateMVars query
        if proof.hasExprMVar || statement.hasExprMVar then throwError "undetermined instance"
        foundInstances := foundInstances.push (candidate, proof, statement)
      catch error => Unanswered.rethrow error
      saved.restore
    let (instanceName, proof, statement) ← match foundInstances.toList with
      | [matched] => pure matched
      | [] => throwError "no ArtaReader-proved instance of this identification is in scope"
      | _ => throwError "ambiguous identification: multiple ArtaReader-proved instances match:           {foundInstances.map (·.1)}"
    unless ← isDefEq query statement do throwError "the selected instance does not match the adoption"
    Term.synthesizeSyntheticMVarsNoPostponing
    let map := statement.getAppArgs[relation.mapPosition]!
    let .forallE _ source target _ ← whnfR (← inferType map)
      | throwError "the identification's map is not a nondependent function"
    let variables ← neededVariables xs proof
    let parameters ← variables.mapM fun x => do
      let some i := xs.findIdx? (· == x) | throwError "unavailable standing variable"
      return scope.varUIds[i]!
    let adopted ← Term.levelMVarToParam (← instantiateMVars (← mkLambdaFVars variables statement))
    let earlier := (adoptedInScope.getState env).filter (·.convention == instanceName)
    -- Adopting the same statement twice says nothing new.
    if ← earlier.anyM (fun first => pure (first.parameters == parameters) <&&>
        sameStatement first.statement adopted) then
      return
    -- A variable that a later `variable` of the same name hides can no longer be written, so an
    -- adoption at it says nothing of what can be written now, and the later one needs a fresh one.
    let stillWritable (first : ScopedAdoption) : TermElabM Bool :=
      first.parameters.allM fun parameter => do
        let some i := scope.varUIds.findIdx? (· == parameter) | return false
        let decl ← xs[i]!.fvarId!.getDecl
        return ((← getLCtx).findFromUserName? decl.userName).any (·.fvarId == decl.fvarId)
    if ← earlier.anyM stillWritable then
      throwError "this scope already adopts {instanceName} at another instance, and one theorem \
        gives a scope one adoption: adopt this instance in a section of its own, or state it as \
        a theorem of its own"
    let existing ← withLocalDeclD `x source fun x => do
      match ← coerceSimple? x target with
      | .none => return false
      | .undef => throwError "the identification's coercion could not be determined"
      | .some value =>
        unless ← isDefEq value (mkApp map x) do
          throwError "the existing coercion differs from the proved identification's map"
        return true
    -- An adoption changes no formula's reading, so it installs no coercion: a book declares the
    -- coercion itself, where every reader of its setup sees it, or the adoption is refused.
    unless existing do
      let atom (type : Expr) : MessageData := if type.isApp then m!"({type})" else m!"{type}"
      throwError "there is no coercion from {source} to {target}, and an adoption installs none: \
        it changes no formula's reading. Declare one first in the book's setup:\n\
        instance : Coe {atom source} {atom target} := ⟨{map}⟩"
    let clauses ← clauseProofs proof
    let mut equations := #[]
    for clause in clauses do
      if let some equation ← normalizationProof? map clause then equations := equations.push equation
    let mut laws := derivations.ext.getState env |>.toArray
    for i in [:env.header.moduleNames.size] do
      laws := laws ++ derivations.ext.getModuleEntries env i
    for name in laws do
      if let some derived ← derive? name map clauses then
        -- Derived equations have been proved from the definition; relation facts stay citable.
        if let some equation ← normalizationProof? map derived then
          equations := equations.push equation
    modifyEnv (adoptedInScope.addLocalEntry · {
      convention := instanceName, parameters, statement := adopted })
    for equation in equations do
      let declaration ← mkFreshUserName ((← getCurrNamespace) ++ `identification)
      addTheorem declaration (← mkLambdaFVars variables equation)
      modifyEnv (adoptionEquations.addEntry · {
        convention := instanceName, declaration
        instanceTheorem := instanceName, parameters, wording
        module := env.mainModule })
      modifyEnv (active.addLocalEntry · declaration)

attribute [justification_closer] identificationTactic

end Arta.Identification
