import ArtaReader.Spelling
import ArtaReader.Phrases

/-!
# Recognizing predicates that have a phrase

The prose check consults the same scoped phrase table as the parser, in the context recorded
for each elaborated term. A definition's own constant is checked directly, regardless of its
right-hand side. A phrase wrapper also covers its underlying predicate, but only when its
value is one constant application preserving the phrase's explicit arguments in order.
Native term occurrences and coverage by their visible descendants belong to the reader view;
this module receives their elaborated expressions without classifying source wrappers.
No other definition is unfolded, and matching never uses definitional equality. A candidate
phrase counts only where writing it actually parses and elaborates to the same term at that
site (with its namespace opened, and any colliding non-enclosing namespace hidden); an
unresolvable collision is reported separately as a note rather than an error.
-/

namespace Arta.ProsePhrases

open Lean Elab

/-- Expose a function-valued let at an application's head. `show τ from f` elaborates
as `let this : τ := f; this`; this is zeta reduction, never unfolding a definition or
reducing a lambda application whose body the reader sees separately. -/
private partial def functionHead (expr : Expr) : Expr :=
  match expr.consumeMData with
  | .letE _ _ value body _ => functionHead (body.instantiate1 value)
  | head => head

/-- The actual application, including function-valued lets introduced by elaboration. -/
def application (expr : Expr) : Expr :=
  let expr := expr.consumeMData
  if expr.isApp then mkAppN (functionHead expr.getAppFn) expr.getAppArgs else expr

/-- The definition's lambda parameters and its body, without reducing anything. -/
private partial def lambdaBody (value : Expr) (binders : Array BinderInfo := #[]) :
    Array BinderInfo × Expr :=
  match value.consumeMData with
  | .lam _ _ body binder => lambdaBody body (binders.push binder)
  | body => (binders, body)

/-- A wrapper's body must apply one constant to the phrase's explicit parameters, once each
and in declared order. Additional fixed arguments, such as a measure, are matched exactly.
In particular a compound book definition is never mistaken for a wrapper of a connective. -/
private def wrapperBody? (phrase : Phrases.Phrase) (value : Expr) : Option Expr := do
  let (binders, body) := lambdaBody value
  let .const _ _ := body.getAppFn | none
  let explicit := (binders.toList.zipIdx).filterMap fun (binder, index) =>
    if binder.isExplicit then some (binders.size - index - 1) else none
  let phraseArity := 1 + phrase.parts.toList.countP (fun
    | .hole _ => true
    | .word _ => false)
  guard (explicit.length == phraseArity)
  let applied := body.getAppArgs.toList.filterMap fun argument =>
    match argument.consumeMData with
    | .bvar index => if explicit.contains index then some index else none
    | _ => none
  guard (applied == explicit)
  return body

/-- Bindings for the wrapper's parameters and universe parameters. -/
private structure MatchState where
  arguments : Std.HashMap Nat Expr := {}
  levels : Std.HashMap Name Level := {}

private abbrev MatchM := StateT MatchState Option

/-- Universes are matched structurally too: only the wrapper's named parameters vary. -/
private partial def matchLevel (pattern actual : Level) : MatchM Unit := do
  match pattern, actual with
  | .param name, actual =>
    match (← get).levels[name]? with
    | some previous => guard (previous == actual)
    | none => modify fun state => { state with levels := state.levels.insert name actual }
  | .zero, .zero => pure ()
  | .succ pattern, .succ actual => matchLevel pattern actual
  | .max p q, .max a b | .imax p q, .imax a b =>
    matchLevel p a
    matchLevel q b
  | .mvar p, .mvar a => guard (p == a)
  | _, _ => failure

/-- Match one wrapper value without delta, beta, instance synthesis or unification. The
outer lambda variables are pattern parameters; variables below an inner binder are rigid. -/
private partial def matchBody (pattern actual : Expr) (depth : Nat := 0) : MatchM Unit := do
  match pattern.consumeMData, actual.consumeMData with
  | .bvar index, actual =>
    if index < depth then
      guard (actual == Expr.bvar index)
    else
      let parameter := index - depth
      match (← get).arguments[parameter]? with
      | some previous => guard (previous == actual)
      | none =>
        -- A parameter cannot capture a variable belonging to an inner binder.
        guard (!actual.hasLooseBVars)
        modify fun state => { state with arguments := state.arguments.insert parameter actual }
  | .const patternName patternLevels, .const actualName actualLevels =>
    guard (patternName == actualName && patternLevels.length == actualLevels.length)
    for (p, a) in patternLevels.zip actualLevels do matchLevel p a
  | .sort p, .sort a => matchLevel p a
  | .app pf pa, .app af aa =>
    matchBody pf af depth
    matchBody pa aa depth
  | .lam _ pt pb pi, .lam _ actualType ab ai
  | .forallE _ pt pb pi, .forallE _ actualType ab ai =>
    guard (pi == ai)
    matchBody pt actualType depth
    matchBody pb ab (depth + 1)
  | .letE _ pt pv pb pn, .letE _ actualType av ab an =>
    guard (pn == an)
    matchBody pt actualType depth
    matchBody pv av depth
    matchBody pb ab (depth + 1)
  | .proj ps pi pb, .proj actualStructure ai ab =>
    guard (ps == actualStructure && pi == ai)
    matchBody pb ab depth
  | .fvar p, .fvar a => guard (p == a)
  | .mvar p, .mvar a => guard (p == a)
  | .lit p, .lit a => guard (p == a)
  | _, _ => failure

/-- All phrases the parser could read here, respecting scoped opens and hidden names. -/
private def phrasesInForce (env : Environment) (openDecls : List OpenDecl) :
    Array Phrases.Phrase :=
  (Phrases.firstWordExtension.getState env).toArray.flatMap fun word =>
    Phrases.inForce env openDecls word

/-- The phrases scoped to each namespace the file has not opened, which `open N` would bring
into force. A namespace opened with `hiding` is open: hiding a phrase is
how a text renames it, so a phrase hidden on purpose is not offered again. -/
private def phrasesToOpen (env : Environment) (openDecls : List OpenDecl) :
    Array (Name × Array Phrases.Phrase) :=
  let opened := openDecls.filterMap fun
    | .simple ns _ => some ns
    | .explicit .. => none
  -- Sorted, so that a predicate with phrases in several unopened namespaces always names the
  -- same `open`.
  ((Phrases.phraseExtension.ext.getState env).scopedEntries.map.toList.toArray.filterMap
    fun (ns, phrases) => if opened.contains ns then none else some (ns, phrases.toArray)).qsort
    fun a b => a.1.toString < b.1.toString

/-- The application a phrase writes supplies explicit arguments only. Rebuilding it checks
that its implicit arguments, including instance choices, can actually be recovered. Use the
term elaborator, as phrase expansion does: it postpones a stuck instance until another can
determine its inputs, and supplies trailing implicit binders too. The probe retains no state,
messages or generated info trees. -/
private def phraseApplication? (constant : Name) (arguments : Array (Option Expr))
    (expected : Expr := mkSort .zero) : MetaM (Option Expr) := do
  try
    withoutModifyingState do
      Core.resetMessageLog
      let elaborate : TermElabM Expr := withEnableInfoTree false <| Term.withoutErrToSorry do
        let written ← (arguments.filterMap id).mapM Term.exprToSyntax
        let application := Syntax.mkApp (mkCIdent constant) written
        let result ← Term.elabTerm application (some expected)
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars result
      let rebuilt ← elaborate.run'
      -- A universe metavariable of a standing variable may remain (see `phraseAmong?`); the
      -- caller's comparison decides whether the rebuilt application has the same universes.
      if (← Core.getMessageLog).hasErrors || rebuilt.hasExprMVar then
        return none
      return some rebuilt
  catch error =>
    if error.isRuntime || error.isInterrupt then throw error
    return none

/-- Placeholder text `<_p0> <part₁> …` for parsing `phrase` as a term, and the suffix after
its subject for testing which other phrases in force collide on those words and holes. `_p0`
starts with `_`, which is not a phrase word character (`Phrases.isWordChar`), so `wordFn`
never mistakes a hole placeholder for a word while `term` at `maxPrec` reads it as an ident. -/
private def placeholderStrings (phrase : Phrases.Phrase) : String × String := Id.run do
  let mut idx := 1
  let mut rest : Array String := #[]
  for part in phrase.parts do
    match part with
    | .word w => rest := rest.push w
    | .hole _ =>
      rest := rest.push s!"_p{idx}"
      idx := idx + 1
  let suffix := " ".intercalate rest.toList
  return (s!"_p0 {suffix}", suffix)

/-- Parse `text` as a complete `term` in `{ env, options, currNamespace, openDecls }` and
accept it only when the parser produces the single unambiguous `Phrases.phrase` node for
`phrase.constant`. -/
private def parsePhraseNode? (env : Environment) (options : Options) (currNamespace : Name)
    (openDecls : List OpenDecl) (phrase : Phrases.Phrase) (text : String) : Option Syntax :=
  let context : Parser.ParserModuleContext := { env, options, currNamespace, openDecls }
  let parser := Parser.andthenFn (Parser.categoryParser `term 0).fn
    (Parser.andthenFn Parser.whitespace Parser.eoiFn)
  let state := parser.run (Parser.mkInputContext text "<prose phrase>") context
    (Parser.getTokenTable env) (Parser.mkParserState text)
  if state.hasError then none else
    let stx := state.stxStack.back
    if stx.isOfKind ``Phrases.phrase && stx[1].getKind == phrase.constant &&
        stx[2].isOfKind nullKind then some stx
    else none

/-- Whether `other`'s words and holes also parse `suffix` to the end, colliding with `phrase`. -/
private def collidesOnSuffix (env : Environment) (options : Options) (currNamespace : Name)
    (openDecls : List OpenDecl) (other : Phrases.Phrase) (suffix : String) : Bool :=
  let context : Parser.ParserModuleContext := { env, options, currNamespace, openDecls }
  let parser := Parser.andthenFn (Phrases.partsFn other.parts)
    (Parser.andthenFn Parser.whitespace Parser.eoiFn)
  let state := parser.run (Parser.mkInputContext suffix "<prose phrase suffix>") context
    (Parser.getTokenTable env) (Parser.mkParserState suffix)
  !state.hasError

/-- The short name `id` in `ns` that `open ns hiding id` uses to hide `constant`, if `ns`
declares or exports `constant` under an atomic name (`PhraseTable.inForce`). -/
private def hidingNameIn? (env : Environment) (ns constant : Name) : Option Name :=
  if ns.isPrefixOf constant then
    let relative := constant.replacePrefix ns .anonymous
    if !relative.isAnonymous && relative.isAtomic && env.contains (ns ++ relative) then
      some relative
    else none
  else match constant with
    | .str _ tail =>
      let short := Name.mkSimple tail
      if (getAliases env (ns ++ short) false).contains constant then some short else none
    | _ => none

/-- A non-enclosing namespace `ns` already open in `baseDecls` and short name `id` such that
`open ns hiding id` hides `other` at `currNamespace`. Phrases belonging to an enclosing
namespace cannot be hidden without breaking that namespace's own phrase or running into
`Command.in`'s declaration-only grammar, and unopened namespaces are never opened as a side
effect of hiding. -/
private def hidingFor? (env : Environment) (currNamespace : Name) (baseDecls : List OpenDecl)
    (other : Phrases.Phrase) : Option (Name × Name) := Id.run do
  let scopedEntries := (Phrases.phraseExtension.ext.getState env).scopedEntries.map.toList.toArray.qsort
    fun a b => a.1.toString < b.1.toString
  for (ns, phrases) in scopedEntries do
    if !ns.isAnonymous && ns.isPrefixOf currNamespace && phrases.any (·.key == other.key) then
      return none
  for (ns, phrases) in scopedEntries do
    let isOpen := baseDecls.any fun
      | .simple oNs _ => oNs == ns
      | _ => false
    if !ns.isAnonymous && !ns.isPrefixOf currNamespace && isOpen &&
        phrases.any (·.key == other.key) then
      if let some short := hidingNameIn? env ns other.constant then
        return some (ns, short)
  return none

/-- Group `(ns, id)` hidings by namespace in order of first appearance, for `OpenDecl.simple`. -/
private def groupHidings (pairs : Array (Name × Name)) : Array (Name × List Name) := Id.run do
  let mut order : Array Name := #[]
  let mut byNs : Std.HashMap Name (List Name) := {}
  for (ns, short) in pairs do
    match byNs[ns]? with
    | none =>
      order := order.push ns
      byNs := byNs.insert ns [short]
    | some existing =>
      unless existing.contains short do
        byNs := byNs.insert ns (existing ++ [short])
  return order.map fun ns => (ns, byNs.getD ns [])

/-- Substitute the written argument syntax into a parsed placeholder `Phrases.phrase` node
and elaborate it in `{ currNamespace, openDecls }`. Wrapping each argument in parentheses
keeps it a non-atom node at `maxPrec`, matching how an author parenthesizes compound hole
arguments while leaving `expandPhrase`'s atom filter intact. -/
private def elaborateParsedPhrase? (parsed : Syntax) (arguments : Array (Option Expr))
    (expected : Expr) (currNamespace : Name) (openDecls : List OpenDecl) :
    MetaM (Option Expr) := do
  try
    withoutModifyingState do
      Core.resetMessageLog
      let elaborate : TermElabM Expr :=
        withTheReader Core.Context ({ · with currNamespace, openDecls }) <|
        withEnableInfoTree false <| Term.withoutErrToSorry do
          let written ← (arguments.filterMap id).mapM fun arg => do
            let stx ← Term.exprToSyntax arg
            pure (Unhygienic.run `($(⟨stx⟩))).raw
          let some subject := written[0]? | throwError "missing phrase subject"
          let mut nextIdx := 1
          let mut parts : Array Syntax := #[]
          for part in parsed[3].getArgs do
            if part.isAtom then
              parts := parts.push part
            else
              let some holeArg := written[nextIdx]? | throwError "missing phrase hole"
              parts := parts.push holeArg
              nextIdx := nextIdx + 1
          let filled := Syntax.node .none ``Phrases.phrase
            #[subject, parsed[1], parsed[2], Syntax.node .none nullKind parts]
          let result ← Term.elabTerm filled (some expected)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars result
      let rebuilt ← elaborate.run'
      if (← Core.getMessageLog).hasErrors || rebuilt.hasExprMVar then
        return none
      return some rebuilt
  catch error =>
    if error.isRuntime || error.isInterrupt then throw error
    return none

private inductive SiteCheck where
  | ok (hidings : Array (Name × Name))
  | collision

/-- Check that `phrase` actually parses and elaborates to `expr` (or unfolds to `expr` for a
wrapper `wrapperInfo?`) at the current site once `opens?` is opened and any hideable colliding
phrases are hidden. -/
private def checkPhraseAtSite (expr : Expr) (phrase : Phrases.Phrase)
    (arguments : Array (Option Expr)) (expected : Expr) (wrapperInfo? : Option DefinitionVal)
    (openDecls : List OpenDecl) (opens? : Option Name) : MetaM SiteCheck := do
  let expr := (← instantiateMVars expr).consumeMData
  let env ← getEnv
  let options ← getOptions
  let currNamespace ← getCurrNamespace
  let baseDecls := match opens? with
    | some ns => .simple ns [] :: openDecls
    | none => openDecls
  let (text, suffix) := placeholderStrings phrase
  let (parsed?, hidings, finalDecls) := match parsePhraseNode? env options currNamespace baseDecls phrase text with
    | some stx => (some stx, #[], baseDecls)
    | none => Id.run do
      let active := Phrases.inForce env baseDecls phrase.firstWord
      let mut pairs : Array (Name × Name) := #[]
      for other in active do
        if other.key != phrase.key &&
            collidesOnSuffix env options currNamespace baseDecls other suffix then
          match hidingFor? env currNamespace baseDecls other with
          | some pair => unless pairs.contains pair do pairs := pairs.push pair
          | none => return (none, #[], baseDecls)
      if pairs.isEmpty then return (none, #[], baseDecls)
      let hideDecls := (groupHidings pairs).toList.map fun (ns, ids) => OpenDecl.simple ns ids
      let adjusted := hideDecls ++ baseDecls
      return (parsePhraseNode? env options currNamespace adjusted phrase text, pairs, adjusted)
  let some parsed := parsed? | return .collision
  let some rebuilt ← elaborateParsedPhrase? parsed arguments expected currNamespace finalDecls
    | return .collision
  match wrapperInfo? with
  | none => return if rebuilt == expr then .ok hidings else .collision
  | some info =>
    let .const _ levels := rebuilt.getAppFn | return .collision
    let value := info.value.instantiateLevelParams info.levelParams levels
    let expanded := (mkAppN value rebuilt.getAppArgs).headBeta.consumeMData
    return if expanded == expr then .ok hidings else .collision

private def explicitArguments (expr : Expr) : MetaM (Array (Option Expr)) := do
  let mut type ← Meta.inferType expr.getAppFn
  let mut arguments := #[]
  for argument in expr.getAppArgs do
    let .forallE _ _ body binder ← Meta.whnf type
      | return #[]
    arguments := arguments.push (if binder.isExplicit then some argument else none)
    type := body.instantiate1 argument
  return arguments

/-- A wrapper's explicit arguments recovered by its structural match, in declaration order. -/
private def wrapperArguments? (binders : Array BinderInfo) (state : MatchState) :
    Option (Array (Option Expr)) :=
  (binders.toList.zipIdx).toArray.mapM fun (binder, index) =>
    if binder.isExplicit then some <$> state.arguments[binders.size - index - 1]?
    else some none

/-- What a proposition, or a class assumption, is written as when it has a phrase. -/
def phraseSort? (expr : Expr) : MetaM (Option Expr) := do
  let type ← Meta.whnf (← Meta.inferType expr)
  if type.isProp then return some (mkSort .zero)
  -- A class assumption, `RCLike K`, has a phrase too.
  if type.isSort && (← Meta.isClass? expr).isSome then return some type
  return none

/-- A matched candidate phrase before checking whether its words parse at the call site. -/
private structure Candidate where
  phrase : Phrases.Phrase
  arguments : Array (Option Expr)
  expected : Expr
  wrapperInfo? : Option DefinitionVal := none

/-- All phrases among `phrases` that structurally and semantically express `expr`, with the
constant's own phrase ahead of wrapper aliases. Non-propositions, partial applications and
function types have none. -/
private def candidatesAmong (expr : Expr) (phrases : Array Phrases.Phrase) :
    MetaM (Array Candidate) := do
  let expr := (← instantiateMVars expr).consumeMData
  -- Info trees also retain intermediate elaborations, including overapplications whose
  -- implicit function carrier has not been unified yet. Only a reading without expression
  -- metavariables can match the reconstructed phrase application below. A universe
  -- metavariable is no such snapshot: a `Throughout` variable whose universe is left open
  -- (`V` a vector space) keeps one in the `variable` command's terms, since only each
  -- theorem makes it a universe parameter. The reconstruction must
  -- then reproduce that very metavariable, so the comparison still decides.
  if expr.hasExprMVar then return #[]
  let .const constant _ := expr.getAppFn | return #[]
  let some expected ← phraseSort? expr | return #[]
  let env ← getEnv
  let mut found : Array Candidate := #[]
  for phrase in phrases do
    if phrase.constant == constant then
      let arguments ← explicitArguments expr
      if let some rebuilt ← phraseApplication? constant arguments expected then
        if rebuilt == expr then
          found := found.push { phrase, arguments, expected }
  for phrase in phrases do
    let some (.defnInfo info) := env.find? phrase.constant | continue
    -- Cheap head filtering avoids matching every definition for every visible predicate.
    let (binders, body) := lambdaBody info.value
    unless body.getAppFn.isConstOf constant do continue
    let some body := wrapperBody? phrase info.value | continue
    let some (_, state) := (matchBody body expr).run {} | continue
    let some arguments := wrapperArguments? binders state | continue
    let some rebuilt ← phraseApplication? phrase.constant arguments expected | continue
    let .const _ levels := rebuilt.getAppFn | continue
    let value := info.value.instantiateLevelParams info.levelParams levels
    let expanded := (mkAppN value rebuilt.getAppArgs).headBeta.consumeMData
    if expanded == expr then
      found := found.push { phrase, arguments, expected, wrapperInfo? := some info }
  return found

/-- Info-tree contexts retain the local declarations but not the instance cache. Rebuild
that cache as Lean does when introducing those declarations, preserving their order. -/
private def withRecordedInstances {α : Type} (k : MetaM α) : MetaM α := do
  let declarations := (← getLCtx).foldl (fun decls decl => decl :: decls) [] |>.reverse
  Meta.withLocalInstances declarations k

/-- A phrase the text should use for a predicate (or a colliding phrase noted for the engine
list when `collision` is `true`), the namespace to open first if its scope is not open here,
and any `open ns hiding id` clauses needed to clear colliding phrases from other namespaces. -/
structure Applicable where
  phrase : Phrases.Phrase
  opens? : Option Name := none
  hidings : Array (Name × Name) := #[]
  collision : Bool := false

/-- The phrase for this fully applied predicate, if one in force parses and elaborates to it
at this site. Its own constant wins over wrapper aliases. Non-propositions, partial
applications, function types and unresolvable phrase collisions have none. -/
def phraseForExpr? (expr : Expr) (openDecls : List OpenDecl) : MetaM (Option Phrases.Phrase) :=
  withRecordedInstances do
    for candidate in ← candidatesAmong expr (phrasesInForce (← getEnv) openDecls) do
      if let .ok _ ← checkPhraseAtSite expr candidate.phrase candidate.arguments
          candidate.expected candidate.wrapperInfo? openDecls none then
        return some candidate.phrase
    return none

/-- The phrase for this predicate: one in force, else one scoped to a namespace the file has
not opened, with that namespace. -/
def applicablePhrase? (expr : Expr) (openDecls : List OpenDecl) : MetaM (Option Applicable) :=
  withRecordedInstances do
    let env ← getEnv
    let mut firstCollision? : Option Applicable := none
    for candidate in ← candidatesAmong expr (phrasesInForce env openDecls) do
      match ← checkPhraseAtSite expr candidate.phrase candidate.arguments
          candidate.expected candidate.wrapperInfo? openDecls none with
      | .ok hidings => return some { phrase := candidate.phrase, hidings }
      | .collision =>
        if firstCollision?.isNone then
          firstCollision? := some { phrase := candidate.phrase, collision := true }
    -- Most visible names are variables or data: rule them out once, not once per namespace.
    let resolved := (← instantiateMVars expr).consumeMData
    if resolved.hasExprMVar || !resolved.getAppFn.isConst then return firstCollision?
    if (← phraseSort? resolved).isNone then return firstCollision?
    for (ns, phrases) in phrasesToOpen env openDecls do
      for candidate in ← candidatesAmong expr phrases do
        match ← checkPhraseAtSite expr candidate.phrase candidate.arguments
            candidate.expected candidate.wrapperInfo? openDecls (some ns) with
        | .ok hidings => return some { phrase := candidate.phrase, opens? := some ns, hidings }
        | .collision =>
          if firstCollision?.isNone then
            firstCollision? := some { phrase := candidate.phrase, opens? := some ns,
                                      collision := true }
    return firstCollision?

/-- Read the expression with its own elaboration environment and open declarations, rather
than the environment at the end of the command. This preserves local phrase scope. -/
def phraseFor? (term : Spelling.Elaborated) : IO (Option Applicable) :=
  term.ctx.runMetaM term.info.lctx do
    applicablePhrase? term.info.expr term.ctx.openDecls

end Arta.ProsePhrases
