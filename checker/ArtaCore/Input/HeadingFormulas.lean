import ArtaCore.Raw
import ArtaCore.Input.HeadingSyntax
import ArtaCore.Input.SentenceRules
import ArtaReader.Theorems
import ArtaReader.Hygiene
import ArtaReader.ReservedNames

namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

def checkWrittenTree (source : String) (tree : Syntax) : TermElabM Unit := do
  -- Check the spelling before any local lookup. Reasons, quotations and terms all
  -- come from this tree, including names introduced by an induction bridge.
  for node in tree.topDown do
    if node.isIdent && (node.getHeadInfo matches .original ..) then NativeReading.checkUserName node.getId
  if let some issue := (ArtaCli.chainAlignmentProblems (← getEnv) (.ofString source) tree)[0]? then
    match issue with
    | .missingInfix line => throwError "pilot parser: {issue.message} at line {line}"
    | .misalignedLink line => throwError "pilot parser: chain links are not aligned at line {line}"
  -- The spelling rules cover every sentence and its justification (`ArtaReader/Spelling.lean`,
  -- "What is ArtaReader text"; ).
  let prose := tree
  let rows := Arta.Spelling.table.filter (!·.whereProposition)
  if let some refusal := (Arta.Spelling.refusals rows prose)[0]? then
    throwErrorAt refusal.atom "{refusal.row.message}"

/-- V8 sees the spelling the author used. A notation can stand for an entire truth
value, while a truth value inside the expansion of a different formula is unwritten. -/
private def writtenTruth? (term : Expr) : MetaM (Option Name) := do
  let e := term.consumeMData
  if e.isConstOf ``True then return some ``True
  if e.isConstOf ``False then return some ``False
  -- A chapter can use these Mathlib constants only when it imports them.
  let truth := if e.getAppFn.isConstOf `Top.top then some ``True
    else if e.getAppFn.isConstOf `Bot.bot then some ``False else none
  let some carrier := e.getAppArgs[0]? | return none
  if truth.isSome && (← withTransparency .default <| isDefEq carrier (.sort .zero)) then return truth
  return none

/-- Number of arguments, including inferred parameters, up to the second operand. -/
private def hasBothOperands : Expr → Nat → Nat → Bool
  | _, _, 0 => true
  | .forallE _ _ body info, n + 1, needed + 1 =>
    hasBothOperands body n (if info.isExplicit then needed else needed + 1)
  | _, _, _ => false

/-- A written let can return the function at the head of an application, as in
`(show … from @Exists p) pred`. Keep the arguments supplied to that function. -/
private def expandWrittenLet? (e : Expr) : Option Expr := do
  let fn := e.getAppFn.consumeMData
  if let .letE _ _ value body _ := fn then
    return mkAppN (body.instantiate1 value) e.getAppArgs
  guard (fn.isConstOf ``letFun)
  let args := e.getAppArgs
  guard (args.size ≥ 4)
  return mkAppN (args[3]!.beta #[args[2]!]) (args.extract 4 args.size)

/-- Ascription preserves the value. Lean elaborates `show T from v` as
`have this : T := v; this`, and the inspection inserts its own tagged let.
An application in predicate position is a term, even if it reduces to a lambda. -/
private def predicateValue (origin : Name) : Expr → Expr
  | .mdata _ e => predicateValue origin e
  | e@(.letE name _ value body nondep) =>
    if (name == origin || (name == `this && nondep)) && body.consumeMData == .bvar 0 then
      predicateValue origin value
    else e
  | e => e

/-- Look for the tagged occurrence along proposition positions of a stated formula.
Once a subterm is data, none of its descendants is in a proposition position. -/
private partial def originInProposition (origin : Name) (e : Expr) : MetaM Bool := do
  if let .mdata data inner := e then
    return data.getBool origin || (← originInProposition origin inner)
  if let some inner := expandWrittenLet? e then return ← originInProposition origin inner
  match e with
  | .forallE .. => if ← isProp e then binder e else return false
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.isConstOf ``Exists || fn.isConstOf `ExistsUnique then
      if let #[domain, predicate] := args then
        -- The author can supply the domain at the application, at the lambda, or at both.
        if ← inDomain domain then return true
        let pred := predicateValue origin predicate
        if pred.isLambda then return ← binder pred
    if ([``And, ``Or, ``Iff].any fn.isConstOf && args.size == 2) ||
        (fn.isConstOf ``Not && args.size == 1) then
      return ← args.anyM (originInProposition origin)
    if fn.isConstOf ``Arta.Equivalent && args.size == 1 then
      return ← listItems args[0]!
    return false
  | _ => return false
where
  listItems (list : Expr) : MetaM Bool := do
    let list := list.consumeMData
    if let some inner := expandWrittenLet? list then return ← listItems inner
    let_expr List.cons _ item tail := list | return false
    if ← originInProposition origin item then return true
    listItems tail
  inDomain (domain : Expr) : MetaM Bool := do
    if ← isProp domain then originInProposition origin domain else return false
  binder (e : Expr) : MetaM Bool := do
    let domain := e.bindingDomain!
    if ← inDomain domain then return true
    withLocalDecl e.bindingName! e.binderInfo domain fun x =>
      originInProposition origin (e.bindingBody!.instantiate1 x)

/-- Mark just this original term as Lean elaborates it in place. Elaborators may
build their result from the term at any depth. The marker and all assignments in
this inspection disappear before the unmarked native reading is sealed. -/
private def authoredPosition (tree node : Syntax) (root : Bool) (hypotheses : Array Syntax)
    (native : Expr) (elaborate : TermElabM Expr) : TermElabM Bool := do
  if hypotheses.any (Syntax.structRangeEq node ·) then return true
  unless root do return false
  if Syntax.structRangeEq tree node then return true
  let saved ← Term.saveState
  try
    let origin ← mkFreshUserName `artaStatedOccurrence
    let env ← getEnv
    let matchesNode (s : Syntax) := (s.getHeadInfo matches .original ..) && Syntax.structRangeEq s node
    let mark (expected : Option Expr) := withEnv env do
      let value ← elabTerm node expected
      -- Lean strips outer annotations when it infers a lambda binder from its expected
      -- type. A let preserves the tag there, and substitution preserves it on the value.
      return Expr.letE origin (← inferType value) value (mkAnnotation origin (.bvar 0)) false
    -- Intercept the term when Lean reads it. Replacing a subtree in advance
    -- would also replace a pattern or a binder that shares the term's range.
    Term.elabToSyntax mark (ref := node) fun marked => do
      let kind := node.getKind
      let inspectionEnv := if (macroAttribute.getEntries env kind).isEmpty then
        termElabAttribute.ext.addLocalEntry env {
          key := kind, declName := origin, isBuiltin := true
          value := fun s expected => do
            unless matchesNode s do throwUnsupportedSyntax
            mark expected}
      else
        macroAttribute.ext.addLocalEntry env {
          key := kind, declName := origin, isBuiltin := true
          value := fun s => do
            unless matchesNode s do Macro.throwUnsupported
            return marked.raw}
      let tagged ← withEnv inspectionEnv do instantiateMVars (← elaborate)
      let clean := tagged.replace fun e =>
        if let .letE n _ value _ _ := e then
          if n == origin then some value else none
        else annotation? origin e
      unless (← isDefEq clean native) && sameTerm (← instantiateMVars clean) (← instantiateMVars native) do
        throwErrorAt node "could not trace the source occurrence in its native reading"
      originInProposition origin tagged
  finally saved.restore (restoreInfo := true)

/-- A type annotation, parentheses, and `show … from` all deliver their written
value to the surrounding expression. Lean records the expected type at the
wrapper even when the annotated Boolean itself was elaborated with type Bool. -/
private partial def wrapsValue (wrapper value : Syntax) : Bool :=
  Syntax.structRangeEq wrapper value ||
    if wrapper.isOfKind ``Lean.Parser.Term.paren || wrapper.isOfKind ``Lean.Parser.Term.typeAscription then
      wrapsValue wrapper[1] value
    else if wrapper.isOfKind ``Lean.Parser.Term.show && wrapper[2].isOfKind ``Lean.Parser.Term.fromTerm then
      wrapsValue wrapper[2][1] value
    else false

private def wrapperExpectsProp (tree node : Syntax)
    (readings : Syntax → Array Arta.Spelling.Elaborated) : IO Bool := do
  for wrapper in tree.topDown do
    if wrapsValue wrapper node && (← (readings wrapper).anyM (·.expectsType)) then return true
  return false

/-- V8 and V9 at the native reading of written text, and the names that its binders take
(`Arta.misleadingBinders`). Where `syntaxTree` joins the sentences of a heading or of a `Throughout`
in one formula, `sentences?` is their text, since a binder may take a name that an earlier sentence
bound. Where it is a condition in a proof's sentence, `taken` are the names that the sentence has bound
before it. An original node and its own TermInfo must agree: macro output can borrow an invocation's
source range. -/
private def checkStatedText (sentences? : Option Syntax) (taken : Array Name) (syntaxTree : Syntax)
    (formulaRoot : Bool) (hypotheses : Array Syntax) (trees : PersistentArray InfoTree) (native : Expr)
    (elaborate : TermElabM Expr) : TermElabM Unit := do
  -- The reading is still inside its enclosing command. Supply that context
  -- explicitly before asking the info-tree visitor for the native elaborations.
  let root ← CommandContextInfo.save
  let trees := trees.map fun t => .context (.commandCtx root) t
  let env ← getEnv
  for (binder, said) in ← Arta.misleadingBinders env #[sentences?.getD syntaxTree] #[]
      (← Arta.Names.namesInForce) trees taken do
    throwErrorAt binder said
  let readings := Arta.Spelling.occurrenceReadings trees
  let atNode (node : Syntax) : Array Arta.Spelling.Elaborated :=
    match node.getPos?, node.getTailPos? with
    | some start, some stop => (readings.getD (start, stop) #[]).filter fun t => Syntax.structRangeEq node t.info.stx
    | _, _ => #[]
  let rows := Arta.Spelling.table.filter (·.whereProposition)
  let spellings := Arta.Spelling.infixSpellings.getState (← getEnv)
  for node in syntaxTree.topDown do
    unless node.getHeadInfo matches .original .. do continue
    for t in atNode node do
      let e ← instantiateMVars t.info.expr
      if let some name ← withLCtx t.info.lctx #[] <| writtenTruth? e then
        if ← authoredPosition syntaxTree node formulaRoot hypotheses native elaborate then
          throwErrorAt node "a claim, hypothesis or statement may not be {name}"
      if let some row := rows.find? (·.kinds.contains node.getKind) then
        let expected ← t.info.expectedType?.mapM instantiateMVars
        let coerced := e.isAppOfArity ``Eq 3 && e.getAppArgs[0]!.isConstOf ``Bool
        let refusal : Arta.Spelling.Refusal := {atom := node, node, row, consumer := none}
        if expected.any Expr.isSort || coerced || (← wrapperExpectsProp syntaxTree node atNode) ||
            (← Arta.Spelling.propositionMeant readings refusal) ||
            (← authoredPosition syntaxTree node formulaRoot hypotheses native elaborate) then
          throwErrorAt node "{row.message}"
      if node.isOfKind ``Lean.Parser.Term.app then
        let .const name _ := e.getAppFn | continue
        let some entry := spellings.find? (·.constant == name) | continue
        let type := (← getConstInfo name).type
        let applied (value : Expr) :=
          value.getAppFn.isConstOf name && hasBothOperands type value.getAppNumArgs 2
        unless applied e do continue
        -- In `(a ⊗ b) c` the function already has both operands. A curried or
        -- type-ascribed prefix application first supplies them at this node.
        if ← (atNode node[0]).anyM (fun fn => return applied (← instantiateMVars fn.info.expr)) then continue
        throwErrorAt node "`{name}` applied to its operands is refused: ArtaReader text writes the operator `{entry.symbol}`"

/-- Install the spelling check only on the prose reader. Raw justification terms
and the core calculus have their own grammars. A formula that joins several sentences comes with their
text, and a condition with the names `taken` that its sentence has bound (`checkStatedText`). -/
def withProseReading (i : Interface) (sentences? : Option Syntax := none) (taken : Array Name := #[]) :
    Interface :=
  {i with checkStatedText := checkStatedText sentences? taken}

/-- The formulas a binding group writes: its type, the side of its binder predicate (the whole
predicate where it has no single side, `Arta.Binders.predParts`), or the holes of its noun
phrase. A group the binding grammar does not read is refused. -/
private def groupFormulas (group : Arta.Binders.Group) : ReadM (Array Syntax) :=
  match group.domain with
  | .type ty | .pred _ _ ty => pure #[ty]
  | .noun _ _ holes => pure (holes.map (·.raw))
  | .none => do
    if group.names.isEmpty then
      throwError "heading: a binding the checker does not read: {group.ref.getKind}"
    pure #[]

/-- The formulas and binder scopes of the heading grammar. The ordinary term
reader supplies the scopes of Lean binders around and inside these forms. -/
private def wordParts (bound : NameSet) (node : Syntax) : ReadM (Option (Array (NameSet × Syntax))) := do
  let mut parts := #[]
  if node.isOfKind `Arta.LabelledLists.labelledBody then
    if let some head := node[0].getOptional? then
      if head.isOfKind `Arta.LabelledLists.iffLeft then parts := parts.push (bound, head[0])
    for (_, item) in Arta.LabelledLists.itemsOf node do parts := parts.push (bound, item)
  else if node.isOfKind `Arta.WordFormulas.forAll || node.isOfKind `Arta.WordFormulas.thereExists then
    let mut names := bound
    for group in Arta.Binders.groupsOf node[2] do
      for part in ← groupFormulas group do parts := parts.push (names, part)
      for name in group.names do names := names.insert name.getId
    if node.isOfKind `Arta.WordFormulas.forAll then
      if let some condition := Arta.optionalArg node[3] then parts := parts.push (names, condition[2])
      parts := parts.push (names, node[5])
    else parts := parts.push (names, node[3][2])
  else if node.isOfKind `Arta.WordFormulas.ifThen then
    parts := #[(bound, node[1]), (bound, node[4])]
  else return none
  return some parts

partial def screenFormulaKinds (i : Interface) (formula : Syntax) : ReadM Unit := do
  if let some parts ← wordParts {} formula then
    for (_, part) in parts do screenFormulaKinds i part
  else
    -- Check this node before descending. An undeclared wrapper cannot lend its
    -- children the grammar or elaboration of a declared word formula.
    for child in ← NativeReading.checkKindChildren i formula do screenFormulaKinds i child

/-- The formulas written in a single declaration of variables or suppositions.
A heading and a Throughout sentence use the same binding and supposition grammar. -/
def visitClause (sentence : Syntax) (visit : Syntax → ReadM Unit) : ReadM Unit := do
  if sentence.isOfKind ``Arta.Preamble.letSentence || sentence.isOfKind `Arta.Standing.standingLet then
    for group in Arta.Binders.groupsOf sentence[1] do
      for part in ← groupFormulas group do visit part
    if let some condition := Arta.Binders.suchThat? sentence[1] then visit condition
  else if sentence.isOfKind ``Arta.Preamble.supposeSentence || sentence.isOfKind `Arta.Standing.standingSuppose then
    for item in sentence[2][0].getSepArgs do visit item[0]
  else if sentence.isOfKind ``Arta.Preamble.notedSentence then
    throwError "a heading cannot note a fact; a noted fact in a preamble has no Arta elaboration"
  else throwError "heading: a preamble sentence the checker does not read: {sentence.getKind}"

/-- Screen every authored formula before asking the preamble for its elaborated parameters. -/
private def headingFormulas (statement : Syntax) (visit : Syntax → ReadM Unit) : ReadM Unit := do
  for sentence in statement[0].getArgs do visitClause sentence visit
  visit (Arta.Preamble.conclusionBody statement[1])

/-- A heading whose every written formula has passed the kind screen (`screenHeading`), with
its preamble's items. The checker elaborates a heading's text only through this type, whose
constructor is private to this module: no book text runs before its kind screen passes
(semantics, "Written terms"), since Lean's elaborator would run whatever program
a node of an undeclared kind, as `by_elab`, carries. -/
structure ScreenedHeading where
  private mk ::
  statement : Syntax
  items : Array Arta.Preamble.Item

/-- Screen every formula a heading writes against the kinds `i` declares (`NativeReading.checkKinds`),
before anything elaborates it, and read its preamble's items, which elaborates nothing. -/
def screenHeading (i : Interface) (statement : Syntax) : TermElabM ScreenedHeading := do
  (headingFormulas statement (screenFormulaKinds i)).run' {}
  let statement ← (NativeReading.restrictIdentifiers i i.signature statement).run' {}
  let items ← statement[0].getArgs.flatMapM (fun item => Arta.Preamble.sentenceItems item)
  return ⟨statement, items⟩

/-- The decided parameters of a screened heading (`Arta.Preamble.decide`), elaborated here and
then forgotten. -/
def ScreenedHeading.parameters (heading : ScreenedHeading) : TermElabM (Array Arta.Preamble.Parameter) :=
  Arta.Preamble.decide heading.items

/-- A lowered noun phrase contains the reader's capture-free reference to the
registered constant. Check its exact target in the signature. The text's own
names, including the holes of the noun phrase, still resolve in the preceding telescope.
Where a noun supposes nothing, its class only leads the reader to the type (`Arta.Preamble.elabNounType`). The
statement has the type and not the class, so the signature need not have the class either; `readStatedSyntax`
refuses a type that the signature lacks. -/
def checkHeadingParameterNames (i : Interface) (ctx : Telescope) (type : Syntax) : ReadM Unit := do
  let type ← (Arta.Bounds.asWritten type).replaceM fun node =>
    return if node.isOfKind `Arta.Preamble.nounType then some .missing else none
  let mut generated : NameSet := {}
  for node in type.topDown do
    if let .ident info _ name [.decl target []] := node then
      if !(info matches .original ..) && name == (mkCIdent target).getId then
        unless i.signature.contains target do throwError "raw: identifier outside current signature: {target}"
        generated := generated.insert name
  NativeReading.checkTermNamesWith wordParts i i.signature ctx generated true type

/-- Resolve the original formula in the telescope of names already introduced. -/
def checkHeadingFormulaNames (i : Interface) (ctx : Telescope) (formula : Syntax) : ReadM Unit :=
  NativeReading.checkTermNamesWith wordParts i i.signature ctx {} true formula

/-- Restrict the imported interface to declarations visible in this command's environment. -/
def headingInterfaceAt (i : Interface) (env : Environment) : Interface := Id.run do
  let restrict (names : NameSet) : NameSet := names.foldl (init := {}) fun kept name =>
    if env.contains name then kept.insert name else kept
  return {i with ambient := env, signature := restrict i.signature, base := restrict i.base, results := restrict i.results}

/-- Universe names from the standing telescope retain their identity. The
other parameters belong to the two independently elaborated theorem headers. -/
def sameHeadingType (outer : Telescope) (actual expected : Expr) : Bool := Id.run do
  if sameTerm actual expected then return true
  let standing := universeParameters outer (.sort .zero)
  let params (e : Expr) := (universeParameters {} e).filter (!standing.contains ·)
  let left := params actual
  let right := params expected
  unless left.length == right.length do return false
  let rename (names : List Name) := actual.instantiateLevelParams left (names.map Level.param)
  if sameTerm (rename right) expected then return true
  -- A commutative max may expose parameters in a different order. Check that
  -- the skeleton agrees before considering the remaining bijections.
  let erase (e : Expr) (ps : List Name) := e.instantiateLevelParams ps (ps.map fun _ => Level.zero)
  unless sameTerm (erase actual left) (erase expected right) do return false
  return matchesRenaming left right []
where
  matchesRenaming : List Name → List Name → List (Name × Level) → Bool
    | [], _, assigned => sameTerm (actual.instantiateLevelParams (assigned.map Prod.fst) (assigned.map Prod.snd)) expected
    | n :: ns, available, assigned =>
      available.any fun m => matchesRenaming ns (available.erase m) ((n, .param m) :: assigned)

/-- Check a sentence binder and its domain in the telescope visible at its position. That its name has
no meaning there yet was decided with the heading's parameters (`Arta.Preamble.refuseBoundAgain`). -/
def checkParameter (i : Interface) (earlier : Telescope) (p : Arta.Preamble.Parameter) : CheckM Unit := do
  let name := p.name.getId
  unless name.hasMacroScopes do
    withLCtx earlier #[] <| Arta.Hygiene.checkChosenName p.name name
  checkReadingPhase <| checkHeadingParameterNames i earlier p.type

/-- A statement without the binder annotations of its first `count` binders, the theorem's own
parameters: whether a parameter is passed explicitly, implicitly or by instance is decided by
ArtaReader's own rule and is not part of what the statement says. Every other node is compared, the
annotations inside a parameter's type and in the conclusion among them, since they decide how a
proof reads a hypothesis. -/
private def withoutParameterInfo : Nat → Expr → Expr
  | count + 1, .forallE n t b _ => .forallE n t (withoutParameterInfo count b) .default
  | count, .mdata m e => .mdata m (withoutParameterInfo count e)
  | _, e => e

/-- Keep exactly the leading section variables when entering a theorem heading. -/
def standingTelescope (ctx : Telescope) (standing : FVarIdSet) : Telescope :=
  ctx.foldr (init := ctx) fun d earlier => if standing.contains d.fvarId then earlier else earlier.pop

def inHeadingContext {α : Type} (ctx : Telescope) (action : TermElabM α) : TermElabM α :=
  withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 action

/-- Compare the source statement with the theorem telescope in this frontend.
The caller supplies exactly the section variables selected in the declaration. -/
def checkHeadingTelescope (i : Interface) (statement : Syntax) (ctx : Telescope) (goal : Expr)
    (standing : FVarIdSet) : TermElabM HeadingBinders := do
  let outer := standingTelescope ctx standing
  inHeadingContext outer do
    let heading ← screenHeading i statement
    let parameters ← heading.parameters
    -- the conventions a conclusion cites are read off it, each one a chunk of the
    -- imports registers; a clause given no meaning is refused, never passed over.
    if let some (names, cited) := Arta.Preamble.citedConventions? heading.statement[1] then
      for name in cited do
        if (Arta.Junk.findConvention? (← getEnv) name).isNone then
          throwErrorAt names "heading: `{name}` is no convention the imports register (conventions)"
    let binders ← parameters.mapM fun p => liftMacroM p.binder
    let conclusion ← liftMacroM <| Arta.Preamble.conclusionTerm heading.statement[1]
    let formula ← if binders.isEmpty then pure conclusion else `(∀ $binders*, $conclusion)
    let locals := ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr
    let sectionCount := (locals.toList.takeWhile fun x => standing.contains x.fvarId!).length
    unless standing.toList.all (fun id => (ctx.find? id).isSome) && standing.size == sectionCount do
      throwError "heading: the section variables are not the theorem's leading binders"
    let stated := locals.extract sectionCount locals.size
    unless parameters.size == stated.size do
      throwError "heading states {parameters.size} parameters, but the theorem has {stated.size} binders that are not section variables"
    let expected := ctx.mkForall stated goal false
    return ← (do
      let mut earlier := outer
      for p in parameters, x in stated do
        let name := p.name.getId
        checkParameter i earlier p
        let d := ctx.get! x.fvarId!
        earlier := earlier.mkLocalDecl d.fvarId name d.type d.binderInfo
      checkReadingPhase <| checkHeadingFormulaNames i earlier (Arta.Preamble.conclusionBody heading.statement[1])
      let actual ← readStatedSyntax (withProseReading i heading.statement) i.signature outer formula
        (some (.sort .zero)) (headingParameters := parameters.size)
        (hypotheses := (parameters.filter (!·.isVariable)).map (·.type.raw))
      let written := withoutParameterInfo parameters.size (← instantiateMVars actual)
      unless sameHeadingType outer written
          (withoutParameterInfo parameters.size (← instantiateMVars expected)) do
        throwError "parsed heading differs from the frozen theorem type: {actual} versus {expected}"
      let parameterNames := parameters.map (·.name.getId)
      let conclusion := written.getForallBodyMaxDepth parameters.size
      unless NativeReading.hasWitnessBinder conclusion do
        return ⟨parameterNames, binderNames (anonymousBinders conclusion)⟩
      let source ← NativeReading.writtenBinderSource i outer (pure formula) actual
      return ⟨parameterNames, binderNames (source.getForallBodyMaxDepth parameters.size)⟩
      : CheckM HeadingBinders).run' {generalizeOpenLevels := true}

end ArtaCore.Input.Parser
