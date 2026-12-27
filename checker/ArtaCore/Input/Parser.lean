import ArtaCore.Input.Grammar
import ArtaCore.Syntax
import ArtaCore.Input.Parts
import ArtaCore.Input.Induction
import ArtaCore.Input.InductionSurface
import ArtaCore.Input.BinderOracle
import ArtaCore.Input.ContextualProof
import ArtaCore.Input.InductionGrammar
import ArtaCore.Input.FrozenReadings
import ArtaCore.Input.Heading
import ArtaCli

/-! The pilot reader consumes the published theorem command with Arta's actual
parser. Every written formula and justification is sliced from that syntax's
source positions. It does not import the hand-built pilot trees. -/
namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

/-- Table 1 also writes the formula of an aside directly after `Remark:`. -/
syntax (name := formulaRemark) (priority := low) &"Remark" ":" ppSpace Arta.claimChain : arta_sentence

structure ParsedProof where
  citations : Array (Syntax × Sum Reference Name) := #[]
  membershipPaths : Array (Nat × Array Nat) := #[]
  source : String
  inductions : Array ParsedInduction := #[]
  theoremName : Name
  statement : Syntax
  statementText : String
  proof : ProofInput
  sentenceCount : Nat
  syntaxTree : Syntax
  sentences : Array Syntax
  /-- Paths of the suppositions for a contradiction, which carry S7's surface premises. -/
  contradictions : Array (Array Nat) := #[]
  /-- Syntax identifies scoped sibling suppositions. Their checked Split must have an iff goal. -/
  iffPaths : Array (Array Nat) := #[]
  /-- Core paths of variables introduced alone by an authored Let. -/
  variablesAlone : Array (Array Nat) := #[]
  /-- Additional restatements in an explicitly annotated core tree. A source
  claim carries `Written.authoredClaim` until its readings have been sealed. -/
  restatements : Array (Name × Reference) := #[]

/-- A parsed binder. An authored label keeps its identity when the contextual
reader supplies the formula of a completed chain or supposition. -/
private structure FactLabel where
  name : Name
  given : Option Nat := none
  phrase : Option (List String) := none
  deriving Inhabited

private instance : Coe Name FactLabel := ⟨fun name => {name}⟩
private instance : Coe FactLabel Name := ⟨FactLabel.name⟩

/-- The names a proof has introduced, latest last: its facts, its local
definitions (marked `ArtaCore.localDefinition`) and its variables (marked
`ArtaCore.localVariable`). A branch marks the variables its elimination consumed. -/
private abbrev Facts := Array (FactLabel × Syntax)

private def namesWitness (term : Syntax) : Bool := term.isOfKind `«term_=_» && term[0].isIdent

private def hasNamedWitness (proof : Syntax) : Bool :=
  (proof.find? fun s => s.isOfKind ``Arta.takeSentence && namesWitness s[1]).isSome

private def variableMarker : Syntax := mkNode `ArtaCore.localVariable #[]

private def consumedMarker : Syntax := mkNode `ArtaCore.consumedVariable #[]

private def conventionalHypothesis : Syntax := mkNode `ArtaCore.conventionalHypothesis #[]

private def isVariableMarker (entry : FactLabel × Syntax) : Bool :=
  entry.2.isOfKind `ArtaCore.localVariable

private structure InductionSyntaxTicket where
  node : Syntax
  following : List Syntax
  facts : Facts
  aliases : Array (Name × Name)
  hypotheses : Option (Array (Nat × Name))

private structure SuppositionContinuation where
  label : FactLabel
  following : List Syntax
  facts : Facts
  aliases : Array (Name × Name)
  hypotheses : Option (Array (Nat × Name))

private structure ReadState where
  citations : Array (Syntax × Sum Reference Name) := #[]
  initial : Telescope := {}
  headingNames : NameSet := {}
  hasParts : Bool := false
  proofEnd : Option String.Pos.Raw := none
  /-- The byte after the last sentence of each individually proved part, and its labels. -/
  partEnds : Array (String.Pos.Raw × Array String) := #[]
  nextLabel : Nat := 0
  closerNames : Array Name := #[`rw, `omega, `nlinarith, `ring, `«simp only»]
  inductionHypotheses : Option (Array (Nat × Name)) := none
  partAliases : Array (Name × Name) := #[]
  contextual : Bool := false
  iffSplits : NameSet := {}
  tickets : Array InductionSyntaxTicket := #[]
  usedTickets : Array Nat := #[]
  continuations : Array SuppositionContinuation := #[]
  usedContinuations : Array Nat := #[]
  inductions : Array PendingInduction := #[]
  suppositions : Array SuppositionTicket := #[]
  readings : Array (Option SuppositionReading) := #[]
  variablesAlone : Array Name := #[]
  standingPhrases : FVarIdMap (List String) := {}
  givenNames : Array Name := #[]
  citedNames : Std.HashSet Nat := {}
  /-- A binder whose domain the goal or its collection decides, which only
  the contextual lowering can read. -/
  goalDependent : Bool := false

private abbrev ReadM := StateT ReadState TermElabM

private def withParserTelescope {α : Type} (ctx : Telescope) (action : ReadM α) : ReadM α :=
  fun state => withReadingTelescope ctx (action.run state)

private def withArmTelescope {α : Type} (branch : InductionCaseContext) (action : ReadM α) : ReadM α := do
  modify fun state =>
    let phrases := branch.copies.foldl (init := state.standingPhrases) fun phrases (original, copy) =>
      match phrases.get? original with
      | some words => phrases.insert copy words
      | none => phrases
    {state with standingPhrases := phrases}
  withParserTelescope branch.telescope action

private def writtenVariable (name : Name) : ReadM Name := do
  if let some (written, _) := membershipBinder? name then return written
  match variableTicketIndex? name with
  | none => pure name
  | some index =>
    let some written := (← get).variablesAlone[index]?
      | throwError "pilot parser: unknown variable ticket"
    pure written

private def variableAloneTicket (name : Name) : ReadM Name := do
  let authoredVariables := (← get).variablesAlone
  modify fun state => { state with variablesAlone := authoredVariables.push name }
  return variableTicketLabel authoredVariables.size

/-- Only the current schema arm grants the conventional singular citation.
Fact positions also prevent a later written fact with the same name from
silently replacing the owner's hypothesis. An empty arm masks outer owners. -/
private def withInductionHypotheses {α : Type} (facts : Facts) (names : Array Name)
    (action : ReadM α) : ReadM α := do
  let previous := (← get).inductionHypotheses
  let owned := names.mapIdx fun index name => (facts.size + index, name)
  modify fun state => { state with inductionHypotheses := some owned }
  try action finally
    modify fun state => { state with inductionHypotheses := previous }

/-- A copied dependent can reuse a schema field's user name. The conventional
citation is unavailable unless each actual hypothesis still owns its visible
name in the computed branch telescope. Explicit authored terms are unchanged. -/
private def ownedBranchHypotheses (branch : InductionCaseContext) : Array Name := Id.run do
  let mut names := #[]
  for index in branch.hypothesisIndices do
    let value := branch.binders[index]!
    let declaration := branch.telescope.get! value.fvarId!
    let some visible := branch.telescope.findFromUserName? declaration.userName | return #[]
    unless visible.fvarId == declaration.fvarId do return #[]
    names := names.push declaration.userName
  return names

private def fresh : ReadM Name := do
  let state ← get
  set { state with nextLabel := state.nextLabel + 1 }
  return .num `artaParsed state.nextLabel

/-- A written supposition waits for the goal that fixes its reading. -/
private def suppositionTicket (ticket : SuppositionTicket) : ReadM Name := do
  let state ← get
  set { state with
    suppositions := state.suppositions.push ticket
    readings := state.readings.push none }
  return suppositionTicketLabel state.suppositions.size

private def suppositionAt (index : Nat) : ReadM SuppositionTicket := do
  let some ticket := (← get).suppositions[index]?
    | throwError "pilot contextual reader: unknown supposition ticket"
  return ticket

private def recordReading (index : Nat) (reading : SuppositionReading) : ReadM Unit := do
  let state ← get
  unless state.readings[index]?.isSome do throwError "pilot contextual reader: unknown supposition ticket"
  if state.readings[index]!.isSome then throwError "pilot contextual reader: supposition read twice"
  set { state with readings := state.readings.set! index (some reading) }

private def sourceText (source : String) (stx : Syntax) : TermElabM String := do
  match stx.getPos?, stx.getTailPos? with
  | some first, some last =>
    unless first < last && last ≤ source.rawEndPos do
      throwError "pilot parser: source node has an invalid byte range: {stx.getKind}"
    return (String.Pos.Raw.extract source first last).trimAscii.toString
  | _, _ => throwError "pilot parser: unsupported source node without byte positions: {stx.getKind}"

/-- Only an original line has a source range. A relation joined by the
sentence grammar retains its two operands as separate source trees. -/
private partial def displayedFormula (source : String) (term : Syntax) : TermElabM DisplayedFormula := do
  if term.isOfKind `Arta.relation then
    return .relate (← displayedFormula source term[0]) term[1].getAtomVal.trimAscii.toString
      (← displayedFormula source term[2])
  return .line (← sourceText source term)

private def fail {α : Type} (stx : Syntax) (message : String) : ReadM α :=
  throwErrorAt stx "pilot parser: {message}; syntax kind {stx.getKind} at byte {(stx.getPos?.getD 0).byteIdx}"

partial def bare (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.paren then bare stx[1] else stx

/-- Source syntax comparison ignores positions and parentheses, retaining names
and every operator and argument. It is used only to compute surface witnesses. -/
private partial def syntaxKeyIn (bound : List Name) (stx : Syntax) : String :=
  let stx := bare stx
  if stx.isIdent then
    match bound.idxOf? stx.getId with
    | some index => "b:" ++ toString index
    | none => "i:" ++ stx.getId.toString
  else if stx.isAtom then "a:" ++ stx.getAtomVal
  else
    let binders := if stx.isOfKind `«term∃_,_» then
        Id.run do
          let mut names := []
          for s in stx[1].topDown do
            if s.isOfKind `Lean.binderIdent && s[0].isIdent then names := names ++ [s[0].getId]
          return names
      else if stx.isOfKind ``Lean.Parser.Term.forall then
        stx[1].getArgs.toList.filterMap fun s => if s.isIdent then some s.getId else none
      else []
    let bound := binders.reverse ++ bound
    stx.getKind.toString ++ "(" ++ String.intercalate ","
      (stx.getArgs.toList.map (syntaxKeyIn bound)) ++ ")"

private def syntaxKey (stx : Syntax) : String := syntaxKeyIn [] stx

private def sameSyntax (a b : Syntax) : Bool := syntaxKey a == syntaxKey b

private def optional (s : Syntax) : Option Syntax := Arta.optionalArg s

/-- The checker reads everything written: every slot of a sentence form is either read by its reader, which gives it its
meaning, or holds only the form's own words, which assert nothing. `read` and `words` list
those slots; any other slot must be empty. A clause the pilot gives no meaning to is therefore
refused, never dropped, and a slot a grammar adds later is refused until a reader reads it. -/
private def requireConsumed (node : Syntax) (read words : List Nat) : ReadM Unit := do
  for index in [:node.getNumArgs] do
    unless read.contains index || words.contains index do
      let slot := node[index]!
      unless slot.isOfKind nullKind && slot.getNumArgs == 0 do
        if let some clause := optional slot then
          if clause.isOfKind ``Arta.witness then
            throwErrorAt clause (outsidePrototype .takenWitness)
          if clause.isOfKind ``Arta.consequence then
            throwErrorAt clause (outsidePrototype .consequence)
          if clause.isOfKind ``Arta.linkSince then
            throwErrorAt clause (outsidePrototype .sinceReason)
          if clause.isOfKind ``Arta.forEvery then
            throwErrorAt clause (outsidePrototype .range)
          if clause.isOfKind ``Arta.inductionClause then
            throwErrorAt clause (outsidePrototype .smallerValues)
        fail slot s!"this clause has no reading in the checker, so it may not be written here \
          (slot {index} of {node.getKind})"

/-- The items a `(citation)?` group cites, read in full: a `using` list written as Lean writes
one, or an item that says what the claim is rather than citing a fact or a result, is refused
here as the elaborator refuses it (`Arta.checkUsingList`), never dropped. -/
private def citationItems (group : Syntax) : ReadM (Array Syntax) := do
  let some citation := optional group | return #[]
  unless citation[3].getNumArgs == 0 do
    fail citation[3] "a `using` list is written as prose writes one, `using X and Y`"
  let items := Arta.usingRawItems citation
  for item in items do
    unless Arta.usingItemKinds.contains item.getKind do
      fail item "`using` cites results and facts, which the justification uses; this item says \
        what the claim is, a reason before it"
  return items.map Arta.usingItemTerm

/-- The names a written sentence chooses, other than its naming clause, and whether each is
chosen as a name (`Arta.chosenNames`, which ArtaReader checks before each sentence). -/
private def sentenceChosenNames (node : Syntax) : ReadM (Array (Syntax × Bool)) :=
  return Arta.chosenNames (← getEnv) node

/-- The written names of the variables and definitions a proof has introduced. -/
private def variablesInScope (facts : Facts) : ReadM (Array Name) := do
  let authored := (← get).variablesAlone
  return facts.filterMap fun (name, marker) =>
    if isVariableMarker (name, marker) || marker.isOfKind `ArtaCore.localDefinition then
      match variableTicketIndex? name with
      | some index => authored[index]?
      | none => some name
    else none

/-- Names visible where the next sentence binds. A case consumes its inspected
variables. A definition also introduces its writable equation. -/
private def sentenceScope (facts : Facts) : ReadM NameSet := do
  let state ← get
  let mut scope := state.headingNames.foldl (init := telescopeNames state.initial) fun names n => names.insert n
  for (name, marker) in facts do
    let written ← writtenVariable name
    if marker == consumedMarker then scope := scope.erase written
    else scope := scope.insert written
  for (aliasName, canonical) in (← get).partAliases do
    if scope.contains canonical then scope := scope.insert aliasName
  return scope

/-- Preserve each fact and its position when the inner arm takes over a conventional spelling. -/
private def inductionFacts (facts : Facts) (fields : Array Name) : Facts :=
  facts.map fun (label, marker) =>
    if marker == conventionalHypothesis && armOwnsInductionName fields label.name then
      ({label with name := label.name.appendAfter "✝"}, marker)
    else (label, marker)

private def consumeTargets (facts : Facts) (targets : Array Name) : Facts :=
  facts ++ targets.map fun (name : Name) => (FactLabel.mk name none none, consumedMarker)

/-- Register a proof variable or definition before reading its continuation. -/
private def enterVariable (facts : Facts) (ref : Syntax) (name : Name)
    (definition : Bool := false) : ReadM Facts := do
  let scope ← enterSentenceBinder (← sentenceScope facts) ref (← writtenVariable name)
  if definition then
    let equation := name.appendAfter "_def"
    discard <| enterSentenceBinder scope ref equation
    return (facts.push (name, mkNode `ArtaCore.localDefinition #[])).push
      (equation, mkNode `ArtaCore.definitionEquation #[])
  return facts.push (name, variableMarker)

/--  and the spec's "Reserved names": wherever the text chooses a name (naming
clauses, labels, binders, definitions, witnesses, case patterns), it may not choose `this`,
`ih`, `ih` followed by a variable in scope, or a word that a citation reads as that word
(`Arta.Hygiene.reservedMessage?`). The theorem's variables are in the local context; the proof's
own are the parser's. -/
private def checkChosenName (facts : Facts) (ref : Syntax) (name : Name) (asWord : Bool := true)
    (binds : Bool := true) (takenApart : Array Name := #[]) : ReadM Unit := do
  if let some message ← Arta.Hygiene.reservedMessage? name asWord then
    fail ref s!"reserved name: {← message.toString}"
  if binds && asWord then
    discard <| enterSentenceBinder (← sentenceScope facts) ref name (takenApart := takenApart)
  let .str .anonymous spelling := name.eraseMacroScopes.getRoot | return
  if spelling.startsWith "ih" && spelling.length > 2 then
    let field := Name.mkSimple (String.ofList (spelling.toList.drop 2))
    if (← variablesInScope facts).contains field then
      fail ref s!"reserved name: `{spelling}` is the name ArtaReader gives the induction hypothesis \
        for {field} inside justifications; choose another"

/-- The facts that an arm of an induction on `targets` reads in its body: its hypotheses, at the positions
`withInductionHypotheses` owns, then its case binders, each a chosen name
and a variable a reason cannot cite. -/
private def armFacts (facts : Facts) (ref : Syntax) (targets binders hypotheses : Array Name) : ReadM Facts := do
  let patterns := if ref.isOfKind ``Arta.caseSentence then Arta.casePatterns ref else #[]
  let fields := binders.filter (!hypotheses.contains ·)
  let mut inArm := inductionFacts facts fields
  for hypothesis in hypotheses do
    let written := patterns.findSome? fun p => p.find? fun s => s.isIdent && s.getId == hypothesis
    discard <| enterSentenceBinder (← sentenceScope inArm) (written.getD ref) hypothesis (inductionHypothesis := true)
    if let some id := written then checkChosenName inArm id hypothesis (binds := false)
    inArm := inArm.push (hypothesis, if written.isSome then Syntax.missing else conventionalHypothesis)
  for binder in fields do
    checkChosenName inArm ref binder (takenApart := targets)
    inArm := inArm.push (binder, variableMarker)
  return inArm

/-- The latest binder visible at this occurrence, including variables which have a parser ticket.
The telescope supplies the heading and induction binders, and the parsed block its newer ones. -/
private def writtenLocal? (facts : Facts) (name : Name) : ReadM (Option (FactLabel × Syntax)) := do
  NativeReading.checkUserName name
  for entry in facts.reverse do
    if entry.2 != consumedMarker && (← writtenVariable entry.1) == name then
      return some entry
  if let some d := (← getLCtx).findFromUserName? name then
    let marker : Syntax ← if d.isLet then pure (mkNode `ArtaCore.localDefinition #[])
      else if ← isProp d.type then pure Syntax.missing else pure variableMarker
    let phrase := (← getThe ReadState).standingPhrases.get? d.fvarId
    return some (⟨d.userName, none, phrase⟩, marker)
  return none

private def resolveCitation (source : String) (facts : Facts) (item : Syntax) : ReadM (Sum Reference Name) := do
  let item := if item.isOfKind ``Arta.citedTerm then item[0] else item
  -- `this` names the latest fact wherever it is cited, the word of a
  -- reason or the identifier a `using` list reads; no binder may be named `this`.
  if item.isOfKind ``Arta.citedThis || (item.isIdent && item.getId == `this) then return .inl .this
  let spelling ← sourceText source item
  if spelling == "the induction hypothesis" then
    unless (← get).contextual do fail item "the induction hypothesis requires actual induction branch context"
    let some owned := (← get).inductionHypotheses
      | fail item "no unique hypothesis owned by the innermost induction arm"
    unless owned.size == 1 do fail item "no unique hypothesis owned by the innermost induction arm"
    let (index, name) := owned[0]!
    unless facts[index]?.any (·.1.name == name) &&
        !(facts.extract (index + 1) facts.size).any (·.1.name == name) do
      fail item "the innermost induction hypothesis is shadowed by a later written fact"
    return .inl (.label name)
  let writtenAlias := Name.mkSimple (normalizePartDescriptor spelling)
  if let some (_, canonical) := (← get).partAliases.findRev? (·.1 == writtenAlias) then
    if facts.any (·.1.name == canonical) then return .inl (.label canonical)
  let phrase := Arta.Numbering.hypothesisPhrase? item
  let name := if let some words := phrase then Arta.Numbering.phraseIdentifier words
    else if item.isIdent then item.getId else Name.mkSimple spelling
  if let some (label, formula) ← writtenLocal? facts name then
    unless label.phrase == phrase do
      fail item "a phrase-named hypothesis is cited by its declared phrase"
    -- A written name denotes the latest binder of that name. A reason cites
    -- facts, results and definitions, never a variable, and a variable is not
    -- passed over to reach an earlier binder or a result of the same name.
    if isVariableMarker (label, formula) then fail item s!"a reason cannot cite the variable `{spelling}`"
    if let some index := label.given then
      modify fun state => {state with citedNames := state.citedNames.insert index}
    if formula.isOfKind `ArtaCore.localDefinition then return .inr name
    return .inl (.label name)
  if phrase.isSome then fail item "no hypothesis has this phrase"
  if item.isOfKind `«term‹_›» then return .inl (.formula (← sourceText source item[1]))
  if let some number := Arta.Numbering.numberText? item then
    let some name ← Arta.Numbering.resolve? number | fail item s!"unknown numbered citation {number}"
    return .inr name
  let name ← try resolveGlobalConstNoOverload item
    catch error =>
      Arta.Unanswered.rethrow error
      fail item s!"cannot resolve citation `{spelling}`: {← error.toMessageData.toString}"
  return .inr name

/-- Keep the authored site next to the parser's resolved reference. The checked
judgment later gives the identity of each fact, in citation order. -/
private def cite (source : String) (facts : Facts) (item : Syntax) : ReadM (Sum Reference Name) := do
  let resolved ← resolveCitation source facts item
  modify fun state => {state with citations := state.citations.push (item, resolved)}
  return resolved

private def reason (source : String) (facts : Facts) (nodes : Array Syntax)
    (extra : Array Syntax := #[]) : ReadM Reason := do
  let mut hence := false
  let mut cites := extra
  for node in nodes do
    if node.isOfKind ``Arta.byCited then cites := cites ++ Arta.citedListItems node[1]
    else if let some (.consequence, _) := Arta.sentenceWordOf? node.getKind then hence := true
    else if node.isOfKind ``Arta.becauseReason then
      throwErrorAt node (outsidePrototype .becauseReason)
    else throwErrorAt node (outsidePrototype .otherOpening)
  let mut fs := #[]
  let mut rs := #[]
  for item in cites do
    match ← cite source facts item with
    | .inl f => fs := fs.push f
    | .inr r => rs := rs.push r
  return {
    hence := hence
    facts := (if fs.isEmpty then .all else .only fs)
    results := (if rs.isEmpty then .all else .only rs) }

private def requirePlainReason (node : Syntax) (r : Reason) : ReadM Unit := do
  let plain := match r.facts, r.results with
    | .all, .all => !r.hence
    | _, _ => false
  unless plain do throwErrorAt node (outsidePrototype .reasonBefore)

private def requirePlainCase (group : Syntax) (form : OutsideForm) : ReadM Unit := do
  unless group.getNumArgs == 0 do throwErrorAt group (outsidePrototype form)

/-- A part's last sentence may say it completes that part when it produces its show.
Interior shows have an enclosing continuation. A joined group has no individual end. -/
private def checkPartShow (chain group : Syntax) : ReadM Unit := do
  let some ending := optional group | return
  if let some (_, .completing) := Arta.endingOf group then
    unless chain.getTailPos? == (← get).proofEnd do fail ending "completing the proof must end the whole proof"
  let some label := Arta.partCompletedLabel? ending | return
  let name := Arta.Labels.spelling label
  unless (← get).partEnds.any (fun (endPos, labels) => chain.getTailPos? == some endPos && labels.contains name) do
    throwErrorAt label "this proof does not complete the declared part {name}"

private def checkBareCompletion (sentence : Syntax) (form : OutsideForm) : ReadM Unit := do
  let state ← get
  if state.hasParts then throwErrorAt sentence (outsidePrototype form)
  unless sentence.getTailPos? == state.proofEnd do
    fail sentence "completing the proof must end the whole proof"

/-- Without parts the bare completion gives the same Show as `as desired`. -/
private def prototypeEnding (group : Syntax) : ReadM (Option (Syntax × Arta.Ending)) := do
  let ending := Arta.endingOf group
  if let some (ref, .completing) := ending then
    if (← get).hasParts then
      throwErrorAt ref (outsidePrototype .completingEnding)
    return some (ref, .desired)
  if let some (ref, .implies) := ending then
    throwErrorAt ref (outsidePrototype .partImplication)
  return ending

private def checkEnding (group : Syntax) : ReadM Unit := do
  match ← prototypeEnding group with
  | none | some (_, .desired) | some (_, .contradiction) => pure ()
  | _ => fail group "unsupported claim ending"

private def addReasons (a b : Reason) : Reason :=
  let merge {α : Type} : Scope α → Scope α → Scope α
    | .all, x | x, .all => x
    | .only xs, .only ys => .only (xs ++ ys)
  { hence := a.hence || b.hence, facts := merge a.facts b.facts,
    results := merge a.results b.results }

private def justification (source : String) (facts : Facts) (stx : Syntax) : ReadM Justification := do
  let stx := bare stx
  let name? := if stx.isIdent then some stx.getId
    else if stx.isOfKind ``Lean.Parser.Term.app && stx[0].isIdent then some stx[0].getId
    else none
  if let some name := name? then
    if (← writtenLocal? facts name).isSome then return .term (← sourceText source stx)
    if name != `simp && (← get).closerNames.contains name then
      if stx.isIdent then return .closer name #[]
      let args := stx[1].getArgs
      unless args.size == 1 && args[0]!.isOfKind `«term[_]» do
        throwErrorAt stx (outsidePrototype .closerArguments)
      return .closer name (← (args[0]!)[1].getSepArgs.mapM (fun node => sourceText source node))
  -- `simp only [...]` is an ordinary application of `simp` to `only` and a list.
  if stx.isOfKind ``Lean.Parser.Term.app && stx[0].isIdent && stx[0].getId == `simp &&
      (← get).closerNames.contains `«simp only» then
    let args := stx[1].getArgs
    unless args.size == 2 && args[0]!.isIdent && args[0]!.getId == `only &&
        args[1]!.isOfKind `«term[_]» do throwErrorAt stx (outsidePrototype .closerArguments)
    return .closer `«simp only» (← (args[1]!)[1].getSepArgs.mapM (fun node => sourceText source node))
  return .term (← sourceText source stx)

private def requiredJustification (source : String) (facts : Facts) (group : Syntax) : ReadM Justification := do
  let some term := Arta.justificationTerm group | fail group "missing justification"
  justification source facts term

/-- The formula a negative formula negates, if it is one: `p` for `¬ p`, `a = b` for `a ≠ b`.
`≠` and `¬` are the only negative forms needed by the six inputs. -/
private def negated? (s : Syntax) : Option Syntax :=
  let s := bare s
  if s.isOfKind `«term¬_» then some s[1]
  else if s.isOfKind `«term_≠_» then some (mkNode `«term_=_» #[s[0], mkAtom "=", s[2]])
  else none

private def polarity (s : Syntax) : Bool × String :=
  match negated? s with
  | some positive => (true, syntaxKey positive)
  | none => (false, syntaxKey (bare s))

/-- Read the opponents in either spelling of S41 through ordinary citation resolution. -/
private def contradictedFacts (source : String) (facts : Facts) (contradicted : Syntax) :
    ReadM (Array Reference) := do
  unless contradicted[1].getNumArgs == 0 do
    fail contradicted[1] "a list is written as prose writes one, `X and Y`"
  let items := Arta.citedListItems contradicted[0]
  items.mapM fun item => do
    match ← cite source facts item with
    | .inl reference => return reference
    | .inr _ => fail item "a contradiction partner must refer to a fact"

/-- Both forms close the current goal. Their witness is decided in the
telescope in which the cited facts have their recorded universe levels. -/
private def showContradiction (latest : Reference) (partners : Array Reference) : Proof :=
  let witness := if partners.size > 1 then Justification.contradictionList partners 0 none
    else .contradiction (partners[0]?.getD .this) false #[] #[]
  .show {facts := .only (#[latest] ++ partners)} .contradictionGoal witness

private def named (group : Syntax) : Option Syntax := optional group

private def factName (facts : Facts) (clause : Option Syntax) (formula : Syntax) : ReadM FactLabel := do
  let some clause := clause | return (← fresh)
  let name ← if clause[4].isOfKind ``Arta.hypothesisPhrase then Arta.namedHypothesis clause[4] else pure clause[4].getId
  let phrase := if clause[4].isOfKind ``Arta.hypothesisPhrase then some (Arta.phraseWordsOf clause[4]) else none
  checkChosenName facts formula name
  let given := (← get).givenNames
  modify fun st => {st with givenNames := given.push name}
  return ⟨name, some given.size, phrase⟩

private def claimName (facts : Facts) (head : Syntax) : ReadM FactLabel :=
  factName facts ((optional head[2]).bind Arta.namingOfEnding?) head[0]

private def authoredClaim (formula : Written) : ReadM Written := do
  return if (← get).contextual then .authoredClaim formula else formula

private def binderWritten (source : String) (group : Arta.Binders.Group) : ReadM Written := do
  match group.domain with
  | .type ty => return .text (← sourceText source ty)
  | .pred _ "∈" side =>
    -- Whether `S` is a type or a collection, and so which object is introduced, is decided
    -- in context.
    modify fun state => { state with goalDependent := true }
    return .carrier (← sourceText source side)
  | _ => throwErrorAt group.ref (outsidePrototype .otherDomain)

private def sourceBinder (group : Arta.Binders.Group) : ReadM Name := do
  let written := group.names[0]!
  if let .pred _ "∈" _ := group.domain then
    let some position := written.raw.getPos? | fail written "a membership binder needs a source position"
    return membershipBinder written.getId position
  return written.getId

/-- A `Let`'s domain: as `binderWritten`, and for `Let x` with no type, the goal's,
which the contextual lowering supplies. -/
private def letBinderWritten (source : String) (group : Arta.Binders.Group) : ReadM Written := do
  match group.domain with
  | .none =>
    modify fun state => { state with goalDependent := true }
    return .goalBinderDomain
  | _ => binderWritten source group

/-- Both a single claim and a chain introduce their full conclusion before S41 or C9. -/
private def endContradiction (source : String) (facts : Facts) (ending : Syntax)
    (r : Reason) (label : FactLabel) (stated : Written) (j : Justification) : ReadM Proof := do
  let partners ← match Arta.endingContradictedList? ending with
    | some opponents => contradictedFacts source facts opponents
    | none => pure #[]
  return .have false r label stated j (showContradiction (.label label) partners)

private def afterComputedFact (label : FactLabel) (facts : Facts) (following : List Syntax) : ReadM Proof := do
  let state ← get
  let ticket : SuppositionContinuation := {
    label, following, facts, aliases := state.partAliases, hypotheses := state.inductionHypotheses }
  set {state with continuations := state.continuations.push ticket, goalDependent := true}
  return suppositionContinuationTicket state.continuations.size

private def closingFormula (ref ending : Syntax) (formula : Written) : Written :=
  if (Arta.endingOf ending).isNone then .bareEnding ref formula else formula

/-- The kinds of sentence that the proof of an indexed manuscript can have. `readMove` refuses every
other kind before it looks for a reading, so the summary of the indexed grammar
(`ArtaCore.Input.ModeM`) lists no sentence that the reader does not know, and leaves none out. -/
def indexedSentences : List SyntaxNodeKind :=
  [``Arta.generalSentence, ``Arta.claimMove, ``Arta.letSentence, ``Arta.defineSentence,
    ``Arta.supposeSentence, ``Arta.supposeContradiction, ``Arta.firstSuppose,
    ``Arta.converselySuppose, ``Arta.weClaim, ``Arta.chooseSentence, ``Arta.existSentence,
    ``Arta.eachChoose, ``Arta.takeSentence, ``Arta.sufficesSentence, ``Arta.operationSentence,
    ``Arta.enumeratedCases, ``Arta.caseSentence, ``Arta.inductionProduction,
    ``contextualInductionProduction, ``Arta.inductionSentence, ``Arta.strongInductionSentence,
    ``Arta.sizeInductionSentence, ``Arta.remarkSentence, ``formulaRemark, ``Arta.desiredFollows,
    ``Arta.completesSentence, ``Arta.isContradiction, ``Arta.contradictsSentence]

mutual
private partial def readBlock (source : String) (facts : Facts) (nodes : List Syntax) : ReadM Proof := do
  let node :: rest := nodes | throwError "pilot parser: empty proof block"
  let kind := node.getKind
  if kind == Arta.Blocks.scopedKind then
    let scopes := node :: rest
    let openers := scopes.map fun item => if item.isOfKind Arta.Blocks.scopedKind then item[0] else item
    let openers := openers.map fun opener =>
      if opener.isOfKind ``Arta.generalSentence then opener[2] else opener
    let openers := openers.map fun opener =>
      if opener.isOfKind ``Arta.suppositionProduction then opener[0] else opener
    if scopes.length == 2 && scopes.all (·.isOfKind Arta.Blocks.scopedKind) &&
        openers[0]!.isOfKind ``Arta.firstSuppose &&
        openers[1]!.isOfKind ``Arta.converselySuppose then
      let mut parts := #[]
      for (scope, index) in scopes.zipIdx do
        let rawOpener := scope[0]
        if rawOpener.isOfKind ``Arta.generalSentence then
          requirePlainReason rawOpener (← reason source facts rawOpener[1].getArgs)
        let opener := openers[index]!
        let (formula, clause) := if index == 0 then (opener[2], opener[3]) else (opener[3], opener[4])
        if index == 0 then requireConsumed opener [2, 3] [0, 1] else requireConsumed opener [3, 4] [0, 1, 2]
        let label ← factName facts (named clause) formula
        let proof ← readBlock source (facts.push (label, formula))
          (Arta.Blocks.itemsOf scope[1])
        parts := parts.push (← fresh, Proof.suppose label (.text (← sourceText source formula)) proof)
      modify fun state => {state with iffSplits := state.iffSplits.insert parts[0]!.1}
      return .split parts
    throwErrorAt node (outsidePrototype .scopedBlock)
  if kind == ``Arta.generalSentence then
    let r ← reason source facts node[1].getArgs
    return ← readMove source facts node[2] rest r
  else readMove source facts node rest {}

private partial def readMove (source : String) (facts : Facts) (node : Syntax)
    (rest : List Syntax) (r : Reason) : ReadM Proof := do
  let kind := node.getKind
  for (ref, chosen) in ← sentenceChosenNames node do
    checkChosenName facts ref ref.getId chosen (binds := false)
  if kind == ``Arta.casesSentence then
    -- Refused, with what to write where the subject is a proposition. Only the context shows whether
    -- it is, so the cases are left unread, for no complaint about them to come before this one.
    let message := Arta.casesOfPropositionMessage (← getEnv) source "We consider the cases" node[5]
    unless (← get).contextual do fail node message
    return .cases #[] ``Or.elim #[.refusedSubject (← sourceText source node[5]) message] none #[]
  unless indexedSentences.contains kind do throwErrorAt node (← outsideSentence node)
  if kind == ``contextualInductionProduction || kind == ``Arta.inductionProduction || kind == ``Arta.inductionSentence ||
      kind == ``Arta.strongInductionSentence || kind == ``Arta.sizeInductionSentence then
    requirePlainReason node r
    let facts := inductionFacts facts #[]
    let sentence := if kind == ``Arta.inductionProduction || kind == ``contextualInductionProduction then node[0] else node
    if (← get).contextual then
      let state ← get
      let index := state.tickets.size
      let ticket : InductionSyntaxTicket := {
        node := sentence
        following := rest
        facts := facts
        aliases := state.partAliases
        hypotheses := state.inductionHypotheses }
      set { state with tickets := state.tickets.push ticket }
      return inductionTicket index
    let plan ← readInduction sentence rest
    modify fun state => { state with inductions := state.inductions.push {
      sentence, eliminator := plan.eliminator, targets := #[plan.target] } }
    let mut arms := #[]
    for arm in plan.arms do
      let outer := consumeTargets facts #[plan.target]
      let scopedFacts ← armFacts outer sentence #[plan.target] arm.binders arm.hypotheses
      let body ← withInductionHypotheses outer arm.hypotheses <|
        -- The syntax-only pilot has no elaborated arm. Release reads use readInductionArm.
        readBlock source scopedFacts arm.sentences
      arms := arms.push (arm.caseName, arm.binders, body)
    if plan.generalized.isEmpty then
      return .cases #[plan.target] plan.eliminator #[] none arms
    return .casesFor #[plan.target] plan.generalized plan.eliminator #[] none arms
  if kind == ``Arta.claimMove then
    readChain source facts node[0] rest r
  else if kind == ``Arta.letSentence then
    requirePlainReason node r
    requireConsumed node [1] [0]
    let binding := node[1]
    -- `Let x = t` and `Let x : τ = t` define (`Arta.letDefinition?`, the
    -- syntax's own split,); a written type is read with its value.
    if let some (name, typed, value) := Arta.letDefinition? node then
      let extended ← enterVariable facts name name.getId (definition := true)
      let valueText ← sourceText source value
      let term ← match typed with
        | none => pure (Written.text valueText)
        | some (type, _) => pure (.typedDefinition (← sourceText source type) valueText)
      return .letDef name.getId term
        (← readBlock source extended rest)
    requireConsumed binding [0, 1] []
    -- An introduction has no obligation, so nothing follows its condition.
    requireConsumed binding[1] [0] []
    let groups := Arta.Binders.groupsOf binding[0]
    let #[g] := groups |
      throwErrorAt node (outsidePrototype .severalLetBinders)
    unless g.names.size == 1 || (!g.names.isEmpty && (g.domain matches .type _ | .pred _ "∈" _)) do
      throwErrorAt node (outsidePrototype .severalLetBinders)
    let mut scope := facts
    let mut binders := #[]
    for id in g.names do
      checkChosenName scope id id.getId (binds := false)
      let name ← match g.domain with
        | .pred .. => sourceBinder {g with names := #[id]}
        | _ => variableAloneTicket id.getId
      binders := binders.push (name, ← letBinderWritten source g)
      scope ← enterVariable scope id ((membershipBinder? name).map Prod.fst |>.getD name)
    let body : Proof ← match Arta.Binders.suchThat? binding with
      | none => readBlock source scope rest
      | some condition =>
        -- `Let B be such that φ` is `Let B`, then `Suppose φ`, which begins no contradiction.
        let label ← fresh
        let text ← sourceText source condition
        let written := Written.text text
        let ticket ← suppositionTicket
          { label, formula := written, marked := false, negatedGoal := false, taken := g.names.map (·.getId) }
        pure (.suppose ticket written (← readBlock source (scope.push (label, condition.raw)) rest))
    return binders.foldr (fun (name, domain) body => .let name domain body) body
  else if kind == ``Arta.defineSentence then
    requirePlainReason node r
    requireConsumed node [1] [0]
    let defn := node[1]
    unless defn.isOfKind ``Arta.defineTermSentence do throwErrorAt node (outsidePrototype .otherDefinition)
    requireConsumed defn [0, 1] []
    let name := defn[0].getId
    let extended ← enterVariable facts defn[0] name (definition := true)
    -- `Define x = t`, or `Define x : τ = t`, whose type the syntax splits off.
    let term ← match defn[1][0].getAtomVal.trimAscii.toString with
      | "=" => Written.text <$> sourceText source defn[1][1]
      | _ =>
        let some (type, "=", value) := Arta.splitTrailingRelation defn[1][1]
          | fail node "`Define x : τ` names a term only with its value, `Define x : τ = t`"
        pure (.typedDefinition (← sourceText source type) (← sourceText source value))
    return .letDef name term
      (← readBlock source extended rest)
  else if kind == ``Arta.supposeSentence then
    requirePlainReason node r
    -- a supposition has no obligation, so it takes no citation, justification or
    -- induction clause; its verb and `that` are words.
    requireConsumed node [0, 2] [1]
    if let some (first, others) := Arta.splitSuppositions node then
      return ← readMove source facts first (others.toList ++ rest) r
    let #[(formula, clause)] := Arta.supposedItemsOf node | fail node "empty supposition"
    -- `Now suppose p` and `Similarly, suppose p` suppose a case where the goal exposes no
    -- premise `p`, which the pilot does not read: they are read only as the
    -- hypothesis of the goal's implication.
    let caseVerb := ["Now", "now", "Similarly"].contains (Arta.firstAtom node[0])
    -- `Suppose not` is `Suppose, for a contradiction, that ¬G`; it names nothing.
    let negatedGoal := (bare formula).isIdent && (bare formula).getId == `not &&
      (← writtenLocal? facts `not).isNone
    if negatedGoal && (named clause).isSome then fail node "`Suppose not` names nothing"
    if negatedGoal && caseVerb then fail node "`Now suppose not` supposes no case"
    let label ← factName facts (named clause) formula
    let written := Written.text (← sourceText source formula)
    let otherwise? := if caseVerb then
        some (outsidePrototype .caseWithoutPremise)
      else none
    let ticket ← suppositionTicket { label, formula := written, marked := negatedGoal, negatedGoal, otherwise? }
    if negatedGoal && (← get).contextual then
      return .suppose ticket written (← afterComputedFact label facts rest)
    return .suppose ticket written (← readBlock source (facts.push (label, formula)) rest)
  else if kind == ``Arta.supposeContradiction then
    requirePlainReason node r
    requireConsumed node [6, 7] [0, 1, 2, 3, 4, 5]
    let label ← factName facts (named node[7]) node[6]
    let written := Written.text (← sourceText source node[6])
    let ticket ← suppositionTicket { label, formula := written, marked := true, negatedGoal := false }
    return .suppose ticket written (← readBlock source (facts.push (label, node[6])) rest)
  else if kind == ``Arta.weClaim then
    requireConsumed node [3, 4, 5] [0, 1, 2]
    let formula := node[3]
    let label ← factName facts (named node[4]) formula
    let body ← readBlock source facts (Arta.Blocks.itemsOf node[5])
    return .have false r label (← authoredClaim (.text (← sourceText source formula))) (.block body)
      (← readBlock source (facts.push (label, formula)) rest)
  else if kind == ``Arta.chooseSentence || kind == ``Arta.existSentence then
    requireConsumed node [1, 4, 5, 6, 7] [0, 2, 3]
    let groups := Arta.witnessGroups node[1]
    unless groups.size == 1 && groups[0]!.names.size == 1 do
      throwErrorAt node (outsidePrototype .severalChosen)
    let g := groups[0]!
    let membership := match g.domain with | .pred _ "∈" _ => true | _ => false
    if membership && !(← get).contextual then
      fail node "`Choose x ∈ D` is read in its context, where `D` is a type or a set"
    let extended ← enterVariable facts g.names[0]! g.names[0]!.getId
    let label ← factName extended (named node[5]) node[4]
    let reason ← reason source facts #[] (← citationItems node[6])
    return .choose (addReasons r reason) (← sourceBinder g) (← binderWritten source g)
      label (.text (← sourceText source node[4])) (← requiredJustification source facts node[7])
      (← readBlock source (extended.push (label, node[4])) rest)
  else if kind == ``Arta.isContradiction || kind == ``Arta.contradictsSentence then
    requirePlainReason node r
    unless rest.isEmpty do fail node "sentences follow a contradiction ending"
    if kind == ``Arta.isContradiction then
      requireConsumed node [] [0, 1, 2, 3]
      return showContradiction .this #[]
    requireConsumed node [2] [0, 1]
    return showContradiction .this (← contradictedFacts source facts node[2])
  else if kind == ``Arta.operationSentence then
    requirePlainReason node r
    requireConsumed node [0, 2] [1]
    let op := Arta.operationForm node[0]
    -- `Adding t to both sides`; `from both sides` belongs to `Subtracting`, and the elaborator
    -- reads the two slots differently (`Arta.operationCall?`).
    unless op.isOfKind ``Arta.operationUnary && op[0].getId == `Adding do
      throwErrorAt node (outsidePrototype .otherOperation)
    unless Arta.firstAtom op[2] == "to" do fail op[2] "Adding a term to both sides requires the preposition to"
    let subject := op[6][0]
    let operand ← if subject.isOfKind ``Arta.latestFact then do
        unless Arta.firstAtom subject[2] == "equation" do
          throwErrorAt subject (outsidePrototype .inequalityOperation)
        pure none
      else do
        let .inl reference ← cite source facts subject | fail subject "an operation cites a fact"
        pure (some reference)
    requireConsumed op [0, 1, 2, 6] [3, 4, 5]
    let chain := node[2]
    let operationLabel ← fresh
    let sectionText := Surface.additionFunction (← sourceText source op[1])
    -- the operation derives a fact, and its conclusion is an ordinary claim,
    -- read in full as any claim is (its citation, ending, range, `since`, naming and
    -- justification), whose justification must use the derived fact.
    return .have false {} operationLabel (.operationResult sectionText operand) (.operation sectionText operand)
      (← readChain source facts chain rest { facts := .only #[.label operationLabel] })
  else if kind == ``Arta.enumeratedCases then
    requireConsumed node [4, 5, 6, 7] [0, 1, 2, 3]
    let pair? := Arta.unjustifiedPair? node
    if let some (p, q) := pair? then
      -- In a context the second formula is read there (`lowerContextualProof`); without one, only
      -- its spelling says that it is the negation.
      unless (← get).contextual || polarity q == (true, syntaxKey p) do
        fail node[7] "missing justification"
    let arms := rest.takeWhile (·.isOfKind ``Arta.caseSentence)
    let after := rest.drop arms.length
    let #[p, q] := Arta.listedCases node | throwErrorAt node (outsidePrototype .otherCases)
    unless arms.length == 2 && after.isEmpty do fail node "pilot cases require exactly two terminal arms"
    let (first, second) := (← sourceText source p, ← sourceText source q)
    -- The sentence's reasons govern the side premise (the Cases rule checks `R J` there).
    let (stated, side) ← if pair?.isSome then
        pure (StatedCases.excludedMiddle first second,
          addReasons r { facts := .only #[], results := .only #[] },
          Justification.term s!"Classical.em ({first})")
      else pure (.justified first second,
        addReasons r (← reason source facts #[] (← citationItems node[6])),
        ← requiredJustification source facts node[7])
    let mut headings := #[]
    let mut bodies := #[]
    for arm in arms do
      for (ref, chosen) in ← sentenceChosenNames arm do
        checkChosenName facts ref ref.getId chosen (binds := false)
      requirePlainCase arm[1] .labeledCase
      requirePlainCase arm[2][1] .casePatterns
      requirePlainCase arm[2][2] .namedCase
      requirePlainCase arm[3] .caseWhere
      requireConsumed arm [2, 4] [0]
      let formula := arm[2][0]
      if headings.any (sameSyntax formula) then fail arm "repeated case heading"
      let label ← fresh
      let body ← readBlock source (facts.push (label, formula))
        (Arta.Blocks.itemsOf arm[4])
      headings := headings.push formula
      bodies := bodies.push (#[label], body)
    -- Preserve each written arm's proposition in its telescope. In particular,
    -- Ne and Not Eq are definitionally equal but quotations name exact facts.
    let written ← headings.mapM fun heading => return Written.text (← sourceText source heading)
    if (← get).contextual then
      -- Which formula each heading states is known only in the context (`matchHeadings`).
      return .cases #[] ``Or.elim (#[Written.statedCases stated] ++ written) (some side)
        (casesInOrder bodies (reversed := false))
    let places ← headings.mapM fun heading => do
      let some place := #[p, q].findIdx? (fun listed =>
          sameSyntax heading listed || polarity heading == polarity listed)
        | fail heading "case heading differs from the listed proposition"
      return place
    if places[0]! == places[1]! then fail arms[1]! "repeated case heading"
    let reversed := places[0]! == 1
    return .cases #[] ``Or.elim (if reversed then written.reverse else written) (some side)
      (casesInOrder bodies reversed)
  else if kind == ``Arta.eachChoose then
    requirePlainReason node r
    let prefixGroups := Arta.Binders.groupsOf node[0][2]
    unless prefixGroups.size == 1 && prefixGroups[0]!.names.size == 1 &&
        (Arta.Binders.suchThat? node[0][2]).isNone do
      throwErrorAt node (outsidePrototype .otherPointwise)
    match prefixGroups[0]!.domain with
    | .none => pure ()
    | _ => throwErrorAt node (outsidePrototype .pointwiseDomain)
    requireConsumed node [0, 2, 3, 4, 7, 8, 9] [1, 5, 6]
    let refs ← citationItems node[8]
    unless refs.size == 1 do throwErrorAt node (outsidePrototype .otherPointwise)
    let .inl (.label sourceName) ← cite source facts refs[0]!
      | fail refs[0]! "pointwise choice source must be a named fact"
    let tyGroup := node[4]
    unless tyGroup.getNumArgs == 1 do throwErrorAt node (outsidePrototype .otherPointwise)
    let relation := tyGroup[0][0].getAtomVal.trimAscii.toString
    unless relation == ":" || relation == "∈" do throwErrorAt node (outsidePrototype .otherPointwise)
    let valueTy := tyGroup[0][1]
    let name := node[2].getId
    let arg := Arta.eachArguments node
    unless arg.size == 1 do throwErrorAt node (outsidePrototype .otherPointwise)
    let binder := arg[0]!.getId
    unless binder == prefixGroups[0]!.names[0]!.getId do
      fail node "pointwise choice argument differs from the prefix binder"
    let extended ← enterVariable facts node[2] name
    discard <| enterVariable extended arg[0]! binder
    discard <| Arta.pointwiseText ⟨node[2]⟩ arg node[7]
    let property ← sourceText source node[7]
    let some pos := node[2].getPos? | fail node "a pointwise choice needs its source position"
    let range ← sourceText source valueTy
    let label ← fresh
    let pointwise ← fresh
    let witness ← requiredJustification source facts node[9]
    return .have false { facts := .only #[.label sourceName] } pointwise
      (.factType sourceName) witness <|
      .choose { facts := .only #[.label pointwise], results := .only #[``Arta.Rule.eachChoice] }
        (membershipBinder name pos) (.pointwiseRange (relation == "∈") range) label (.pointwiseProperty name binder sourceName property)
        (.term "Arta.Rule.eachChoice this")
        (← readBlock source (extended.push (label, .missing)) rest)
  else if kind == ``Arta.remarkSentence || kind == ``formulaRemark then
    requireConsumed node [2] [0, 1]
    let sentence := if kind == ``formulaRemark then (mkNode ``Arta.claimMove #[node[2]]).raw else node[2]
    let move := if Arta.isGeneralSentence sentence then (Arta.generalParts sentence).move else sentence
    if !move.isOfKind ``Arta.claimMove && Arta.isRemarkable sentence then
      throwErrorAt node (outsidePrototype .otherRemark)
    unless move.isOfKind ``Arta.claimMove && !rest.isEmpty do
      fail node "a remark states a claim and leaves the goal open"
    let .have _ reason label formula j tail ← readBlock source facts (sentence :: rest)
      | fail node "a remark states a claim and leaves the goal open"
    let stated := match formula with | .authoredClaim value => value | value => value
    return .have true (addReasons r reason) label stated j tail
  else if kind == ``Arta.desiredFollows || kind == ``Arta.completesSentence then
    unless rest.isEmpty do fail node "an explicit ending has following sentences"
    if kind == ``Arta.completesSentence then
      requireConsumed node [] [0, 1, 2, 3]
      checkBareCompletion node .completingSentence
      return .show r .currentGoal (.term "this")
    requireConsumed node [4, 5] [0, 1, 2, 3]
    let cited ← if node[4].getNumArgs == 0 then pure #[] else do
      let list := node[4][1]
      unless list[1].getArgs.isEmpty do fail list "a list of citations is joined with and"
      pure (Arta.citedListItems list[0])
    let reasons ← reason source facts #[] cited
    let j ← match Arta.justificationTerm node[5] with
      | some term => justification source facts term
      | none => pure (.term "this")
    return .show (addReasons r reasons) .currentGoal j
  else if kind == ``Arta.sufficesSentence then
    requireConsumed node [5, 6, 7] [0, 1, 2, 3, 4]
    let reasons ← reason source facts #[] (← citationItems node[6])
    return .suffices (addReasons r reasons) (.text (← sourceText source node[5]))
      (← requiredJustification source facts node[7]) (← readBlock source facts rest)
  else if kind == ``Arta.takeSentence then
    requirePlainReason node r
    unless (Arta.takenWitnesses node).size == 1 do
      throwErrorAt node (outsidePrototype .severalTaken)
    if (optional node[3]).isSome then
      throwErrorAt node (outsidePrototype .justifiedTake)
    requireConsumed node [1] [0]
    let term := node[1]
    let witness ← if namesWitness term then do
        if Arta.isHoleWitness term[2] then fail term "Take names its witness"
        pure (Written.namedWitness term[0].getId (← sourceText source term[2]))
      else do
        if Arta.isHoleWitness term then fail term "Take names its witness"
        pure (Written.text (← sourceText source term))
    return .take witness (← readBlock source facts rest)
  else throwErrorAt node (← outsideSentence node)

private partial def resolveSuppositionContinuation (source : String) (context : Context)
    (goal : Expr) (index : Nat) : ReadM Proof := do
  let state ← get
  let some ticket := state.continuations[index]?
    | throwError "pilot contextual reader: unresolved supposition continuation"
  if state.usedContinuations.contains index then
    throwError "pilot contextual reader: repeated supposition continuation"
  let some hypothesis := context.telescope.findFromUserName? ticket.label
    | throwError "pilot contextual reader: computed fact is absent"
  -- Use the established type for both a negated goal and a chain endpoint.
  let formula ← withReadingTelescope context.telescope <| PrettyPrinter.delab hypothesis.type
  modify fun current => { current with
    usedContinuations := current.usedContinuations.push index,
    partAliases := ticket.aliases, inductionHypotheses := ticket.hypotheses }
  let hooks : LoweringHooks ReadState := {
    induction := resolveContextualInduction source
    continuation := resolveSuppositionContinuation source
    supposition := suppositionAt
    reading := recordReading
    variableName := writtenVariable
    isIffSplit := fun name => return (← get).iffSplits.contains name }
  let raw ← withParserTelescope context.telescope <| readBlock source (ticket.facts.push (ticket.label, formula.raw))
    ticket.following
  let body ← lowerContextualProof hooks context goal raw
  modify fun current => { current with
    partAliases := state.partAliases, inductionHypotheses := state.inductionHypotheses }
  return body

private partial def readInductionArm (source : String) (outer facts : Facts) (sentences : List Syntax)
    (branch : InductionCaseContext) (context : Context) (hooks : LoweringHooks ReadState) : ReadM Proof := do
  let raw ← withArmTelescope branch <| withInductionHypotheses outer (ownedBranchHypotheses branch) do
    readBlock source facts sentences
  lowerContextualProof hooks (branch.bodyContext context) branch.goal raw

private partial def resolveContextualInduction (source : String) (context : Context)
    (goal : Expr) (index : Nat) : ReadM Proof := do
  let hooks : LoweringHooks ReadState := {
    induction := resolveContextualInduction source
    continuation := resolveSuppositionContinuation source
    supposition := suppositionAt
    reading := recordReading
    variableName := writtenVariable
    isIffSplit := fun name => return (← get).iffSplits.contains name }
  let state ← get
  let some ticket := state.tickets[index]?
    | throwError "pilot contextual reader: unresolved induction ticket"
  if state.usedTickets.contains index then
    throwError "pilot contextual reader: repeated induction ticket"
  modify fun state => { state with
    usedTickets := state.usedTickets.push index
    partAliases := ticket.aliases
    inductionHypotheses := ticket.hypotheses }
  let node := ticket.node
  let size := node.isOfKind ``Arta.sizeInductionSentence
  if node.isOfKind ``Arta.strongInductionSentence || size then
    let descriptor ← frozenInductionDescriptor context.interface ``Nat.strongRecOn
    let target := bare (if size then node[9] else node[5])
    let slot := if size then node[10] else node[6]
    let direct ← if !size && target.isIdent then do
        if let some declaration := context.telescope.findFromUserName? target.getId then
          if declaration.isLet then pure false
          else context.defeq declaration.type (mkConst ``Nat) |>.run' {}
        else pure false
      else pure false
    let (plan, targetName, generalized, annotation) :
        Option ExpressionInduction × Name × Array Name × Option GeneralizationEvidence ←
      if direct then do
        let (names, annotation) ← prepareGeneralization context source slot
        pure (none, target.getId, names, annotation)
      else do
        let (writtenName, expression) := if size then (Arta.sizeName? node |>.map Syntax.getId, target)
          else if target.isOfKind `«term_=_» && target[0].isIdent then
            (some target[0].getId, target[2]) else (none, target)
        let scope ← sentenceScope ticket.facts
        let plan ← if size then prepareSizeInduction context scope source expression writtenName slot goal
          else prepareExpressionInduction context scope source expression writtenName slot goal
        pure (some plan, plan.valueName, plan.generalized, plan.annotation)
    let computationRoots := plan.map (·.computationRoots) |>.getD {}
    let inside : Context := { context with telescope := (plan.map (·.telescope)).getD context.telescope }
    modify fun state => { state with inductions := state.inductions.push {
      sentence := node, eliminator := ``Nat.strongRecOn, targets := #[targetName], annotation, computationRoots } }
    let branch ← inductionCaseContext inside descriptor.declaration #[targetName] generalized #[] 0 #[targetName, `ih] goal
    let outer ← match plan with
      | some p => pure (ticket.facts.push (p.equationName, Syntax.missing))
      | none => pure (consumeTargets ticket.facts #[targetName])
    let facts ← armFacts outer node #[targetName] #[targetName, `ih] #[`ih]
    let body ← readInductionArm source outer facts ticket.following branch inside hooks
    let result := if generalized.isEmpty then
        Proof.cases #[targetName] ``Nat.strongRecOn #[] none #[(`ind, #[targetName, `ih], body)]
      else Proof.casesFor #[targetName] generalized ``Nat.strongRecOn #[] none #[(`ind, #[targetName, `ih], body)]
    modify fun current => { current with partAliases := state.partAliases, inductionHypotheses := state.inductionHypotheses }
    return plan.map (·.wrap result) |>.getD result
  let writtenTargets := (#[node[4]] ++ Arta.furtherTargetsOf node).map bare
  unless writtenTargets.all Syntax.isIdent do
    throwErrorAt node[4] (outsidePrototype .inductionTarget)
  let values ← writtenTargets.mapM fun target => do
    let some declaration := context.telescope.findFromUserName? target.getId
      | throwError "unknown Cases target {target.getId}"
    return declaration.toExpr
  let principle ← withReadingTelescope context.telescope <| readInductionPrinciple context.interface node[6] values
  unless writtenTargets.size == 1 && #[``Nat.recAux, ``Nat.rec].contains principle do
    let plan ← prepareGenericInduction context source node ticket.following goal (writtenTargets.map Syntax.getId) principle
    modify fun state => { state with inductions := state.inductions.push {
      sentence := node, eliminator := plan.descriptor.declaration.name,
      targets := plan.targets, annotation := plan.annotation } }
    let mut arms := #[]
    for item in plan.arms do
      let arm := item.arm
      let outer := consumeTargets ticket.facts plan.targets
      let facts ← armFacts outer item.source plan.targets arm.binders arm.hypotheses
      let body ← readInductionArm source outer facts arm.sentences item.context context hooks
      arms := arms.push (arm.caseName, arm.binders, body)
    modify fun current => { current with partAliases := state.partAliases, inductionHypotheses := state.inductionHypotheses }
    return if plan.generalized.isEmpty then
      .cases plan.targets plan.descriptor.declaration.name plan.parameters plan.side arms
    else .casesFor plan.targets plan.generalized plan.descriptor.declaration.name plan.parameters plan.side arms
  let descriptor ← frozenInductionDescriptor context.interface principle
  let (generalized, annotation) ← prepareGeneralization context source node[7]
  let plan ← readInduction (node.setArg 7 (mkNullNode #[])) ticket.following (some principle)
  let plan := { plan with generalized }
  modify fun state => { state with inductions := state.inductions.push {
    sentence := node, eliminator := plan.eliminator, targets := #[plan.target], annotation } }
  let mut arms := #[]
  for (arm, minor) in plan.arms.zipIdx do
    let branch ← inductionCaseContext context descriptor.declaration #[plan.target] plan.generalized #[] minor arm.binders goal
    let outer := consumeTargets ticket.facts #[plan.target]
    let facts ← armFacts outer node #[plan.target] arm.binders arm.hypotheses
    let body ← readInductionArm source outer facts arm.sentences branch context hooks
    arms := arms.push (arm.caseName, arm.binders, body)
  modify fun current => { current with partAliases := state.partAliases, inductionHypotheses := state.inductionHypotheses }
  return if plan.generalized.isEmpty then .cases #[plan.target] plan.eliminator #[] none arms
    else .casesFor #[plan.target] plan.generalized plan.eliminator #[] none arms

private partial def parseFormula (text : String) : ReadM Syntax := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok s => return s
  | .error e => throwError "pilot parser: generated formula is malformed: {e}"

private partial def readChain (source : String) (facts : Facts) (chain : Syntax)
    (rest : List Syntax) (r : Reason) : ReadM Proof := do
  requireConsumed chain [0, 1] []
  let chain := Arta.regroupChainShape (← getEnv) chain
  let head := chain[0]
  let first ← displayedFormula source head[0]
  let stated := match first with
    | .line text => Written.text text
    | .relate .. => Written.displayedFormula first
  -- A range (`for every`), a witness (`taking`) and `since p` are outside the pilot.
  requireConsumed head [0, 2, 3, 6] []
  checkEnding head[2]
  let steps := chain[1].getArgs
  if steps.isEmpty then
    let formula := head[0]
    let j ← requiredJustification source facts head[6]
    let r ← pure (addReasons r (← reason source facts #[] (← citationItems head[3])))
    if let some (ending, .contradiction) := Arta.endingOf head[2] then
      unless rest.isEmpty do fail head "sentences follow a contradiction ending"
      return ← endContradiction source facts ending r (← claimName facts head) stated j
    if rest.isEmpty then
      checkPartShow chain head[2]
      if ((optional head[2]).bind Arta.namingOfEnding?).isSome then discard <| claimName facts head
      return .show r (closingFormula head head[2] stated) j
    if (Arta.endingOf head[2]).isSome then fail head "an explicit ending has following sentences"
    let label ← claimName facts head
    let written ← authoredClaim stated
    return .have false r label written j
      (← readBlock source (facts.push (label, formula)) rest)
  if (Arta.endingOf head[2]).isSome then fail head "a chain continues after an explicit ending"
  if !rest.isEmpty && (Arta.endingOf steps.back![3]).isSome then
    fail steps.back! "an explicit chain ending has following sentences"
  let mut links := #[first.spelling]
  let mut js := #[← requiredJustification source facts head[6]]
  let mut reasons := #[← reason source facts #[] (← citationItems head[3])]
  for (step, index) in steps.zipIdx do
    unless step.isOfKind ``Arta.chainStep || step.isOfKind ``Arta.iffStep do fail step "unsupported chain link"
    -- A link's range and `since p` are outside the pilot.
    requireConsumed step [0, 1, 3, 4, 6] []
    let last := index + 1 == steps.size
    if let some name := (optional step[3]).bind Arta.namingOfEnding? then
      unless last do throwErrorAt name (outsidePrototype .intermediateName)
      if ((optional head[2]).bind Arta.namingOfEnding?).isSome then
        fail name "the composite claim already has a name"
    checkEnding step[3]
    if !last && (Arta.endingOf step[3]).isSome then
      fail step "a chain continues after an explicit ending"
    links := links.push s!"{← sourceText source step[0]} {← sourceText source step[1]}"
    js := js.push (← requiredJustification source facts step[6])
    reasons := reasons.push (← reason source facts #[] (← citationItems step[4]))
  let mut labels := #[]
  for _ in links do labels := labels.push (← fresh)
  let chainR : Reason := { facts := .only (labels.map Reference.label), results := .only #[] }
  let ending := Justification.closerSupplied `trans <|
    (Array.range labels.size).map fun index => .bvar (labels.size - 1 - index)
  let chainReading (entry : Option Nat) : Written := match first with
    | .line _ => entry.elim (.chainFormula links) (.chainEntry links)
    | .relate .. => .displayedChain first (links.extract 1 links.size) entry
  let aggregate := chainReading none
  let mut body := Proof.show chainR aggregate ending
  for idx in (List.range links.size).reverse do
    body := .have false reasons[idx]! labels[idx]!
      (if idx == 0 then stated else chainReading (some idx)) js[idx]! body
  -- The sentence's reasons cover the assembled chain term (O-Block).
  -- Each link keeps only its own reasons, including its `using` citations.
  let finalGroup := steps.back![3]
  let name := ((optional finalGroup).bind Arta.namingOfEnding?).orElse fun _ =>
    (optional head[2]).bind Arta.namingOfEnding?
  if let some (ending, .contradiction) := Arta.endingOf finalGroup then
    return ← endContradiction source facts ending r (← factName facts name head[0]) aggregate (.block body)
  if rest.isEmpty then
    checkPartShow chain finalGroup
    if name.isSome then discard <| factName facts name head[0]
    return .show r (closingFormula steps.back! finalGroup aggregate) (.block body)
  let label ← factName facts name head[0]
  return .have false r label (← authoredClaim aggregate) (.block body)
    (← if (← get).contextual then afterComputedFact label facts rest
       else readBlock source (facts.push (label, .missing)) rest)
end

private def loweringHooks (source : String) : LoweringHooks ReadState := {
  induction := resolveContextualInduction source
  continuation := resolveSuppositionContinuation source
  supposition := suppositionAt
  reading := recordReading
  variableName := writtenVariable
  isIffSplit := fun name => return (← get).iffSplits.contains name }


/-- Resume the proof grammar where the declaring frontend stopped reading
the heading. Both readers share the original source columns and byte offsets. -/
private def parseInHeadingScope (proofContext : Lean.Parser.ParserModuleContext) (closure : HeadingClosure)
    (source : String) : TermElabM (Except String Syntax) := do
  let input := Lean.Parser.mkInputContext source "<Arta>"
  let (heading, pos) ← closure.parsePrefix input.inputString
  let savedPrefix : Lean.Parser.Parser := { fn := fun _ state =>
    (heading.getArgs.foldl (fun s stx => s.pushSyntax stx) state).setPos pos }
  let grammar := Lean.Parser.node ``Arta.Theorems.resultHeading <| Arta.Theorems.withLineIndent
    (savedPrefix >> Lean.Parser.optional Arta.Theorems.proof)
  let parser := Lean.Parser.andthenFn Lean.Parser.whitespace grammar.fn
  let result := parser.run input proofContext (Lean.Parser.getTokenTable proofContext.env)
    (Lean.Parser.mkParserState input.inputString)
  if !result.allErrors.isEmpty then return .error (result.toErrorMsg input)
  unless input.atEnd result.pos do return .error ((result.mkError "end of input").toErrorMsg input)
  return .ok result.stxStack.back

/-- The host lexer requires normalized line endings. Translate its positions
back to the original bytes before any source slice is taken. -/
private def parseCommandBytes (source : String) (closure : Option HeadingClosure := none) : TermElabM Syntax := do
  let hasBom := source.startsWith "\uFEFF"
  let input := if hasBom then (source.drop 1).toString else source
  let hazards := ArtaCli.displayHazards (Lean.Parser.mkInputContext source "<Arta>")
  if let some hazard := hazards.toList.head? then
    throwError "pilot parser: line {hazard.pos.line}: {hazard.data}"
  -- The core has ten constructs; the dropped contradiction construct is not one of them.
  for line in source.splitOn "\n" do
    let word := line.trimAsciiStart.toString
    if ["suppose^contra", "supposeᶜᵒⁿᵗʳᵃ", "suppose^{contra}"].any (fun spelling => word.startsWith spelling) then
      throwError "pilot parser: suppose^contra is not a construct of the core, which has ten; \
        write `Suppose, for a contradiction, that p` or `Suppose not`, which elaborate to \
        suffices and suppose"
  let env ← getEnv
  let proofContext := {env, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls}
  let parsed ← match closure with
    | some closed => parseInHeadingScope proofContext closed input
    | none => pure <| Lean.Parser.runParserCategory env `command input
  let check (command : Syntax) := do
    if closure.isSome then checkWrittenTree source (command.setArg 5 .missing)
    else checkWrittenTree source command
  let command ← match parsed with
    | .ok command => pure command
    | .error error => throwError "pilot parser: {error}"
  let normalized := input.crlfToLf
  if !hasBom && normalized == source then
    check command
    return command
  let originalMap := FileMap.ofString input
  let normalizedMap := FileMap.ofString normalized
  let position := fun offset => (⟨(originalMap.ofPosition (normalizedMap.toPosition offset)).byteIdx +
    (if hasBom then "\uFEFF".utf8ByteSize else 0)⟩ : String.Pos.Raw)
  let substring := fun (text : Substring.Raw) =>
    { text with str := source, startPos := position text.startPos, stopPos := position text.stopPos }
  let information := fun
    | SourceInfo.original leading first trailing last =>
      SourceInfo.original (substring leading) (position first) (substring trailing) (position last)
    | SourceInfo.synthetic first last canonical =>
      SourceInfo.synthetic (position first) (position last) canonical
    | SourceInfo.none => SourceInfo.none
  let command := command.rewriteBottomUp fun
    | .node info kind args => .node (information info) kind args
    | .atom info value => .atom (information info) value
    | .ident info raw name resolved => .ident (information info) (substring raw) name resolved
    | .missing => .missing
  check command
  return command

private def parseTheoremBytes (source : String) (closure : Option HeadingClosure := none) : TermElabM Syntax := do
  let stx ← parseCommandBytes source closure
  authenticateFrozenReadings stx
  unless stx.isOfKind ``Arta.Theorems.resultHeading do
    throwError "pilot parser: input is not a theorem heading"
  unless stx[0].getArgs.all (·.getNumArgs == 0) do
    throwErrorAt stx[0] (outsidePrototype .headingModifiers)
  unless stx[3][1].getNumArgs == 0 do
    throwErrorAt stx[3][1] (outsidePrototype .headingUniverses)
  return stx

/-- Authenticate and extract the written heading before contextual body
lowering, so a heading mutation is diagnosed against the frozen theorem. -/
def parseStatement (source : String) (closure : Option HeadingClosure := none) : TermElabM Syntax := do
  return (← parseTheoremBytes source closure)[5]

/-- How a runner reads the heading of the library theorem `target` with
telescope `ctx`: in its module's import closure, leaving out its section
variables. -/
def theoremHeadingScope (target : Name) (ctx : Telescope) : TermElabM HeadingScope := do
  let closure ← theoremClosure target
  return { standing := ← standingLocals ctx (← closure.standing), closure := some closure }

/-- Resolve each standing phrase to the section variable that introduced it. For
an imported theorem the leading standing binders have the same names as those
section variables. The closure supplies their UIDs, the telescope their fvars. -/
private def standingFactPhrases (ctx : Telescope) (closure : Option HeadingClosure) :
    TermElabM (FVarIdMap (List String)) := do
  let mut result := {}
  if let some closure := closure then
    let used ← closure.standing
    discard <| standingLocals ctx used
    for v in used do
      if let some words := v.phrase then result := result.insert ctx.getFVarIds[v.index]! words
  else
    let phrases := Arta.Standing.standingPhrases.getState (← getEnv)
    for (uid, value) in (← readThe Term.Context).sectionFVars do
      if let some phrase := phrases.find? uid then
        if ctx.contains value.fvarId! then result := result.insert value.fvarId! phrase.words
  return result

/-- The `stated` screen of a heading's part where the caller gives no interface (the parser's
controls and the context-free scan; every runner gives one, and the reader's check applies):
no reference, and no identifier that names a fact of the telescope or a result. It does not
track the formula's own binders, so a binder named as a fact is refused here too. -/
private def statedPartScreen (text : String) : TermElabM Unit := do
  let .ok stx := Lean.Parser.runParserCategory (← getEnv) `term text | return
  for node in stx.topDown do
    if node.isOfKind `«term‹_›» || (node.isIdent && node.getId == `this) then
      throwError "parts: a heading's part is a stated formula, which holds no reference: {text}"
    if node.isIdent then
      if let some declaration := (← getLCtx).findFromUserName? node.getId then
        if !declaration.isLet && (← isProp declaration.type) then
          throwError "parts: a heading's part names the fact {node.getId}: {text}"
      else
        for (name, _) in (← resolveGlobalName node.getId) do
          if let some info := (← getEnv).find? name then
            if ← isProp info.type then
              throwError "parts: a heading's part names the result {name}: {text}"

/-- A stand-alone control has no declaring chapter. Its telescope starts with the
section variables, followed by the parameters its heading states. -/
private def controlHeadingScope (i : Interface) (statement : Syntax) (initial : Telescope) :
    TermElabM HeadingScope := do
  let locals := initial.getFVarIds
  let stated ← inHeadingContext initial do
    return (← (← screenHeading i statement).parameters).size
  let standing := (locals.extract 0 (locals.size - stated)).foldl (init := {}) fun ids id => ids.insert id
  return {standing}

/-- Both the parser and the surface check read computed parts from the original heading. -/
private def manuscriptPartPlan (source : String) (statement : Syntax) (blocks : Array Syntax)
    (initial : Telescope) (interface? : Option Interface) (closure : Option HeadingClosure) : TermElabM PartPlan := do
  -- The kinds the statement and the part headings are screened against before anything is
  -- elaborated (`ScreenedHeading`): the runner's interface, and otherwise the pilot's own.
  let env ← getEnv
  let kinds : Interface := match interface? with
    | some interface => interface
    | none => { ambient := env, signature := {}, base := {}, results := {}, rawKinds := pilotRawKinds }
  let screen : PartScreen := {
    interface := kinds
    read := fun text proposition elaborated => match interface? with
      | some interface =>
        (ArtaCore.readStated interface interface.signature initial text
          (if proposition then some (.sort .zero) else none) (formulaRoot := some proposition)).run' {generalizeOpenLevels := true}
      | none => do statedPartScreen text; pure elaborated }
  match closure with
  | some closed =>
    let input := if source.startsWith "\uFEFF" then (source.drop 1).toString else source
    closed.parts input.crlfToLf (blocks.map (·[0][2].getAtomVal)) initial.getFVars.size kinds
  | none => withEnv kinds.ambient <| planParts source (← screenHeading kinds statement) (blocks.map (·[0])) screen

/-- A canonical conjunction is already the goal. Other multipart proofs
introduce the aggregate under a sufficiency bridge. -/
private def PartPlan.directBinders (plan : PartPlan) : Option (Array Name) :=
  if plan.bridge.isEmpty then plan.aggregateBinders else none

private def PartPlan.bridgeBinders (plan : PartPlan) : Option (String × Array Name) :=
  if plan.bridge.isEmpty || plan.groups.size ≤ 1 then none
  else plan.aggregateBinders.map fun names => (plan.aggregate, names)

/-- Read all input bytes as one theorem command and translate its proof. Header
syntax is returned for the caller to check against the frozen theorem interface. -/
private def parseProofWithHeading (source : String) (position : Option (Interface × Expr))
    (closure : Option HeadingClosure) (verifiedBinders : Option (Array Name)) : TermElabM ParsedProof := do
  let position := position.map fun (i, g) => (withProseReading i, g)
  let stx ← parseTheoremBytes source closure
  let proofGroup := stx[6]
  unless proofGroup.getNumArgs == 1 do throwError "pilot parser: theorem has no proof"
  let proofSyntax := proofGroup[0]
  let multipart? := proofSyntax.find? (·.isOfKind ``Arta.ProofParts.blocks)
  let statement := stx[5]
  let hasParts := multipart?.isSome ||
    (Arta.Preamble.conclusionBody statement[1]).isOfKind ``Arta.LabelledLists.labelledBody
  -- An explicit ending on the preceding claim may consume the rest of its block.
  -- Recognize this sentence before lowering, outside quoted syntax and justifications.
  if let some ((ending, _) :: _) := proofSyntax.findStack?
      (fun node => !node.isQuot && !node.isOfKind ``Arta.justification)
      (·.isOfKind ``Arta.completesSentence) then
    if hasParts then throwErrorAt ending (outsidePrototype .completingSentence)
  let initial ← getLCtx
  -- A stand-alone contextual parse also needs the heading when a witness names
  -- its binder. Release callers have already verified it in the chapter worker.
  let declaredBinders ← match verifiedBinders, position with
    | none, some (i, goal) => do
      if !hasNamedWitness proofSyntax then
        pure none
      else
        let scope ← match closure with
          | some closed => pure {closure := some closed}
          | none => controlHeadingScope i statement initial
        some <$> verifiedHeadingBinders i statement initial goal scope
    | supplied, _ => pure supplied
  -- A heading's part written as a formula is `stated`: read by the reader,
  -- `readStated`, where the runner gives the interface, and otherwise screened by
  -- `statedPartScreen`.
  let plan? ← multipart?.mapM fun multipart =>
    manuscriptPartPlan source statement multipart[0].getArgs initial (position.map Prod.fst) closure
  let headingBinders := if hasNamedWitness proofSyntax then
    (plan?.bind PartPlan.directBinders) <|> declaredBinders
    else declaredBinders
  let partBinders := if hasNamedWitness proofSyntax then plan?.bind PartPlan.bridgeBinders else none
  let read : ReadM Proof := do
    let mut headingFacts : Facts := #[]
    for sentence in statement[0].getArgs do
      if sentence.isOfKind ``Arta.Preamble.supposeSentence || sentence.isOfKind ``Arta.Preamble.notedSentence then
        if sentence.isOfKind ``Arta.Preamble.notedSentence then
          throwError "a heading cannot note a fact; a noted fact in a preamble has no Arta elaboration"
        for item in sentence[2][0].getSepArgs do
          if let some clause := optional item[1] then
            headingFacts := headingFacts.push (← factName headingFacts (some clause) item[0], item[0])
    let mut names : NameSet := {}
    for sentence in statement[0].getArgs do
      if sentence.isOfKind ``Arta.Preamble.letSentence then
        for group in Arta.Binders.groupsOf sentence[1] do
          for name in group.names do names := names.insert name.getId
    -- The heading's own facts have now been identified in the frozen telescope.
    -- That telescope is the initial scope of the proof's first sentence.
    modify fun state => {state with initial, headingNames := names}
    if let (some multipart, some plan) := (multipart?, plan?) then
      let blocks := multipart[0].getArgs
      for block in blocks, indices in plan.groups do
        if let #[idx] := indices then
          let some pos := block[1].getTailPos? | fail block "part proof has no source end"
          modify fun state => {state with partEnds := state.partEnds.push (pos, plan.aliases[idx]!)}
      if blocks.size == 1 then
        return ← readBlock source headingFacts (Arta.Blocks.itemsOf (blocks[0]!)[1])
      let mut parts : Array (Name × Proof × Array (Name × String × Array Bool)) := #[]
      let mut facts := headingFacts
      for (block, index) in blocks.zipIdx do
        let formula ← parseFormula plan.groupFormulas[index]!
        let body ← readBlock source facts (Arta.Blocks.itemsOf block[1])
        let name ← if plan.groups[index]!.size == 1 then
          pure (Name.mkSimple plan.names[(plan.groups[index]!)[0]!]!) else fresh
        let mut aliases := #[]
        if plan.groups[index]!.size == 1 then
          discard <| enterSentenceBinder (← sentenceScope facts) block[0] name
          facts := facts.push (name, formula)
        else
          for (partIndex, position) in plan.groups[index]!.zipIdx do
            let partName := Name.mkSimple plan.names[partIndex]!
            let text := plan.formulas[partIndex]!
            discard <| enterSentenceBinder (← sentenceScope facts) block[0] partName
            facts := facts.push (partName, ← parseFormula text)
            let selector := (Array.replicate position true) ++
              (if position + 1 < plan.groups[index]!.size then #[false] else #[])
            aliases := aliases.push (partName, text, selector)
        for partIndex in plan.groups[index]! do
          let canonical := Name.mkSimple plan.names[partIndex]!
          let mappings := plan.aliases[partIndex]!.map fun writtenAlias =>
            (Name.mkSimple (normalizePartDescriptor writtenAlias), canonical)
          modify fun state => { state with partAliases := state.partAliases ++ mappings }
        parts := parts.push (name, body, aliases)
      let rec splitParts (parts : List (Name × Proof × Array (Name × String × Array Bool))) : ReadM Proof := do
        match parts with
        | [] => throwError "parts: empty partition"
        | [(_, proof, _)] => return proof
        | (name, proof, aliases) :: remaining =>
          let mut tail ← splitParts remaining
          for (aliasName, text, selector) in aliases.reverse do
            tail := .have true {} aliasName (.text text) (.bridge (.fact (.label name) selector)) tail
          let tailName ← match remaining with
            | [(name, _, _)] => pure name
            | _ => fresh
          return .split #[(name, proof), (tailName, tail)]
      let partition ← splitParts parts.toList
      if plan.bridge.isEmpty then return partition
      return .suffices {} (.text plan.aggregate) (.term plan.bridge) partition
    readBlock source headingFacts (Arta.Blocks.itemsOf proofGroup[0])
  let action : ReadM Proof := do
    let proof ← read
    let proof ← if let some (interface, goal) := position then
        -- The walk is untrusted and produces no derivation: it supplies the universe
        -- instances of its own readings, and the core rereads every formula with records.
        let context ← (readingContext interface initial).withProofBinders ⟨proof, headingBinders, partBinders⟩ goal
        lowerContextualProof (loweringHooks source)
          {context with produceUniverses := true, suggestPartWitness := plan?.any (·.restatedWitness)} goal proof
      else pure proof
    if containsInductionTicket proof || (← get).usedTickets.size != (← get).tickets.size ||
        (← get).usedContinuations.size != (← get).continuations.size then
      throwError "pilot contextual reader: contextual ticket escaped total lowering"
    return proof
  let registered := position.map fun (i, _) => i.closers.map (·.name)
  let (proof, state) ← action.run {
    standingPhrases := ← standingFactPhrases initial closure
    contextual := position.isSome, hasParts, proofEnd := proofSyntax.getTailPos?, closerNames := registered.getD ({} : ReadState).closerNames }
  for (given, index) in state.givenNames.zipIdx do
    unless state.citedNames.contains index do
      throwError "pilot parser: no sentence cites the name {given}"
  let (proof, bindings) ← finalizeSurfaceBindings state.variablesAlone state.suppositions state.readings proof state.iffSplits
  let inductions ← attachInductionPaths proof state.inductions
  return {
    source, inductions, membershipPaths := bindings.memberships, citations := state.citations
    theoremName := stx[3][0].getId
    statement := statement
    statementText := ← sourceText source statement
    proof := ⟨proof, headingBinders, partBinders⟩
    sentenceCount := (Arta.Blocks.sentencesOf proofGroup[0]).length
    syntaxTree := stx
    sentences := (Arta.Blocks.sentencesOf proofGroup[0]).toArray
    contradictions := bindings.contradictions
    iffPaths := bindings.iffPaths
    variablesAlone := bindings.variablesAlone
  }

/-- Parse a proof in its supplied position. A named witness requires the
heading's own binder names even when this parser is called directly. -/
def parseProof (source : String) (position : Option (Interface × Expr) := none)
    (closure : Option HeadingClosure := none) : TermElabM ParsedProof :=
  parseProofWithHeading source position closure none

/-- Read the heading in the theorem's declaration scope before reading its proof. -/
def parseManuscript (i : Interface) (source : String) (goal : Expr) (scope : HeadingScope) :
    TermElabM ParsedProof := do
  let names ← verifiedHeadingBinders i (← parseStatement source scope.closure) (← getLCtx) goal scope
  withCurrHeartbeats <| parseProofWithHeading source (some (i, goal)) scope.closure (some names)

/-- Refuse a manuscript whose first line is not the reviewed heading's: its kind, number, name and
title say what is proved, and the statement's comparison (`verifyHeading`) sees none of them. -/
def ParsedProof.verifyFirstLine (parsed : ParsedProof) (scope : HeadingScope) : TermElabM Unit := do
  let some closure := scope.closure | throwError "heading: the reviewed heading is not at hand"
  let some heading := Arta.Theorems.Heading.ofSyntax? parsed.syntaxTree
    | throwError "heading: the manuscript has no heading"
  let reviewed ← closure.firstLine
  unless heading.firstLine == reviewed do
    throwErrorAt heading.word "the heading reads `{heading.firstLine}`, and the reviewed theorem's \
      reads `{reviewed}`"

/-- Bind the oracle's checks to the written Let/Choose at its original byte
position. Generated collection and property strings are never inputs here. -/
def sourceBinders (parsed : ParsedProof) (command : Syntax) : TermElabM (Array SourceBinder) := do
  let mut found := #[]
  for node in command[6].topDown do
    if node.isOfKind ``Arta.eachChoose then
      let fn := node[2]
      let some pos := fn.getPos? | throwError "source binder: missing pointwise choice position"
      let [(_, path)] := parsed.membershipPaths.toList.filter (·.1 == pos.byteIdx)
        | throwError "source binder: missing or repeated pointwise choice"
      let #[index] := Arta.eachArguments node | throwError "source binder: expected one index"
      let #[cited] ← (citationItems node[8]).run' {} | throwError "source binder: expected one universal fact"
      let named := if cited.isOfKind ``Arta.citedTerm then cited[0] else cited
      let fact := (Arta.Numbering.hypothesisPhrase? named).map Arta.Numbering.phraseIdentifier |>.getD named.getId
      let point : PointwiseBinder := {index := index.getId, fact, membership := node[4][0][0].getAtomVal.trimAscii == "∈"}
      found := found.push {
        path, name := fn.getId, collection := ← sourceText parsed.source node[4][0][1],
        pointwise := some point, property := some (← sourceText parsed.source node[7])}
      continue
    let choose := node.isOfKind ``Arta.chooseSentence || node.isOfKind ``Arta.existSentence
    unless choose || node.isOfKind ``Arta.letSentence do continue
    if !choose && (Arta.letDefinition? node).isSome then continue
    let groups := if choose then Arta.witnessGroups node[1] else Arta.Binders.groupsOf node[1][0]
    for group in groups do
      let .pred _ "∈" collection := group.domain | continue
      for binder in group.names do
        let some position := binder.raw.getPos? | throwError "source binder: missing byte position"
        let [(_, path)] := parsed.membershipPaths.toList.filter (·.1 == position.byteIdx)
          | throwError "source binder: missing or repeated path for {binder}"
        let property ← if choose then some <$> sourceText parsed.source node[4] else pure none
        found := found.push {path, name := binder.getId, collection := ← sourceText parsed.source collection, property}
  unless found.size == parsed.membershipPaths.size do throwError "source binder: unclaimed core path"
  return found

/-- Prepare the fuzzer's source observations once for the original theorem bytes. -/
def sourceBinderOracle (i : Interface) (parsed : ParsedProof) (scope : HeadingScope) :
    TermElabM (Array CheckedJudgment → TermElabM Unit) := do
  let actual ← parseTheoremBytes parsed.source scope.closure
  return verifySourceBinders i (← sourceBinders parsed actual)

/-- Reparse the original theorem command and check annotation origins against
its actual induction clauses, after the independent core/kernel derivation. -/
def checkedParsedProof (interface : Interface) (initial : Telescope) (parsed : ParsedProof)
    (judgments : Array CheckedJudgment) (forbidden : Signature := {})
    (scope : HeadingScope := {}) : TermElabM Proof := do
  let actual ← parseCommandBytes parsed.source scope.closure
  authenticateFrozenReadings actual
  let some root := judgments.find? fun j => j.path.isEmpty && j.rule == parsed.proof.tree.ruleName
    | throwError "surface check: missing checked proof at the heading"
  let names ← verifiedHeadingBinders interface actual[5] initial root.goal scope
  if hasNamedWitness actual[6] then
    let multipart? := actual[6].find? (·.isOfKind ``Arta.ProofParts.blocks)
    let plan? ← multipart?.mapM fun multipart => inHeadingContext initial do
      manuscriptPartPlan parsed.source actual[5] multipart[0].getArgs initial (some (withProseReading interface)) scope.closure
    let direct := plan?.bind PartPlan.directBinders
    let used := parsed.proof.headingBinders.getD (binderNames (anonymousBinders root.goal))
    unless used == direct.getD names do throwError "surface check: the proof's binder names differ from its heading"
    unless parsed.proof.partBinders == plan?.bind PartPlan.bridgeBinders do
      throwError "surface check: the proof's binder names differ from its parts"
  for path in parsed.iffPaths do
    let some split := judgments.find? fun j => j.path == path && j.rule == "Split"
      | throwError "surface check: missing Split for scoped sibling suppositions at {path}"
    let context := readingContext interface split.telescope
    unless (← context.whnf split.goal |>.run' {}).isAppOfArity ``Iff 2 do
      throwError "scoped sibling suppositions require an iff goal"
  if NativeOracle.artaCore.compareNative.get (← getOptions) then
    verifySourceBinders interface (← sourceBinders parsed actual) judgments
  -- A proof names only binders its text declares, or the section declares: it is read under
  -- the heading's telescope, where every other parameter has a name no text can write.
  let named ← headingTelescope interface actual[5] initial scope.standing scope.closure
  unless (initial.foldl (init := #[]) fun ns d => ns.push d.userName) ==
      (named.foldl (init := #[]) fun ns d => ns.push d.userName) do
    throwError "surface check: the proof is not read under the names its heading gives the theorem's binders"
  let mut sentences := #[]
  for node in actual.topDown do
    if node.isOfKind ``Arta.inductionSentence || node.isOfKind ``Arta.strongInductionSentence ||
        node.isOfKind ``Arta.sizeInductionSentence then sentences := sentences.push node
  unless sentences.size == parsed.inductions.size do
    throwError "surface induction: original induction sentences and translated nodes differ"
  for sentence in sentences do
    let matching := parsed.inductions.filter fun item =>
      item.sentence.getPos? == sentence.getPos? && item.sentence.getTailPos? == sentence.getTailPos? &&
        item.sentence.getKind == sentence.getKind
    unless matching.size == 1 do
      throwError "surface induction: original induction sentence is missing or repeated in translation"
  let proof ← checkedSurfaceProof parsed.proof judgments parsed.contradictions interface.equations
    parsed.variablesAlone parsed.restatements
  validateInductionSurface interface parsed.source parsed.proof parsed.inductions judgments forbidden actual sentences
  return proof

/-- Check the original source and its surface premises against the artifact judgments. -/
def validateParsedSurface (interface : Interface) (initial : Telescope) (parsed : ParsedProof)
    (judgments : Array CheckedJudgment) (forbidden : Signature := {})
    (scope : HeadingScope := {}) : TermElabM Unit := do
  discard <| checkedParsedProof interface initial parsed judgments forbidden scope

/-- `validateParsedSurface` for a control whose hand-built telescope stands for its
section's variables, as a book's `Throughout` would: the binders before those its
heading states. A control has no library declaration from which `sectionVariables`
could read where its binders come from; the runners use that, never this. -/
def validateControlSurface (interface : Interface) (initial : Telescope) (parsed : ParsedProof)
    (judgments : Array CheckedJudgment) (forbidden : Signature := {}) : TermElabM Unit := do
  validateParsedSurface interface initial parsed judgments forbidden (← controlHeadingScope interface parsed.statement initial)

end ArtaCore.Input.Parser
