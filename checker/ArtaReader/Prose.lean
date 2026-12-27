import ArtaReader.Spelling
import ArtaReader.ReadText
import ArtaReader.Structure
import ArtaReader.ProseDefinition
import ArtaReader.ProseReason
import ArtaReader.ProseLabels
import ArtaReader.ProsePhrases

/-!
# Strict prose in visible ArtaReader text

These migration findings are warnings in `arta-lean check` by default. Strict mode also
rejects them during elaboration. Justifications and syntax quotations are not reader text.
-/

namespace Arta.Prose

open Lean Elab Command

register_option arta.prose.strict : Bool := {
  defValue := false
  descr := "reject the strict prose migration findings in visible ArtaReader text"
}

/-- Independently countable prose findings and reader notes. -/
inductive Rule where
  | visibleFalse
  | bareClosing
  | libraryLaw
  | definitionHypothesis
  | statementLabel
  | leanPredicate
  | namedCondition
  | phraseCollision
  deriving BEq

def Rule.message : Rule → String
  | .visibleFalse => "prose: visible False; state the contradiction in words, or state what is impossible"
  | .bareClosing => "prose: desired-result closing has no written reason; cite its reasons or state what has been shown"
  | .libraryLaw => "prose: library law, no reason in words"
  | .definitionHypothesis => "prose: By definition hides a hypothesis; write Because p, q with p as stated, or That is, q after that fact"
  | .statementLabel => "prose: label in a theorem statement; omit the proof name and restate the hypothesis where it is used"
  | .leanPredicate => "prose: predicate has a phrase; use its declared phrase"
  | .namedCondition => "prose: named condition; check that the source names this hypothesis"
  | .phraseCollision => "prose: phrase collision; phrase does not parse in this scope"

/-- Exempt wrappers, named conditions and unresolvable phrase collisions remain visible to the
census without becoming warnings or errors. -/
def Rule.isError : Rule → Bool
  | .libraryLaw | .namedCondition | .phraseCollision => false
  | _ => true

structure Finding where
  ref : Syntax
  rule : Rule
  strict : Bool
  phrase? : Option Phrases.Phrase := none
  /-- The namespace whose `open` brings the phrase into scope, when the file has not opened it. -/
  opens? : Option Name := none
  /-- `open ns hiding id` clauses needed to clear colliding phrases from other opened namespaces. -/
  hidings : Array (Name × Name) := #[]

def Finding.message (finding : Finding) : String :=
  let phraseSuffix := (finding.phrase?.map fun phrase =>
    s!" `{phrase.text}` ({phrase.constant})").getD ""
  let openSuffix := if finding.rule == .phraseCollision then "" else
    (finding.opens?.map fun ns => s!", which `open {ns}` brings into scope").getD ""
  let hidingSuffix := if finding.rule == .phraseCollision || finding.hidings.isEmpty then "" else
    let clauses := ", ".intercalate (finding.hidings.toList.map fun (ns, short) =>
      s!"`open {ns} hiding {short}`")
    s!", with {clauses}"
  finding.rule.message ++ phraseSuffix ++ openSuffix ++ hidingSuffix

/-- A scoped setting of this Boolean option, with its body. Read the written value rather
than flattening away its scope; Lean has already checked that the setting is well typed. -/
def scopedStrict? (stx : Syntax) : Option (Bool × Syntax) := do
  let (setting, body) ←
    if stx.isOfKind ``Lean.Parser.Command.in &&
        stx[0].isOfKind ``Lean.Parser.Command.set_option then some (stx[0], stx[2])
    else if stx.isOfKind ``Lean.Parser.Term.set_option ||
        stx.isOfKind ``Lean.Parser.Tactic.set_option then some (stx, stx.getArgs.back!)
    else none
  guard (setting[1].getId == `arta.prose.strict)
  let strict ← match firstAtom setting[3] with
    | "true" => some true
    | "false" => some false
    | _ => none
  return (strict, body)

/-- Each part of `stx` that gives up strict prose for what stands after its `in`, where strict prose is in
force; `strict` tells whether it is around `stx`. -/
partial def strictGivenUp (strict : Bool) (stx : Syntax) : Array Syntax :=
  match scopedStrict? stx with
  | some (now, body) => (if strict && !now then #[stx] else #[]) ++ strictGivenUp now body
  | none => stx.getArgs.flatMap (strictGivenUp strict)

/-- The justification is one imported theorem applied to the statement's variables.
Implicit type and instance arguments may be synthesized; explicit arguments must be variables,
never computations, extracted fields, or proofs assembled by another law. -/
def isLibraryApplication (term : Spelling.Elaborated) : IO Bool :=
  term.ctx.runMetaM term.info.lctx do
    let proof ← instantiateMVars term.info.expr
    let .const name _ := proof.getAppFn | return false
    let env ← getEnv
    unless (env.getModuleIdxFor? name).isSome do return false
    let some (.thmInfo _) := env.find? name | return false
    let mut type ← Meta.inferType proof.getAppFn
    for arg in proof.getAppArgs do
      let .forallE _ _ body bi ← Meta.whnf type | return false
      let synthesizedParameter := !bi.isExplicit && (bi.isInstImplicit ||
        (← Meta.whnf (← Meta.inferType arg)).isSort)
      unless synthesizedParameter do
        unless arg.isFVar do return false
        let decl ← arg.fvarId!.getDecl
        -- Local definitions are proof steps, rather than variables of the statement.
        if decl.isLet then return false
      type := body.instantiate1 arg
    return true

/-- Lower declarations under command wrappers, without descending into their proof terms. -/
partial def loweredDeclarations (env : Environment) (node : Syntax) : Array Theorems.Lowered :=
  let lowered := Theorems.lower env node
  if Spelling.isQuotation node then #[]
  else if !lowered.isEmpty then
    let isTheorem := match Theorems.Heading.ofSyntax? node with
      | some heading => match heading.kind with
        | .definition | .conjecture => false
        | _ => true
      | none => (Theorems.declaration node)[1].isOfKind ``Lean.Parser.Command.theorem
    if isTheorem then lowered.filter (fun declaration => match declaration.role with
      | .result => true
      | .auxiliary => false) else #[]
  else node.getArgs.flatMap (loweredDeclarations env)

/-- Only a chunk's entire one-sentence proof can be a bare library-law wrapper.
The shared declaration lowering and block reader ensure no extra tactic is overlooked. -/
def libraryLawClosings (stx : Syntax) : CommandElabM (Array Syntax) := do
  let env ← getEnv
  unless (Prerequisites.libraryKindOf env).any (·.isChunk) do return #[]
  let elaborated := Spelling.elaborations (← IO.wait (← getInfoState).substituteLazy).trees
  let mut found := #[]
  for declaration in loweredDeclarations env stx do
    let some block := declaration.block? | continue
    let [sentence] := Blocks.sentencesOf block | continue
    unless isSentenceSyntax env sentence do continue
    let #[just] := justificationsIn sentence | continue
    let some range := Spelling.rangeOf? just[1] | continue
    unless ← (elaborated.getD range #[]).anyM (fun term => liftM (isLibraryApplication term)) do continue
    found := found.push sentence
  return found

/-- The release exceptions apply only to the stated regions, never to proof sentences. -/
def phraseException (term : Spelling.Elaborated) (hypothesis conclusion : Bool) : IO Bool :=
  term.ctx.runMetaM term.info.lctx do
    let decl := term.ctx.parentDecl?.getD .anonymous
    let expr := (← instantiateMVars term.info.expr).consumeMData
    return (conclusion && ((decl == `Arta.Almanac.Calculus.interval_integrable_add &&
        expr.getAppFn.isConstOf `IntervalIntegrable) ||
      (decl == `Arta.Almanac.Measure.integrable_add &&
        expr.getAppFn.isConstOf `MeasureTheory.Integrable))) ||
    (hypothesis && expr.getAppFn.isConstOf `Disjoint &&
      #[`Arta.Almanac.Measure.measure_disjoint_union,
        `Arta.Almanac.Measure.measure_countable_union].contains decl)

/-- Every check sees the same authored occurrence and its exact elaborations. Children
are indices into the view, in postorder; no source containment inference is needed. -/
structure DefinitionView where
  accepted : ProseDefinition.Accepted
  reason : ProseReason.Resolved

structure ReaderNode where
  ref : Syntax
  strict : Bool
  visible : Bool
  hypothesis : Bool
  conclusion : Bool
  predicateExempt : Bool
  naming : Bool
  libraryLaw : Bool
  reason : ProseReason.Parsed
  resolved : Array ProseReason.Resolved
  definitions : Array DefinitionView
  formulas : Array Spelling.Elaborated
  identifiers : Array Spelling.Elaborated
  children : Array Nat
  deriving Inhabited

structure ReaderView where
  nodes : Array ReaderNode := #[]
  deriving Inhabited

/-- Native reason contexts are recorded at resolution and obligation discharge, rather
than recovered from overlapping tactic spans. -/
structure ReasonReading where
  ref : Syntax
  ctx : ContextInfo
  reading : CitationReading

def reasonReadings (trees : PersistentArray InfoTree) : Array ReasonReading :=
  trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofCustomInfo custom =>
        match custom.value.get? CitationReading with
        | some reading => found.push { ref := custom.stx, ctx, reading }
        | none => found
      | _ => found

/-- Build the reader view once, for both ordinary and freshly parsed text. Quotations and
justifications never cross this boundary; scoped options and naming regions do. -/
partial def readerView (stx : Syntax) : CommandElabM ReaderView := do
  let env ← getEnv
  let sentence := Spelling.isSentence (NameSet.ofList (sentenceFormKinds env))
  let trees := (← IO.wait (← getInfoState).substituteLazy).trees
  let readings := Spelling.functionReadings trees
  let definitions := ProseDefinition.accepted trees
  let reasons := reasonReadings trees
  let laws ← libraryLawClosings stx
  let mut view : ReaderView := {}
  for text in ← ReadText.textsOf stx trees do
    let (_, next) ← (go env sentence readings definitions reasons laws {} false false
      (arta.prose.strict.get text.options) text.isLater false false text.isLater text.stx).run view
    view := next
  return view
where
  go (env : Environment) (sentence : Syntax → Bool)
      (readings : Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Spelling.Elaborated))
      (accepted : Array ProseDefinition.Accepted) (reasons : Array ReasonReading)
      (laws : Array Syntax) (inherited : ProseReason.Parsed) (libraryLaw : Bool)
      (ownedMove strict visible hypothesis conclusion naming : Bool) (stx : Syntax) :
      StateT ReaderView CommandElabM (Option Nat) := do
    if Spelling.isQuotation stx || stx.isOfKind ``justification then return none
    if let some (strict, body) := scopedStrict? stx then
      return ← go env sentence readings accepted reasons laws inherited libraryLaw ownedMove strict visible hypothesis conclusion naming body
    let libraryLaw := libraryLaw || laws.any (Syntax.eqWithInfo · stx)
    let visible := visible || sentence stx || Spelling.topLevelKinds.contains stx.getKind
    let hypothesis := hypothesis || stx.isOfKind ``Preamble.supposeSentence
    let conclusion := conclusion || stx.isOfKind ``Preamble.conclusion
    let naming := naming || ProseLabels.namingRegion stx
    let own := if sentence stx || stx.isOfKind ``claimHead ||
        accepted.any (fun reading => Syntax.eqWithInfo reading.ref stx) then
        ProseReason.parse env sentence stx
      else {}
    let mut common := if isGeneralSentence stx || (sentence stx && !ownedMove) then own
      else inherited
    let mut reason : ProseReason.Parsed := if stx.isOfKind ``claimHead ||
        stx.isOfKind ``desiredFollows then
        { roots := common.roots ++ own.roots, items := common.items ++ own.items,
          explicit := common.explicit || own.explicit,
          definition := common.definition || own.definition }
      else common
    let mut resolved := #[]
    for reading in reasons do
      unless Syntax.eqWithInfo reading.ref stx do continue
      let parsed := { reason with items := reading.reading.citations }
      let native ← liftM <| ProseReason.resolveIn reading.ctx reading.reading.lctx parsed
        reading.reading.localInstances (native := true) (origins := reading.reading.origins) (goal? := some reading.reading.goal)
      resolved := resolved.push native
      reason := { reason with explicit := reason.explicit || native.parsed.explicit }
    if isGeneralSentence stx || (sentence stx && !ownedMove) then
      common := { common with explicit := reason.explicit }
    let mut definitions := #[]
    for reading in accepted do
      unless Syntax.eqWithInfo reading.ref stx do continue
      -- Native citations belong to this obligation, never to a neighbouring link.
      let selectors := own.items.filter fun item =>
        item.isOfKind ``citedEquationAbove || item.isOfKind ``inductionHypotheses
      let parsed := { own with items := reading.reading.citations ++ selectors }
      let definitionReason ← liftM <| ProseReason.resolveIn reading.ctx reading.reading.lctx parsed
        reading.reading.localInstances (native := true)
      definitions := definitions.push { accepted := reading, reason := definitionReason }
    let children ← stx.getArgs.filterMapM fun child =>
      let move := isGeneralSentence stx && Syntax.eqWithInfo child (generalParts stx).move
      let inherited := if isGeneralSentence stx && !move then {} else common
      go env sentence readings accepted reasons laws inherited libraryLaw move strict visible hypothesis conclusion naming child
    let formulas := match stx.getPos?, stx.getTailPos? with
      | some start, some stop => if !stx.isAtom then readings.getD (start, stop) #[] else #[]
      | _, _ => #[]
    let formulas ← (formulas.filter fun term => Syntax.structRangeEq term.info.stx stx).mapM fun term => do
      let expr ← liftM <| term.ctx.runMetaM term.info.lctx <| instantiateMVars term.info.expr
      return { term with info := { term.info with expr } }
    -- An authored occurrence belongs to its native declaration even when another
    -- elaboration snapshot predates the declaration context.
    let predicateExempt ← formulas.anyM fun term =>
      liftM (phraseException term hypothesis conclusion)
    let index := (← get).nodes.size
    let node : ReaderNode := {
      ref := stx
      strict
      visible
      hypothesis
      conclusion
      predicateExempt
      naming
      libraryLaw
      reason
      resolved
      definitions
      formulas
      identifiers := Spelling.authoredIdentifiers stx readings
      children
    }
    modify fun view => { view with nodes := view.nodes.push node }
    return some index

/-- A desired-result reference is opaque even when its elaborated goal is False. Metadata
propagates through transparent elaboration; it never changes the kernel's proposition. -/
partial def visibleFalseExpr (expr : Expr) : Bool :=
  if (annotation? `arta.desiredResult expr).isSome ||
      (annotation? `arta.currentResult expr).isSome then false
  else match expr with
  | .mdata _ body => visibleFalseExpr body
  | _ => expr.isConstOf ``False ||
    (expr.isAppOfArity `Bot.bot 2 && expr.appFn!.appArg!.consumeMData == mkSort .zero)

/-- Every visible subformula is checked, with one finding for transparent wrappers of the
same False occurrence. The source-tree children, rather than overlapping spans, own it. -/
def falseFindings (view : ReaderView) : Array Finding := Id.run do
  let mut found := #[]
  let mut below : Array Bool := #[]
  for node in view.nodes do
    let childFalse := node.children.any fun child => below[child]!
    let here := node.visible && node.formulas.any (visibleFalseExpr ·.info.expr)
    if here && !childFalse then
      found := found.push { ref := node.ref, rule := .visibleFalse, strict := node.strict }
    below := below.push (here || childFalse)
  return found

/-- Predicate checks use precisely the view's formulas and their native contexts. -/
def predicateFindings (view : ReaderView) : CommandElabM (Array Finding) := do
  let mut found := #[]
  let mut coverage : Array (Std.HashSet Expr) := #[]
  for node in view.nodes do
    let descendants := node.children.foldl (init := ({} : Std.HashSet Expr)) fun seen child =>
      seen.union coverage[child]!
    let expressions := if node.visible then
        node.formulas.map (fun term => ProsePhrases.application term.info.expr)
      else #[]
    coverage := coverage.push (descendants.insertMany expressions)
    -- The native function branch supplies one occurrence, not a constant to search
    -- for in the source subtree. A notation's synthetic head cannot borrow a token.
    let mut candidates : Array Spelling.Elaborated := #[]
    if node.visible then
      for term in node.formulas do
        let .const _ _ := (ProsePhrases.application term.info.expr).getAppFn | continue
        let some head := term.head? | continue
        unless node.identifiers.any (fun identifier =>
            let ref := if identifier.info.stx.isOfKind Lean.Parser.Term.identProjKind then
                identifier.info.stx[0] else identifier.info.stx
            Syntax.structRangeEq head ref) do continue
        let eligible ← liftM <| term.ctx.runMetaM term.info.lctx do
          return (← ProsePhrases.phraseSort? (ProsePhrases.application term.info.expr)).isSome
        unless eligible do continue
        candidates := candidates.push term
    -- An equal visible descendant owns its expression,
    -- whether that descendant writes a phrase or another native term. This covers all
    -- transparent wrappers without naming their syntax or reducing their expressions.
    if node.visible && !node.ref.isOfKind ``Phrases.phrase && !node.predicateExempt then
      let mut collision? : Option Finding := none
      let mut matched := false
      for term in candidates do
        if descendants.contains (ProsePhrases.application term.info.expr) then continue
        if let some applicable ← ProsePhrases.phraseFor? { term with info := { term.info with expr := ProsePhrases.application term.info.expr } } then
          let finding : Finding := {
            ref := node.ref
            rule := .leanPredicate
            strict := node.strict
            phrase? := some applicable.phrase
            opens? := applicable.opens?
            hidings := applicable.hidings
          }
          if !applicable.collision then
            found := found.push finding
            matched := true
            break
          else if collision?.isNone then
            collision? := some { finding with rule := .phraseCollision }
      if !matched then
        if let some finding := collision? then found := found.push finding
  return found

/-- Definition readings consume only the resolved facts and native claim in the view. -/
def definitionFindings (view : ReaderView) : IO (Array Finding) := do
  let mut found := #[]
  for node in view.nodes do
    for reading in node.definitions do
      if ← liftM (ProseDefinition.underHypothesis reading.accepted
          (reading.reason.references.map (·.expr))) then
        let ref := node.reason.roots[0]?.getD node.ref
        found := found.push { ref, rule := .definitionHypothesis, strict := node.strict }
  return found

/-- The conclusion of a formula refers to the current result. Metadata records the
reference itself; binders and lets expose its conclusion without any syntax wrapper list. -/
partial def concludesResult (expr : Expr) : Bool :=
  if (annotation? `arta.currentResult expr).isSome then true
  else if (annotation? `arta.desiredResult expr).isSome then false
  else match expr with
  | .mdata _ body => concludesResult body
  | .forallE _ _ body _ => concludesResult body
  | .letE _ _ value body _ => concludesResult (body.instantiate1 value)
  | .app .. =>
    let head := expr.getAppFn.consumeMData
    if head.isLambda then concludesResult (head.beta expr.getAppArgs) else false
  | _ => false

/-- Statement labels and named conditions share the view's naming region. -/
def labelFindings (view : ReaderView) : Array Finding := Id.run do
  let mut found := #[]
  for node in view.nodes do
    if node.naming && node.ref.isOfKind ``namingClause then
      if node.ref[4].isIdent then
        found := found.push { ref := node.ref, rule := .statementLabel, strict := node.strict }
      else if node.ref[4].isOfKind ``hypothesisPhrase then
        found := found.push { ref := node.ref, rule := .namedCondition, strict := node.strict }
  return found

/-- A closing gives its own parsed reason, except for the recorded library-law wrapper. -/
def closingFindings (view : ReaderView) : Array Finding := Id.run do
  let mut found := #[]
  for node in view.nodes do
    let closes := node.ref.isOfKind ``desiredFollows ||
      (node.ref.isOfKind ``claimHead && node.children.any fun child =>
        let formula := view.nodes[child]!
        Syntax.eqWithInfo formula.ref node.ref[0] &&
          formula.formulas.any (concludesResult ·.info.expr))
    if node.visible && closes && !node.reason.explicit then
      found := found.push {
        ref := node.ref
        rule := if node.libraryLaw then .libraryLaw else .bareClosing
        strict := node.strict
      }
  return found

/-- Every strict rule is a function of the reader view; no rule re-walks source text. -/
def findingsOf (stx : Syntax) : CommandElabM (Array Finding) := do
  let view ← readerView stx
  let found := labelFindings view ++ closingFindings view ++ falseFindings view ++
    (← predicateFindings view) ++ (← definitionFindings view)
  return found.foldl (init := #[]) fun unique finding =>
    if unique.any (fun f => f.ref.getPos? == finding.ref.getPos? && f.rule == finding.rule) then unique
    else unique.push finding

/-- The tag of an error that reports a strict finding, by which the reader knows it: an error of
other code can begin with the same words. -/
def strictFinding : Name := `Arta.Prose.strictFinding

/-- Default builds stay quiet during migration; the reader reports their warnings directly. -/
def linter : Linter where
  name := `arta.prose.strict
  run stx := do
    for finding in ← findingsOf stx do
      if finding.strict && finding.rule.isError then
        logErrorAt finding.ref (.tagged strictFinding finding.message)

initialize addLinter linter

end Arta.Prose
