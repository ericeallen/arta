import ArtaReader.Reading
import ArtaReader.Certify.Slots
import ArtaReader.ProseReason

/-! Observe the selected declaration in the whole-file validation walk. Syntax owns
source regions. The validator supplies the contexts, terms and reference identities. -/
namespace Arta.Reading.Author
open Lean Meta Elab Term Validate Certify.Slots

private def globals (e : Expr) : TermElabM NameSet := do
  usedConstants (← dependencyView (← withoutUnusedBindings (← instantiateMVars e)))

private def uses (src : Source) (proof : Expr) (reason : Credits) : TermElabM Credits := do
  let mut facts := #[]
  let mut definitions := #[]
  let view ← dependencyView (← withoutUnusedBindings (← instantiateMVars proof))
  for d in ← getLCtx do
    -- The validator rebinds section parameters in the checked telescope. An outer
    -- copy can have a definitionally equal type without being a fact of this proof.
    if src.outside.contains d.fvarId then continue
    unless ← isKnownDecl d do continue
    if let some value := d.value? (allowNondep := true) then
      if view.containsFVar d.fvarId || (← usesLocalValue view value) then
        definitions := definitions.push d.fvarId
    else if (← isProp d.type) && (← usesFact proof #[d]) then
      facts := facts.push d.fvarId
  let mut results := #[]
  for n in ← usedConstants view do
    if reason.results.contains n || (← isProp (← getConstInfo n).type) then
      results := results.push n
  return ⟨facts, definitions, results⟩

private def citations (src : Source) (items : Array CitationOrigin) :
    TermElabM (Credits × Array Json) := do
  let resolved ← ProseReason.resolve {items := items.map (·.written)} (native := true) (origins := items)
  let mut refs := #[]
  let mut defs := #[]
  for ref in resolved.references do
    let head := (ProseReason.citationValue ref.expr).getAppFn.consumeMData
    let site := ref.written
    let kind := ref.kind.wire
    if head.isFVar then
      let id := head.fvarId!
      if (← id.getDecl).isLet then defs := defs.push id
      refs := refs.push (reference (← src.span site) kind (localTarget id))
    else if let some n := head.constName? then
      refs := refs.push (reference (← src.span site) kind (globalTarget n))
  let facts := resolved.locals.filter (!defs.contains ·)
  return (⟨facts, defs, resolved.constants.toList.toArray⟩, refs)

private def rawRefs (src : Source) (site : Syntax) (proof : Expr) : TermElabM (Array Json) := do
  let mut refs := #[]
  for stx in site.topDown do
    if stx.isOfKind `«term‹_›» then
      let e ← Term.withoutErrToSorry do
        let e ← elabTerm stx none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let .fvar id := e.consumeMData | throwErrorAt stx "quotation did not resolve to a local"
      refs := refs.push (reference (← src.span stx) "formula" (localTarget id))
    else if stx.isIdent then
      let some d := (← getLCtx).findFromUserName? stx.getId.getRoot | continue
      unless proof.containsFVar d.fvarId && (d.isLet || (← isProp d.type)) do continue
      let span ← src.span stx
      let name := stx.getId.getRoot
      let span := if name == stx.getId then span else {span with stop := span.start + name.toString.utf8ByteSize}
      refs := refs.push (reference span (if name == `this then "this" else "label") (localTarget d.fvarId))
  return refs

/-- Whether a justification body term is a tactic block (`by ...`), tested at its root. -/
def isTacticJustificationBody (body : Syntax) : Bool :=
  body.isOfKind ``Lean.Parser.Term.byTactic

/-- Whether an `Arta.justification` syntax node (`:= body`) has a tactic block as its root body,
sharing the body extraction with `Arta.justificationTerm` and the root test with `justify`. -/
def justificationIsTactic (jStx : Syntax) : Bool :=
  (Arta.justificationTerm (mkNullNode #[jStx])).any isTacticJustificationBody

private def justify (src : Source) (node : Node) (claim proof : Expr) (site : Option Syntax)
    (items : Array CitationOrigin := #[]) (hence := false) (extra : Array FVarId := #[])
    (form? : Option Json := none) : TermElabM Node := do
  let (cited, refs) ← citations src items
  let reason := {cited with facts := (cited.facts ++ extra).toList.eraseDups.toArray}
  let mut node := {node with references := node.references ++ refs}
  let span ← site.mapM src.span
  let form ← if let some form := form? then pure form
    else if let some stx := site then do
      if isTacticJustificationBody stx then
        pure (json% {"tactic": $span})
      else
        let raw ← src.reading (← src.span stx) proof (some claim) true
        node := {node with
          readings := node.readings.push raw,
          references := node.references ++ (← rawRefs src stx proof)}
        pure (toJson "term")
    else pure (json% {"supplied": $(← src.term proof)})
  let obligation ← src.obligation node (span.getD node.span) claim form hence reason reason (← uses src proof reason) cited.results
  return {node with obligation := some obligation}

private def sameSite (a b : Syntax) : Bool :=
  a.getPos? == b.getPos? && a.getTailPos? == b.getTailPos?

private def snapshot (w : WalkRecord) (s : Syntax) : TermElabM Snapshot := do
  let some snap := w.snapshots.find? fun snap => !snap.replayed && sameSite snap.sentence s
    | throwErrorAt s "no checked snapshot for {s.getKind}"
  return snap

/-- What the text writes at `site`, as the validator read it there, having compared it with
`proved`, the proof's own proposition. The proof may spell it another way, as `¬ a = b` where the
text has `a ≠ b`; it gives only the universe levels the text leaves open. -/
private def writtenAt (w : WalkRecord) (site : Syntax) (proved : Expr) : TermElabM Expr := do
  let some read := w.elaborations.find? (sameSite ·.stx site)
    | throwErrorAt site "the validator did not read this formula"
  if read.expr.hasLevelMVar then discard <| isDefEq read.expr proved
  instantiateMVars read.expr

private def added (w : WalkRecord) (before after : LocalContext) : Array LocalDecl :=
  ((variablesOf w after).filter (!before.contains ·)).map after.get!

private def declarations (src : Source) (ctx : LocalContext) (ds : Array LocalDecl) :
    TermElabM (Array Json) := withLCtx ctx #[] do
  let equations ← definitionEquations.get
  ds.mapM fun d => do
    let owner := if equations.contains d.fvarId then ds.findSome? fun x =>
      if x.isLet && d.type.containsFVar x.fvarId then some x.fvarId else none
      else none
    src.binder d owner

private def linkAt (w : WalkRecord) (link : TextLink) :
    TermElabM (LocalContext × Expr × Expr × Array CitationOrigin) := do
  let some (_, entry) := w.links.find? (fun t => sameSite t.1 link.ref)
    | throwErrorAt link.ref "no checked link"
  return entry

/-- Rule.chain composes its leaves directly. Expose the link binders of the
derived form, with the validator's leaf at each position. -/
private def chainBody (src : Source) (w : WalkRecord) (outer : Node) (region : Span)
    (links : Array TextLink) (claim : Expr) : TermElabM (Array Node) := do
  let spans ← tile src (links.map (·.ref)) (some region)
  let goal ← src.term claim
  let mut body := #[]
  let mut facts := #[]
  for link in links, span in spans, i in [:links.size] do
    let (ctx, formula, proof, items) ← linkAt w link
    let id ← mkFreshFVarId
    facts := facts.push id
    let node ← withLCtx ctx (← getLocalInstances) do
      let statement := Span.mk (← src.span link.ref).start (← src.span link.term).stop
      let stated ← src.reading statement formula (some (mkSort .zero))
      let d := (ctx.mkLocalDecl id `this formula).get! id
      let node : Node := {
        span, headSpan := span, form := outer.form, expansionIndex := i,
        rule := some "have^arg", goalIn := goal, readings := #[stated], introduces := #[← src.binder d]}
      justify src node formula proof link.justification? items
    body := body.push node
  let reason : Credits := {facts}
  let showNode : Node := {
    span := outer.span, headSpan := ⟨region.stop, region.stop⟩,
    expansionIndex := links.size, form := outer.form, goalIn := goal, rule := some "show"}
  let obligation ← src.obligation showNode outer.span claim (json% {"closer": "trans"}) false reason reason reason
  return body.push {showNode with obligation := some obligation}

private def unobserved {α : Type} (s : Syntax) : TermElabM α :=
  throwErrorAt s "unobserved author sentence {s.getKind}"

/-- Only a direct assertion or the explicitly expanded symmetry step is observed.
A contradiction or a completed existential would need its own additional obligations. -/
private def assertion (s : Syntax) (term : Expr) (allowSymm : Bool) :
    TermElabM (Expr × Expr × Bool) := do
  let some use ← useOf? term | return ← unobserved s
  match use with
  | .note p e _ => return (p, e, false)
  | .closes p _ e _ =>
    unless (ruleArgs? term ``Arta.Rule.closes 4).isSome ||
        (allowSymm && (ruleArgs? term ``Arta.Rule.closesSymm 4).isSome) do unobserved s
    return (p, e, true)
  | .contradiction .. => unobserved s

private def citedWords (s : Syntax) : Array CitationOrigin :=
  if !isGeneralSentence s then #[]
  else (generalParts s).reasons.foldl (init := #[]) fun acc reason =>
    let items :=
      if reason.isOfKind ``Arta.byCited then citedListItems reason[1]
      else if reason.isOfKind ``Arta.subjectReason then citedListItems reason[0]
      else #[]
    items.foldl (init := acc) fun out item =>
      if item.isOfKind ``Arta.citedEquationAbove || ProseReason.isThis item then
        out.push { written := item, resolved := item }
      else out

private def claims (src : Source) (w : WalkRecord) (s chain : Syntax) (term goal : Expr)
    (node : Node) : TermElabM (Array Node) := do
  let links ← textLinks chain
  if !(rangesOf chain).isEmpty || links.any (fun l => l.since?.isSome || l.witness?.isSome ||
      l.ending.any (fun e => e.2 != .desired &&
        !(e.2 == .contradiction && (endingContradicts e.1).isEmpty))) then
    unobserved s
  let first := links[0]!
  let (ctx, formula, leaf, cited) ← linkAt w first
  let reasonSite := (namedSentence? s).map Prod.snd |>.getD s
  let hints := citedWords reasonSite ++
    ((w.reasons.find? (fun t => sameSite t.1 s || sameSite t.1 reasonSite)).map Prod.snd |>.getD #[])
  let hence := s.isOfKind ``Arta.consequence ||
    (reasonKinds s).any fun k => sentenceWordOf? k matches some (.consequence, _)
  let mut before := #[]
  let mut term := term
  let mut node := node
  let mut extra := #[]
  if let some (_, d, value, body) := w.operations.find? (fun t => sameSite t.1 s) then
    unless links.size == 1 && (ruleArgs? term ``Arta.Rule.because 4).isSome do unobserved s
    let boundary := (← src.span chain).start
    let mut hidden := {node with
      rule := some "have^arg", headSpan := ⟨node.span.start, boundary⟩,
      introduces := #[← src.binder d (hidden := true)]}
    if s.isOfKind ``Arta.operationSentence then
      let derivedOp ← derive s[0] (claimBinders chain)
      let some call := operationCall? s[0] | throwErrorAt s "missing operation call"
      unless call.references.size == derivedOp.sources.size &&
          call.operand?.toArray.size == derivedOp.operands.size do unobserved s
      let mut refs := #[]
      for site in call.references, source in derivedOp.sources do
        let some id := source.consumeMData.fvarId? | throwErrorAt site "operation target is not local"
        let kind := if site[0].isOfKind ``Arta.latestFact then "equationAbove" else "label"
        refs := refs.push (reference (← src.span site) kind (localTarget id))
      let mut reads := #[]
      if let some operand := call.operand? then
        let some e := derivedOp.operands[0]? | throwErrorAt operand "missing checked operand"
        reads := #[← src.reading (← src.span operand) e none]
      hidden := {hidden with references := refs, readings := reads, form := derived "6.7" 1}
    else
      let [reason] := (generalParts s).reasons.toList | return ← unobserved s
      unless reason.isOfKind ``Arta.becauseReason do unobserved s
      hidden := {hidden with
        form := derived "6.6" 1,
        readings := #[← src.reading (← src.span reason[1]) d.type (some (mkSort .zero))]}
    before := #[← justify src hidden d.type value none]
    node := {node with
      expansionIndex := 1, form := hidden.form, headSpan := ⟨boundary, node.span.stop⟩}
    extra := #[d.fvarId]
    term := body
  else if s.isOfKind ``Arta.operationSentence then unobserved s
  if let some (.contradiction claim _ absurd) := ← useOf? term then
    unless links.size == 1 && before.isEmpty &&
        first.ending.any (fun e => e.2 == .contradiction && (endingContradicts e.1).isEmpty) do
      unobserved s
    let stated ← src.reading (← src.span first.term) formula (some (mkSort .zero))
    let hId ← mkFreshFVarId
    let hDecl := (ctx.mkLocalDecl hId `this formula).get! hId
    let haveNode : Node := { node with
      form := derived "6.5" 3, rule := some "have^restate", readings := #[stated],
      introduces := #[← src.binder hDecl (hidden := true)] }
    let firstNode ← withLCtx ctx (← getLocalInstances) do
      justify src haveNode formula leaf first.justification? (hints ++ cited) hence extra
    let secondNode ← withLCtx (ctx.mkLocalDecl hId `this formula) (← getLocalInstances) do
      let showNode : Node := { node with
        headSpan := ⟨node.span.stop, node.span.stop⟩, expansionIndex := 1,
        form := derived "6.5" 3, rule := some "show", introduces := #[] }
      let showProof := mkAppN (mkConst ``Arta.Rule.contradiction) #[claim, goal, mkFVar hId, absurd]
      justify src showNode goal showProof none (extra := #[hId])
    return #[firstNode, secondNode]
  let (claim, proof, closing) ← assertion s term (links.size == 1 && before.isEmpty)
  node := {node with rule := some (if closing then "show" else "have^restate")}
  if links.size > 1 then
    let start := (← src.span first.ref).start
    let region := Span.mk start node.span.stop
    let outer := {node with
      form := derived "6.4" (if closing then 3 else 1),
      headSpan := ⟨node.headSpan.start, start⟩}
    let body ← chainBody src w outer region links claim
    let outer := {outer with children := #[child "block" none region #[] body]}
    return before.push (← justify src outer claim proof none hints hence extra (some (json% {"block": 0})))
  let stated ← src.reading (← src.span first.term) formula (some (mkSort .zero))
  if let some a := ruleArgs? term ``Arta.Rule.closesSymm 4 then
    let boundary := (← src.span first.ref[6]).start
    let imp ← mkArrow claim goal
    let symm := mkAppN (mkConst ``Eq.symm term.consumeMData.getAppFn.constLevels!) #[a[0]!, a[2]!, a[1]!]
    let suff := {node with
      form := derived "6.3" 2, rule := some "suffices", readings := #[stated],
      headSpan := ⟨node.headSpan.start, boundary⟩}
    before := before.push (← justify src suff imp symm none)
    node := {node with
      form := suff.form, headSpan := ⟨boundary, node.span.stop⟩,
      expansionIndex := 1, goalIn := ← src.term claim}
  else
    node := {node with
      readings := #[stated],
      form := if before.isEmpty then derived "6.3" (if closing then 3 else 1) else node.form}
  withLCtx ctx (← getLocalInstances) do
    return before.push (← justify src node formula leaf first.justification? (hints ++ cited) hence extra)

/-- A consequence is a separate checked claim under the preceding fact, even
though the parser attaches it to the same sentence. -/
private def withConsequences (src : Source) (w : WalkRecord) (s chain : Syntax)
    (term goal : Expr) (node : Node) : TermElabM (Array Node) := do
  let more := (consequencesOf chain).toArray
  if more.isEmpty then return ← claims src w s chain term goal node
  let pieces := #[s] ++ more
  let regions ← tile src pieces (some node.span)
  let mut current := term
  let mut ctx ← getLCtx
  let mut result := #[]
  for piece in pieces, region in regions, i in [:pieces.size] do
    let c := if i == 0 then chain else consequenceChain piece []
    let following ← if let some next := more[i]? then do
        let links ← textLinks (consequenceChain next [])
        let (inner, _) ← linkAt w links[0]!
        pure inner
      else pure ctx
    let ds := added w ctx following
    let intro ← if i == more.size then pure node.introduces else declarations src following ds
    let part := {node with span := region, headSpan := region, introduces := intro}
    let body ← withLCtx ctx (← getLocalInstances) <| claims src w piece c current goal part
    result := result ++ body
    if i < more.size then
      let some (.note _ _ rest) ← useOf? current | throwErrorAt piece "missing consequence proof"
      let some fact := ds.back? | throwErrorAt piece "missing consequence binder"
      current := rest.beta #[fact.toExpr]
      ctx := following
  return result

private def taken (src : Source) (s : Syntax) (node : Node) (term : Expr) :
    TermElabM Node := do
  let sites := takenWitnesses s
  let mut reads := #[]
  let mut e := term
  let mut bound := none
  for t in sites do
    if let some a := ruleArgs? e ``Arta.Rule.takeBounded 6 then
      if bound.isSome then unobserved s
      reads := reads.push (← src.reading (← src.span t) a[3]! (some a[0]!))
      bound := some (a[1]!.beta #[a[3]!], a[4]!)
      e := a[5]!
    else
      let some a := ruleArgs? e ``Arta.Rule.take 4 | throwErrorAt t "missing witness"
      reads := reads.push (← src.reading (← src.span t) a[2]! (some a[0]!))
      if sites.size == 1 then
        return {node with
          readings := reads, form := derived "6.11" 7, rule := some "take", witness := some (← src.term a[2]!)}
      e := a[3]!
  let node := {node with readings := reads, form := json% {"extension": $(s.getKind.toString)}}
  if let some (goal, proof) := bound then
    return ← justify src node goal proof (justificationTerm s[3])
  return node

/-- These Let and Choose rows bind one variable. A bounded group also
introduces a hypothesis, which a single type reading would lose. -/
private def binding (s : Syntax) (groups : Array Binders.Group) :
    TermElabM (Nat × Option Syntax) := do
  let [group] := groups.toList | return ← unobserved s
  unless group.names.size == 1 do unobserved s
  let intro := s.isOfKind ``Arta.letSentence
  match group.domain with
  | .type t => return (1, some t.raw)
  | .pred pred "∈" t =>
    unless (← StatementCheck.rangeType? pred).isSome do unobserved s
    return (if intro then 3 else 2, some t.raw)
  | .none => return (if intro then 6 else 3, none)
  | .noun .. | .pred .. => unobserved s

private def choice (src : Source) (s : Syntax) (node : Node) (term : Expr)
    (ds : Array LocalDecl) : TermElabM Node := do
  let some a := ruleArgs? term ``Arta.Rule.choose 5 | throwErrorAt s "missing choice"
  let some x := ds[0]? | throwErrorAt s "missing witness"
  unless s[8].getNumArgs == 0 do unobserved s
  let (row, domain) ← binding s (witnessGroups s[1])
  let mut reads := #[]
  if let some t := domain then reads := #[← src.reading (← src.span t) a[0]! none]
  let property := a[1]!.beta #[x.toExpr]
  let prop ← withLCtx ((← getLCtx).mkLocalDecl x.fvarId x.userName x.type) (← getLocalInstances) do
    src.reading (← src.span s[4]) property (some (mkSort .zero)) false (some x.fvarId)
  let node := {node with rule := some "choose", form := derived "6.11" row, readings := reads.push prop}
  justify src node (← inferType a[3]!) a[3]! (justificationTerm s[7])
    ((citedTerms s[6]).map fun c => { written := c, resolved := c })

private def eachChoice (src : Source) (s : Syntax) (node : Node) (term : Expr)
    (ds : Array LocalDecl) : TermElabM (Array Node) := do
  let some a := ruleArgs? term ``Arta.Rule.choose 5 | throwErrorAt s "missing choice"
  let some step := ruleArgs? a[3]! ``Arta.Rule.eachChoice 4
    | throwErrorAt s "missing pointwise choice"
  let some x := ds[0]? | throwErrorAt s "missing witness"
  let some propDecl := ds[1]? | throwErrorAt s "missing witness property"
  let pointwise ← inferType step[3]!
  let dId ← mkFreshFVarId
  let d := ((← getLCtx).mkLocalDecl dId `this pointwise).get! dId
  let haveNode : Node := { node with
    form := derived "6.11" 5, rule := some "have^arg",
    introduces := #[← src.binder d (hidden := true)] }
  let first ← justify src haveNode pointwise step[3]! (justificationTerm s[9])
    ((citedTerms s[8]).map fun c => { written := c, resolved := c })
  let second ← withLCtx ((← getLCtx).mkLocalDecl dId `this pointwise) (← getLocalInstances) do
    let under := fun (site : Syntax) (e : Expr) (expected : Option Expr) (witness : Option FVarId) => do
      let .forallE n t b bi := e.consumeMData | throwErrorAt site "expected a pointwise input"
      withLocalDecl n bi t fun k => do
        let binder ← src.binder (← k.fvarId!.getDecl)
        src.reading (← src.span site) (b.instantiate1 k) expected false witness #[binder]
    let mut reads := #[]
    if let some dom := s[4].getOptional? then
      if dom[0].getAtomVal.trimAscii.toString != ":" then
        unless (← StatementCheck.rangeType? (← `(binderPred| ∈ $(⟨dom[1]⟩)))).isSome do
          unobserved s
      reads := reads.push (← under dom[1] x.type none none)
    let propRead ← withLCtx ((← getLCtx).mkLocalDecl x.fvarId x.userName x.type) (← getLocalInstances) do
      under s[7] propDecl.type (some (mkSort .zero)) (some x.fvarId)
    reads := reads.push propRead
    let chooseNode : Node := { node with
      headSpan := ⟨node.span.stop, node.span.stop⟩, expansionIndex := 1,
      form := derived "6.11" 5, rule := some "choose", readings := reads }
    let supplied := mkAppN (mkConst ``Arta.Rule.eachChoice (a[3]!.consumeMData.getAppFn.constLevels!))
      #[step[0]!, step[1]!, step[2]!, mkFVar dId]
    let reason : Credits := { facts := #[dId], results := #[``Arta.Rule.eachChoice] }
    let obligation ← src.obligation chooseNode node.span (← inferType a[3]!)
      (json% {"supplied": $(← src.term supplied)}) false reason reason reason #[]
    return { chooseNode with obligation := some obligation }
  return #[first, second]

private partial def walk (src : Source) (w : WalkRecord) (items : Array Syntax)
    (within_ : Option Span := none) : TermElabM (Array Node) := do
  let spans ← tile src items within_
  let mut nodes := #[]
  let mut nextItem := 0
  for s in items, span in spans, i in [:items.size] do
    if i < nextItem then continue
    if s.isOfKind ``Arta.caseSentence then unobserved s
    let move := if isGeneralSentence s then (generalParts s).move else s
    let chain? := if s.isOfKind ``Arta.operationSentence then some s[2] else claimOfGeneral? s
    if chain?.isNone && !(reasonKinds s).isEmpty then unobserved move
    let snap ← snapshot w s
    let some term := snap.proof? | throwErrorAt s "missing validation term"
    let arms := (items.extract (i+1)).takeWhile (·.isOfKind ``Arta.caseSentence)
    nextItem := i + 1 + arms.size
    let next ← if let some t := items[nextItem]? then pure (← snapshot w t).lctx else pure snap.lctx
    let op := w.operations.find? fun t => sameSite t.1 s
    let ds := (added w snap.lctx next).filter fun d => !op.any (·.2.1.fvarId == d.fvarId)
    let intro ← declarations src next ds
    let expansion ← withSnapshot snap do
      let node : Node := {
        span, headSpan := span, form := Json.null, expansionIndex := 0, rule := none,
        goalIn := ← src.term snap.goal, introduces := intro}
      if move.isOfKind ``Arta.casesSentence || move.isOfKind ``Arta.enumeratedCases then
        if let some a := ruleArgs? term ``Arta.Rule.disjunctionCases 4 then
          unless arms.size == 2 && move.isOfKind ``Arta.enumeratedCases do unobserved move
          let majorGoal := a[0]!.consumeMData
          unless majorGoal.isAppOfArity ``Or 2 do unobserved move
          let major := #[majorGoal.appFn!.appArg!, majorGoal.appArg!]
          let formulas := listedCases move
          unless formulas.size == 2 do unobserved move
          let mut readings := #[]
          for t in formulas, prop in major do
            readings := readings.push
              (← src.reading (← src.span t) (← writtenAt w t prop) (some (mkSort .zero)))
          let regions ← armSpans src arms spans[i+arms.size]!.stop
          let mut children := #[]
          for arm in arms, region in regions do
            let some resolved := w.cases.find? (fun c => sameSite c.sentence arm)
              | throwErrorAt arm "missing resolved arm"
            if arm[3].getNumArgs != 0 then unobserved arm
            let nested := (Blocks.itemsOf arm[4]).toArray
            let some first := nested[0]? | return ← unobserved arm
            let branch ← snapshot w first
            let addedDecls := added w snap.lctx branch.lctx
            let some armDecl := addedDecls[0]? | throwErrorAt arm "missing case arm hypothesis"
            let armProp ← writtenAt w arm[2][0] (resolved.disjunct?.getD armDecl.type)
            readings := readings.push (← src.reading (← src.span arm[2][0]) armProp (some (mkSort .zero)))
            let bs ← declarations src branch.lctx addedDecls
            let body ← walk src w nested (some region)
            let armName ← match resolved.branchIndex? with
              | some 0 => pure "inl"
              | some 1 => pure "inr"
              | _ => unobserved arm
            children := children.push (child "arm" (some armName) region bs body)
          let casesNode : Node := { node with
            span := ⟨span.start, spans[i+arms.size]!.stop⟩,
            headSpan := ⟨span.start, spans[i+1]!.start⟩,
            form := derived "6.12" (if (unjustifiedPair? move).isNone then 2 else 1),
            rule := some "cases", readings, children }
          let cited := (citedTerms move[6]).map fun c => { written := c, resolved := c }
          return #[← justify src casesNode a[0]! a[1]! (justificationTerm move[7]) cited]
        unless move.isOfKind ``Arta.casesSentence && !arms.isEmpty && move[6].getNumArgs == 0 &&
            (ruleArgs? term ``Arta.Rule.casesOf 4).isSome do unobserved move
        let [subject] := (w.elaborations.filter (fun e => sameSite e.stx move[5])).toList
          | throwErrorAt move "expected one checked case subject"
        let reading ← src.reading (← src.span move[5]) subject.expr subject.expected?
        let mut children := #[]
        let regions ← armSpans src arms spans[i+arms.size]!.stop
        for arm in arms, region in regions do
          let some resolved := w.cases.find? (fun c => sameSite c.sentence arm)
            | throwErrorAt arm "missing resolved arm"
          if resolved.constructor.isAnonymous || arm[1].getNumArgs != 0 || arm[3].getNumArgs != 0 then
            unobserved arm
          let nested := (Blocks.itemsOf arm[4]).toArray
          let some first := nested[0]? | return ← unobserved arm
          let branch ← snapshot w first
          let bs ← declarations src branch.lctx (added w snap.lctx branch.lctx)
          let body ← walk src w nested (some region)
          children := children.push (child "arm" (some resolved.constructor.toString) region bs body)
        return #[{node with
          span := ⟨span.start, spans[i+arms.size]!.stop⟩, headSpan := ⟨span.start, spans[i+1]!.start⟩,
          form := json% {"extension": $(move.getKind.toString)}, readings := #[reading], children}]
      unless arms.isEmpty do unobserved move
      if move.isOfKind ``Arta.similarlySentence then
        let (.previous, false) := replayReference move[0] | return ← unobserved move
        if move[1].isOfKind ``Arta.substitutionClause || move[4].getNumArgs != 0 then unobserved move
        let (claim, proof, _) ← assertion move term false
        let reading ← src.reading (← src.span move[2]) claim (some (mkSort .zero))
        let node := {node with form := json% {"extension": $(move.getKind.toString)}, readings := #[reading]}
        return #[← justify src node claim proof none]
      if move.isOfKind ``Arta.wlogSentence then
        -- The negative branch is the reduction, closed over its private hypothesis.
        -- The positive branch rebinds the context for the remaining sentences.
        let e := term.consumeMData
        let some (positive, reduction) := e.getAppFn.constName?.bind fun name =>
            ArtaSemantics.wlogBranches name e.getAppArgs.toList
          | throwErrorAt s "missing reduction branch"
        let .forallE _ assumption .. ← whnf (← inferType positive)
          | throwErrorAt s "missing positive branch hypothesis"
        let stated ← src.reading (← src.span move[2]) assumption (some (mkSort .zero))
        let node := {node with form := json% {"extension": $(move.getKind.toString)}, readings := #[stated]}
        return #[← justify src node (← inferType reduction) reduction (justificationTerm move[4])
          ((citedTerms move[3]).map fun c => { written := c, resolved := c })]
      if move.isOfKind ``Arta.takeSentence then return #[← taken src move node term]
      if move.isOfKind ``Arta.eachChoose then return ← eachChoice src move node term ds
      if move.isOfKind ``Arta.chooseSentence || move.isOfKind ``Arta.existSentence then
        return #[← choice src move node term ds]
      if move.isOfKind ``Arta.isContradiction then
        let some a := ruleArgs? term ``Arta.Rule.contradiction 4 | return ← unobserved move
        let extra := match a[2]!.consumeMData.fvarId? with
          | some id => #[id]
          | none => #[]
        let showNode : Node := { node with form := derived "6.5" 5, rule := some "show" }
        return #[← justify src showNode snap.goal term none (extra := extra)]
      if move.isOfKind ``Arta.supposeContradiction then
        let [d] := ds.toList | return ← unobserved move
        let site := move[6]
        if (ruleArgs? term ``Arta.Rule.supposeContrary 2).isSome then
          let read ← src.reading (← src.span site) d.type (some (mkSort .zero))
          return #[{ node with rule := some "suppose", form := derived "6.10" 4, readings := #[read] }]
        if (ruleArgs? term ``Arta.Rule.byContradiction 2).isSome then
          let doubleNeg := mkNot (mkNot snap.goal)
          let imp ← mkArrow doubleNeg snap.goal
          let doubleNegName :=
            if (← getEnv).contains `of_not_not then `of_not_not else ``Classical.byContradiction
          let proof := mkApp (mkConst doubleNegName) snap.goal
          let suffNode : Node := { node with
            headSpan := ⟨span.start, span.start⟩, form := derived "6.10" 5,
            rule := some "suffices", introduces := #[] }
          let reason : Credits := { results := #[doubleNegName] }
          let obligation ← src.obligation suffNode span imp
            (json% {"supplied": $(← src.term proof)}) false reason reason reason #[]
          let first := { suffNode with obligation := some obligation }
          let read ← src.reading (← src.span site) d.type (some (mkSort .zero))
          let second : Node := { node with
            expansionIndex := 1, form := derived "6.10" 5, rule := some "suppose",
            goalIn := ← src.term doubleNeg, readings := #[read] }
          return #[first, second]
        unobserved move
      if move.isOfKind ``Arta.weClaim then
        let some (.note claim proof _) ← useOf? term | throwErrorAt s "missing claim block"
        let nested := (Blocks.itemsOf move[5]).toArray
        let some first := nested[0]? | return ← unobserved move
        let start := (← src.span first).start
        let region := Span.mk start span.stop
        let body ← walk src w nested (some region)
        let stated ← src.reading (← src.span move[3]) claim (some (mkSort .zero))
        let node := {node with
          form := derived "6.3" 4, rule := some "have^restate",
          headSpan := ⟨span.start, start⟩, readings := #[stated], children := #[child "block" none region #[] body]}
        return #[← justify src node claim proof none (form? := some (json% {"block": 0}))]
      if let some chain := chain? then
        return ← withConsequences src w s chain term snap.goal node
      if (move.isOfKind ``Arta.defineSentence && move[1].isOfKind ``Arta.defineTermSentence) ||
          (move.isOfKind ``Arta.letSentence && (letDefinition? move).isSome) then
        unless term.consumeMData.isLet && ds[0]?.any (·.isLet) do unobserved move
        let mut reads := #[]
        for e in w.elaborations do
          let r ← src.span e.stx
          if span.start ≤ r.start && r.stop ≤ span.stop then
            reads := reads.push (← src.reading r e.expr e.expected?)
        unless reads.size == 1 || reads.size == 2 do unobserved move
        return #[{node with
          rule := some "letDef", form := derived "6.9" (if reads.size == 1 then 1 else 2), readings := reads}]
      if move.isOfKind ``Arta.letSentence then
        let [d] := ds.toList | return ← unobserved move
        unless (ruleArgs? term ``Arta.Rule.«let» 3).isSome &&
            (Binders.suchThat? move[1]).isNone do unobserved move
        let (row, site) ← binding move (Binders.groupsOf move[1])
        let reads ← site.toArray.mapM fun t => do src.reading (← src.span t) d.type none
        return #[{node with rule := some "let", form := derived "6.8" row, readings := reads}]
      if move.isOfKind ``Arta.supposeSentence then
        let [d] := ds.toList | return ← unobserved move
        unless (ruleArgs? term ``Arta.Rule.suppose 3).isSome && (supposedItemsOf move).size == 1 &&
            move[3].getNumArgs == 0 && move[4].getNumArgs == 0 && move[5].getNumArgs == 0 do
          unobserved move
        let site := supposedFormulaOf move
        let read ← src.reading (← src.span site) d.type (some (mkSort .zero))
        return #[{node with rule := some "suppose", form := derived "6.10" 2, readings := #[read]}]
      unobserved move
    nodes := nodes ++ expansion
  return nodes

private def statementBody? (command : Syntax) (statement? : Option Syntax)
    (target : Name) : Option Syntax :=
  statement? <|> do
    let h ← Arta.Theorems.Heading.ofSyntax? command
    guard (h.kind != .definition && h.body.isOfKind ``Arta.Theorems.statement)
    let tail := h.name.getId.eraseMacroScopes.components
    let full := target.components
    guard (full.length ≥ tail.length && full.drop (full.length - tail.length) == tail)
    return h.body

private def partName (heading : Syntax) (parts? : Option (Array ProofParts.Part)) :
    TermElabM String := do
  if let some parts := parts? then
    let indices ← ProofParts.select heading parts
    if let #[index] := indices then
      if let some name := parts[index]!.names[0]? then
        return name
  return heading[2].getAtomVal.trimAscii.toString

def observe (dir : System.FilePath) (offset : Nat → Nat) (pending : IO.Ref (IO Unit))
    (command : Syntax) (statement? : Option Syntax)
    (block : Syntax) (info : TheoremVal) (w : WalkRecord) : TermElabM Unit := do
  let publish ← prepare dir info.name fun native => do
    let some body := statementBody? command statement? info.name
      | throwError "missing authored heading"
    let src : Source := ⟨info.levelParams, offset, globals, native, w.outside⟩
    if let some multipart := block.find? (·.isOfKind ``Arta.ProofParts.blocks) then
      let blocks := multipart[0].getArgs
      let some firstBlock := blocks[0]? | throwErrorAt multipart "empty partitioned proof"
      let outerSnap ← snapshot w firstBlock[0]
      return ← withSnapshot outerSnap do
        let params := added w {} outerSnap.lctx
        let goal := params.foldl (init := info.type) fun ty d =>
          match ty.consumeMData with
          | .forallE _ _ b _ => b.instantiate1 d.toExpr
          | _ => ty
        let heading ← src.statement command body params goal
        let span ← src.span multipart
        if blocks.size == 1 then
          let nested := (Blocks.itemsOf firstBlock[1]).toArray
          if nested.isEmpty then unobserved firstBlock
          return (heading, ← walk src w nested (some span))
        let some obligation ← ProofParts.obligation? goal firstBlock[0] | unobserved multipart
        let groups ← ProofParts.partition (blocks.map (·[0])) obligation.parts
        if groups.any (·.size != 1) then unobserved multipart
        let regions ← tile src blocks (some span)
        let groupTypes := groups.map (ProofParts.groupType obligation.parts)
        let aggregate := Labels.conjunction groupTypes
        let inOrder := groups == (Array.range obligation.parts.size).map (#[·])
        let sameGoal ← withoutModifyingState (withReducible (isDefEq goal aggregate))
        let needsSuffices := !inOrder || !sameGoal
        let mut partLctxs : Array LocalContext := #[]
        let mut partNames : Array String := #[]
        let mut partBodies : Array (Array Node) := #[]
        let mut partIntros : Array (Array Json) := #[]
        for partBlock in blocks, region in regions, idx in [:blocks.size] do
          let partSnap ← snapshot w partBlock[0]
          let name ← withSnapshot partSnap <| partName partBlock[0] (some obligation.parts)
          let intro ←
            if idx == 0 then pure #[]
            else do
              let addedDecls := added w partLctxs[idx - 1]! partSnap.lctx
              let [partFact] := addedDecls.toList | return ← unobserved partBlock
              withLCtx partSnap.lctx #[] do
                pure #[← src.binder partFact (name? := some partNames[idx - 1]!)]
          let nested := (Blocks.itemsOf partBlock[1]).toArray
          if nested.isEmpty then unobserved partBlock
          let partBody ← walk src w nested (some region)
          partLctxs := partLctxs.push partSnap.lctx
          partNames := partNames.push name
          partBodies := partBodies.push partBody
          partIntros := partIntros.push intro
        let mut splitNode? : Option Node := none
        for rev in [:blocks.size - 1] do
          let k := blocks.size - 2 - rev
          let subSpan := Span.mk regions[k]!.start span.stop
          let subGoal := Labels.conjunction (groupTypes.extract k groupTypes.size)
          let leftChild := child "part" (some partNames[k]!) regions[k]! #[] partBodies[k]!
          let rightSpan := Span.mk regions[k + 1]!.start span.stop
          let introNext := partIntros[k + 1]!
          let (row, rightChild) := match splitNode? with
            | none => (1, child "part" (some partNames[k + 1]!) rightSpan introNext partBodies[k + 1]!)
            | some inner => (2, child "part" none rightSpan introNext #[inner])
          let goalJson ← withLCtx partLctxs[k]! #[] <| src.term subGoal
          let expIdx := if k == 0 && needsSuffices then 1 else 0
          splitNode? := some {
            span := subSpan, headSpan := ⟨subSpan.start, subSpan.start⟩,
            form := derived "6.13" row, expansionIndex := expIdx,
            rule := some "split", goalIn := goalJson, children := #[leftChild, rightChild]
          }
        let some splitNode := splitNode? | throwErrorAt multipart "empty partitioned proof"
        if needsSuffices then
          let topRow := if blocks.size == 2 then 1 else 2
          let bridge ← ProofParts.groupedIntroduction obligation groups
          let imp ← mkArrow aggregate goal
          let suffBase : Node := {
            span, headSpan := ⟨span.start, span.start⟩, form := derived "6.13" topRow,
            expansionIndex := 0, rule := some "suffices", goalIn := ← src.term goal
          }
          let suffNode ← justify src suffBase imp bridge none
          return (heading, #[suffNode, splitNode])
        return (heading, #[splitNode])
    let items := (Blocks.sentencesOf block).toArray
    let first ← snapshot w items[0]!
    withSnapshot first do
      let params := added w {} first.lctx
      let heading ← src.statement command body params first.goal
      return (heading, ← walk src w items)
  pending.set publish

end Arta.Reading.Author
