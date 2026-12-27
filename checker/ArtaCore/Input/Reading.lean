import ArtaCore.Input.Manifest
import ArtaReader.Reading

/-! Observe the indexed reader's independently checked derivation. The syntax determines
the slots, including those of generated rules. Judgment paths supply their evidence. -/
namespace ArtaCore.Input.Observation
open Lean Meta Elab Term Arta.Reading

structure Evidence where
  src : Source
  nodes : Std.HashMap (Array Nat × String) CheckedJudgment
  raw : Std.HashMap (Array Nat) (Array RawArgument)
  eliminators : NameSet
  results : NameSet
  /-- The proposition that a formula states in a context of the proof. -/
  readFormula : Telescope → String → TermElabM Expr
  source : String
  citations : Array (Syntax × Sum Reference Name)

private def Evidence.atPath (obs : Evidence) (path : Array Nat) (rule : String) :
    TermElabM CheckedJudgment := do
  let some entry := obs.nodes[(path, rule)]? | throwError "missing {rule} at {path}"
  return entry

private def credits (j : CheckedJudgment) : Credits :=
  ⟨j.citedFacts, j.citedDefinitions.toList.toArray, j.citedGlobals.toList.toArray⟩

private def Evidence.uses (obs : Evidence) (j : CheckedJudgment) : TermElabM Credits := do
  let (ids, names) ← surfaceOccurrences obs.eliminators j.value
  let mut facts := #[]
  let mut definitions := #[]
  for d in j.telescope do
    if !ids.contains d.fvarId then continue
    if d.isLet then definitions := definitions.push d.fvarId
    else if ← isProp d.type then facts := facts.push d.fvarId
  let results := names.toList.filter fun n => obs.results.contains n || j.citedGlobals.contains n
  return ⟨facts, definitions, results.toArray⟩

private def rawInputs (j : Justification) (site : Syntax) : TermElabM (Array Syntax) :=
  match j with
  | .closer _ args => pure (if args.isEmpty then #[] else site[1].getArgs.back![1].getSepArgs)
  | .term _ => pure #[site]
  | .app .. | .tuple .. => throwErrorAt site "unobserved raw justification form"
  | _ => pure #[]

private def addRaw (obs : Evidence) (node : Node) (path : Array Nat) (j : Justification)
    (site : Syntax) : TermElabM Node := do
  let actual := obs.raw.getD path #[]
  let inputs ← rawInputs j (Parser.bare site)
  unless actual.size == inputs.size do throwErrorAt site "raw input count differs at {path}"
  let mut rawRefs : Array (Span × Nat × Json) := #[]
  let mut readings := node.readings
  for arg in actual, stx in inputs do
    let span ← obs.src.span stx
    let r := arg.reading
    readings := readings.push (← withLCtx r.telescope #[] <| obs.src.reading span r.term r.expected true)
    for ref in arg.references do
      let sub ← obs.src.span ref.source
      let first := span.start + sub.start
      let last := if ref.source.isIdent then first + "this".utf8ByteSize else span.start + sub.stop
      let refSpan : Span := ⟨first, last⟩
      rawRefs := rawRefs.push (refSpan, rawRefs.size,
        reference refSpan (if ref.source.isIdent then "this" else "formula") (localTarget ref.target))
    for id in stx.topDown do
      if !id.isIdent then continue
      let name := id.getId.getRoot
      if name == `this then continue
      let some decl := r.telescope.findFromUserName? name | continue
      if r.term.containsFVar decl.fvarId && (decl.isLet || (← isProp decl.type)) then
        let idSpan ← obs.src.span id
        let idSpan := if name == id.getId then idSpan else {idSpan with stop := idSpan.start + name.toString.utf8ByteSize}
        rawRefs := rawRefs.push (idSpan, rawRefs.size, reference idSpan "label" (localTarget decl.fvarId))
  let sorted := rawRefs.qsort fun a b =>
    a.1.start < b.1.start ||
      (a.1.start == b.1.start && (a.1.stop < b.1.stop || (a.1.stop == b.1.stop && a.2.1 < b.2.1)))
  return {node with readings, references := node.references ++ sorted.map (·.2.2)}

private def citationRefs (obs : Evidence) (node : Node) (entry : CheckedJudgment) :
    TermElabM (Array Json × Array Name) := do
  if node.rule == some "suffices" && node.form == derived "6.3" 2 then return (#[], #[])
  let region := if node.rule == some "show" && node.form == derived "6.3" 2 then node.span
    else node.headSpan
  let mut sites := #[]
  let mut count := 0
  for (site, ref) in obs.citations do
    let span ← obs.src.span site
    unless region.start ≤ span.start && span.stop ≤ region.stop do continue
    if ref matches .inl _ then count := count + 1
    sites := sites.push (site, span, ref)
  -- An operation's own equation is recorded directly from congrArg.
  if node.form == derived "6.7" 1 && node.expansionIndex == 0 then return (#[], #[])
  unless count ≤ entry.citedFacts.size do throwError "missing checked citation"
  let mut index := entry.citedFacts.size - count
  let mut refs := #[]
  let mut globals := #[]
  for (site, span, ref) in sites do
    let site := if site.isOfKind ``Arta.citedTerm then site[0] else site
    match ref with
    | .inl localRef =>
      let kind := match localRef with
        | .this => "this"
        | .formula _ => "formula"
        | _ => if site.isOfKind ``Arta.inductionHypothesis then "inductionHypothesis" else "label"
      refs := refs.push (reference span kind (localTarget entry.citedFacts[index]!))
      index := index + 1
    | .inr n =>
      let kind := if (Arta.Numbering.numberText? site).isSome then "number" else "label"
      if entry.citedGlobals.contains n then globals := globals.push n
      let target := match entry.telescope.findFromUserName? n with
        | some d => localTarget d.fvarId
        | none => globalTarget n
      refs := refs.push (reference span kind target)
  return (refs, globals)

private def justify (obs : Evidence) (node : Node) (path : Array Nat) (r : Reason)
    (j : Justification) (site : Option Syntax) : TermElabM Node := do
  let block := j matches .block _
  let entry ← obs.atPath path (if block then "O-Block" else "O-Just")
  let reason := credits entry
  -- A derived rule may require a global result the author never cited.
  let (refs, cited) ← citationRefs obs node entry
  let node := {node with references := node.references ++ refs}
  let mut required := reason
  let form ← match j, site with
    | .block _, _ => pure (json% {"block": 0})
    | .closer name _, _ | .closerSupplied name _, _ => pure (json% {"closer": $(name.toString)})
    | .term _, some _ => pure (toJson "term")
    | .app .., some _ => pure (toJson "application")
    | .tuple .., some _ => pure (toJson "tuple")
    | _, _ => pure (json% {"supplied": $(← obs.src.term entry.value)})
  if let .closer name _ := j then
    -- Report M's exact checked closer credits (`validateCloserTerms` records non-base globals such
    -- as `Corpus.Axler.InnerProductSpace.scalars` even from instance arguments, while `uses` keeps
    -- only authored surface credits).
    let extra := credits (← obs.atPath path s!"J-Closer {name}")
    required := {required with
      facts := (reason.facts ++ extra.facts).toList.eraseDups.toArray
      results := (reason.results ++ extra.results).toList.eraseDups.toArray}
  let span ← match site with
    | some stx => obs.src.span stx
    | none => pure node.span
  let node ← match site with
    | some stx => addRaw obs node path j stx
    | none => pure node
  let authored := match j with
    | .app (.label n) _ => cited.push n
    | _ => cited
  let obligation ← obs.src.obligation node span entry.goal form r.hence reason required (← obs.uses entry) authored
  return {node with obligation := some obligation}

private def binders (src : Source) (before : LocalContext) (after : CheckedJudgment) :
    TermElabM (Array LocalDecl × Array Json) := withLCtx after.telescope #[] do
  let ds := after.telescope.foldl (init := #[]) fun ds d =>
    if before.contains d.fvarId then ds else ds.push d
  let encoded ← ds.mapM fun d =>
    src.binder d (after.equationMarks.findSome? fun (h, x) => if h == d.fvarId then some x else none)
  return (ds, encoded)

private def next? : Proof → Option (Nat × Proof)
  | .have _ _ _ _ _ p | .suffices _ _ _ p | .choose _ _ _ _ _ _ p => some (1, p)
  | .let _ _ p | .suppose _ _ p | .take _ p | .letDef _ _ p => some (0, p)
  | .show .. | .split .. | .cases .. | .casesFor .. => none

private def obligation? : Proof → Option (Reason × Justification)
  | .have _ r _ _ j _ | .show r _ j | .choose r _ _ _ _ j _ | .suffices r _ j _ => some (r, j)
  | .cases _ _ _ side _ | .casesFor _ _ _ _ side _ => side
  | _ => none

private def ruleName : Proof → String
  | .have _ _ _ (.authoredClaim _) .. => "have^restate"
  | .have true .. => "have^remark"
  | .have false .. => "have^arg"
  | .let .. => "let"
  | .suppose .. => "suppose"
  | .letDef .. => "letDef"
  | .show .. => "show"
  | .suffices .. => "suffices"
  | .choose .. => "choose"
  | .take .. => "take"
  | .split .. => "split"
  | .cases .. | .casesFor .. => "cases"

private def domain? (group : Arta.Binders.Group) : Option Syntax :=
  match group.domain with
  | .type t | .pred _ _ t => some t
  | _ => none

private def declarationInputs (src : Source) (move : Syntax) (decls : Array LocalDecl)
    (proof : Proof) (value : Expr) : TermElabM (Json × Array Annotated × Option Json) := do
  let prop := mkSort .zero
  let readAt := fun site term ty => do src.reading (← src.span site) term ty
  match proof with
  | .let .. =>
    let group := (Arta.Binders.groupsOf move[1][0])[0]!
    let some t := domain? group | return (derived "6.8" 6, #[], none)
    let row := if group.domain matches .pred .. then 3 else 1
    return (derived "6.8" row, #[← readAt t decls[0]!.type none], none)
  | .letDef _ written _ =>
    let d := decls[0]!
    let some v := d.value? (allowNondep := true) | throwError "missing definition value"
    let (ty, rhs) ← if let some (_, ty, rhs) := Arta.letDefinition? move then
        pure (ty.map Prod.fst, rhs)
      else if written matches .typedDefinition .. then do
        let some (t, _, rhs) := Arta.splitTrailingRelation move[1][1][1] | throwError "missing annotation"
        pure (some t, rhs)
      else pure (none, move[1][1][1])
    let mut readings := #[]
    if let some t := ty then readings := readings.push (← readAt t d.type none)
    return (derived "6.9" (if ty.isSome then 2 else 1),
      readings.push (← readAt rhs v (ty.map fun _ => d.type)), none)
  | .suppose .. =>
    let marked := move.isOfKind ``Arta.supposeContradiction
    let t := if marked then move[6] else (Arta.supposedItemsOf move)[0]!.1
    return (derived "6.10" (if marked then 4 else 2), #[← readAt t decls[0]!.type (some prop)], none)
  | .take t _ =>
    let args := value.getAppArgs
    let named := t matches .namedWitness ..
    let site := if named then move[1][2] else move[1]
    return (derived "6.11" (if named then 6 else 7), #[← readAt site args[2]! (some args[0]!)],
      some (← src.term args[2]!))
  | .choose _ _ ty _ _ _ _ =>
    let x := decls[0]!
    let property := decls[1]!.type
    if let .pointwiseRange .. := ty then
      let under := fun (site : Syntax) (e : Expr) (expected : Option Expr) (witness : Option FVarId) => do
        let .forallE n t b bi := e.consumeMData | throwError "expected a pointwise input"
        withLocalDecl n bi t fun k => do
          let binder ← src.binder (← k.fvarId!.getDecl)
          src.reading (← src.span site) (b.instantiate1 k) expected false witness #[binder]
      return (derived "6.11" 5, #[← under move[4][0][1] x.type none none,
        ← under move[7] property (some prop) (some x.fvarId)], none)
    let some domain := domain? (Arta.witnessGroups move[1])[0]! | throwError "missing choice domain"
    return (derived "6.11" (if ty matches .carrier _ then 2 else 1),
      #[← readAt domain x.type none, ← src.reading (← src.span move[4]) property (some prop) false (some x.fvarId)], none)
  | _ => throwErrorAt move "not a declaration"

private def skeleton (obs : Evidence) (p : Array Nat) (proof : Proof) (span : Span)
    (form : Json) (idx : Nat) : TermElabM (Node × Array LocalDecl) := do
  let j ← obs.atPath p proof.ruleName
  let mut ds := #[]
  let mut intro := #[]
  if let some (i, rest) := next? proof then
    let (decls, bs) ← binders obs.src j.telescope (← obs.atPath (p.push i) rest.ruleName)
    ds := decls
    intro := bs
  return ({ span, headSpan := span, form, expansionIndex := idx, rule := some (ruleName proof),
            goalIn := ← obs.src.term j.goal, introduces := intro }, ds)

private def chainBody (obs : Evidence) (path : Array Nat) (proof : Proof) (outer : Node)
    (links : Array Arta.Validate.TextLink) (region : Span) : TermElabM (Array Node) := do
  let spans ← tile obs.src (links.map (·.ref)) (some region)
  let mut body := #[]
  let mut current := proof
  let mut p := path
  for link in links, span in spans, i in [:links.size] do
    let .have _ r _ _ j rest := current | throwError "missing checked chain link"
    let entry ← obs.atPath p current.ruleName
    let linkNode ← withLCtx entry.telescope #[] do
      let (node, _) ← skeleton obs p current span outer.form i
      let formula := (← obs.atPath (p.push 0) "O-Just").goal
      let statement := Span.mk (← obs.src.span link.ref).start (← obs.src.span link.term).stop
      let reading ← obs.src.reading statement formula (some (mkSort .zero))
      justify obs {node with readings := #[reading]} (p.push 0) r j link.justification?
    body := body.push linkNode
    current := rest
    p := p.push 1
  let .show r _ j := current | throwError "missing composition"
  let entry ← obs.atPath p current.ruleName
  withLCtx entry.telescope #[] do
    let (node, _) ← skeleton obs p current outer.span outer.form links.size
    return body.push (← justify obs {node with headSpan := ⟨region.stop, region.stop⟩} (p.push 0) r j none)

private def childRegion (src : Source) (span : Span) (first : Syntax) : TermElabM (Span × Span) := do
  let start := (← src.span first).start
  return (⟨span.start, start⟩, ⟨start, span.stop⟩)

private def claims (obs : Evidence) (path : Array Nat) (proof : Proof) (node : Node)
    (move chain : Syntax) : TermElabM Node := do
  let links ← Arta.Validate.textLinks chain
  let operation := move.isOfKind ``Arta.operationSentence
  let some (r, j) := obligation? proof | throwError "claim lacks obligation"
  let first := links[0]!
  let op := path.push 0
  let span := node.span
  if operation && node.expansionIndex == 0 then
    let value := (← obs.atPath op "O-Just").value.consumeMData
    let subject := value.appArg!.consumeMData.fvarId!
    let operand := value.appFn!.appArg!.consumeMData.bindingBody!.consumeMData.appArg!
    let syntaxOp := Arta.operationForm move[0]
    let site := syntaxOp[6][0]
    let kind := if site.isOfKind ``Arta.latestFact then "equationAbove" else "label"
    let reading ← obs.src.reading (← obs.src.span syntaxOp[1]) operand none
    let ref := reference (← obs.src.span site) kind (localTarget subject)
    return ← justify obs {node with form := derived "6.7" 1, headSpan := (← childRegion obs.src span chain).1, readings := #[reading], references := #[ref]} op r j none
  if let .block sub := j then
    let row := match proof with | .show .. => 3 | .have true .. => 2 | _ => 1
    let (headSpan, region) ← childRegion obs.src span first.ref
    let node := {node with headSpan, form := derived "6.4" row}
    let body ← chainBody obs op sub node links region
    return ← justify obs {node with children := #[child "block" none region #[] body]} op r j none
  let formula := (← obs.atPath op "O-Just").goal
  let readClaim := fun e => do obs.src.reading (← obs.src.span first.term) e (some (mkSort .zero))
  if proof matches .suffices .. then
    let (headSpan, _) ← childRegion obs.src span first.ref[6]
    return ← justify obs {node with headSpan, form := derived "6.3" 2, readings := #[← readClaim formula.bindingDomain!]} op r j none
  if operation then
    let (_, headSpan) ← childRegion obs.src span chain
    return ← justify obs {node with headSpan, form := derived "6.7" 1, readings := #[← readClaim formula]} op r j first.justification?
  if let some (_, .contradiction) := first.ending then
    let node := {node with form := derived "6.5" 3}
    if node.expansionIndex == 1 then
      return ← justify obs {node with headSpan := ⟨span.stop, span.stop⟩} op r j none
    return ← justify obs {node with readings := #[← readClaim formula]} op r j first.justification?
  if node.expansionIndex == 1 then
    let (_, headSpan) ← childRegion obs.src span first.ref[6]
    return ← justify obs {node with headSpan, form := derived "6.3" 2} op r j first.justification?
  let row := match proof with | .show .. => 3 | .have true .. => 5 | _ => 1
  justify obs {node with form := derived "6.3" row, readings := #[← readClaim formula]} op r j first.justification?

/-- What `formula`, which a split states, says as it is written, in `context`: the core proof
keeps only the heading of its case, `stated`, which may spell it another way, as `a ≠ b` for
`¬ a = b`. The two are one formula to a reader (`Arta.sameFormula`), as the reader matched them
(`matchHeadings`), or nothing is recorded; the heading's universe levels are the formula's. -/
private def listedFormula (obs : Evidence) (context : Telescope) (formula : Syntax)
    (stated : Expr) : TermElabM Expr := do
  let read ← obs.readFormula context (Arta.sourceText obs.source formula)
  unless ← withReducible (isDefEq read stated) do
    throwErrorAt formula "the formula a split states differs from the heading of its case"
  let read ← instantiateMVars read
  if read.hasMVar then throwErrorAt formula "the formula a split states is not fully read"
  return read

private partial def walk (obs : Evidence) (path : Array Nat) (proof : Proof)
    (items : Array Syntax) (within_ : Option Span := none) : TermElabM (Array Node) := do
  let src := obs.src
  let spans ← tile src items within_
  let mut nodes := #[]
  let mut p := path
  let mut current := some proof
  let mut idx := 0
  let mut slot := 0
  while let some tree := current do
    let some s := items[idx]? | throwError "missing authored sentence for {tree.ruleName} at {p}"
    let span := spans[idx]!
    let move := if Arta.isGeneralSentence s then (Arta.generalParts s).move else s
    let j ← obs.atPath p tree.ruleName
    let op := p.push 0
    let mut repeatItem := false
    let mut consumed := 1
    let (node, ds) ← withLCtx j.telescope #[] <| skeleton obs p tree span Json.null slot
    let node ← withLCtx j.telescope #[] do
      if let .split parts := tree then
        let blocks := move[0].getArgs
        unless blocks.size == parts.size do throwErrorAt s "split differs from authored parts"
        let regions ← tile src blocks (some span)
        let mut children := #[]
        for (name, sub) in parts, block in blocks, region in regions, i in [:parts.size] do
          let branch := p.push i
          let (_, bs) ← binders src j.telescope (← obs.atPath branch sub.ruleName)
          let body ← walk obs branch sub (Arta.Blocks.itemsOf block[1]).toArray (some region)
          children := children.push (child "part" (some name.toString) region bs body)
        return {node with form := derived "6.13" 1, headSpan := ⟨span.start, span.start⟩, children}
      if let .cases _ _ params side arms := tree then
        let some (r, just) := side | throwErrorAt s "missing disjunction evidence"
        let formulas := Arta.listedCases move
        let armItems := items.extract (idx+1) items.size
        unless armItems.size == arms.size && params.size == arms.size do throwErrorAt s "unmatched case arms"
        let regions ← armSpans src armItems spans.back!.stop
        unless (← obs.atPath op "O-Just").goal.consumeMData.isAppOfArity ``Or 2 do
          throwErrorAt s "expected a binary case disjunction"
        unless arms.size == 2 && formulas.size == 2 do
          throwErrorAt s "case formula count differs from disjunction"
        let mut stated := #[]
        let mut headings := #[]
        let mut children := #[]
        for (name, _, sub) in arms, i in [:arms.size] do
          let branch := p.push (i+1)
          let (decls, bs) ← binders src j.telescope (← obs.atPath branch sub.ruleName)
          let formula := match params[i]! with | .text t => t | _ => ""
          let some k := armItems.findIdx? (fun arm => Arta.sourceText obs.source arm[2][0] == formula)
            | throwErrorAt s "missing authored case arm"
          let arm := armItems[k]!
          let region := regions[k]!
          let heading := decls[0]!.type
          let t := formulas[i]!
          stated := stated.push (← src.reading (← src.span t)
            (← listedFormula obs j.telescope t heading) (some (mkSort .zero)))
          headings := headings.push (← src.reading (← src.span arm[2][0]) heading (some (mkSort .zero)))
          let body ← walk obs branch sub (Arta.Blocks.itemsOf arm[4]).toArray (some region)
          children := children.push (child "arm" (some name.toString) region bs body)
        let node := {node with span := ⟨span.start, spans.back!.stop⟩, headSpan := ⟨span.start, spans[idx+1]!.start⟩, form := derived "6.12" (if (Arta.unjustifiedPair? move).isNone then 2 else 1), children, readings := stated ++ headings}
        justify obs node op r just (Arta.justificationTerm move[7])
      else if move.isOfKind ``Arta.weClaim then
        let .have _ r _ _ (.block sub) _ := tree | throwErrorAt s "missing block"
        let items := (Arta.Blocks.itemsOf move[5]).toArray
        let (headSpan, region) ← childRegion src span items[0]!
        let body ← walk obs op sub items (some region)
        let reading ← src.reading (← src.span move[3]) (← obs.atPath op "O-Block").goal (some (mkSort .zero))
        justify obs {node with headSpan, form := derived "6.3" 4, readings := #[reading], children := #[child "block" none region #[] body]} op r (.block sub) none
      else if let some chain := move.find? (·.isOfKind ``Arta.claimChain) then
        claims obs p tree node move chain
      else if tree matches .show .. then
        let .show r _ just := tree | throwError "missing Show"
        let row := if move.isOfKind ``Arta.isContradiction then 5 else
          if move.isOfKind ``Arta.contradictsSentence then 6 else if move.isOfKind ``Arta.desiredFollows then 7 else 8
        justify obs {node with form := derived "6.5" row} op r just (Arta.justificationTerm move[5])
      else if move.isOfKind ``Arta.sufficesSentence then
        let .suffices r _ just _ := tree | throwError "missing Suffices"
        let formula := (← obs.atPath op "O-Just").goal.bindingDomain!
        let reading ← src.reading (← src.span move[5]) formula (some (mkSort .zero))
        justify obs {node with form := derived "6.13" 5, readings := #[reading]} op r just (Arta.justificationTerm move[7])
      else if let .suffices r _ just _ := tree then
        justify obs {node with form := derived "6.10" 5, headSpan := ⟨span.start, span.start⟩} op r just none
      else if let .have _ r _ _ just _ := tree then
        unless move.isOfKind ``Arta.eachChoose do throwErrorAt s "missing claim syntax"
        justify obs {node with form := derived "6.11" 5} op r just (Arta.justificationTerm move[9])
      else
        let context ← match tree with
          | .choose _ _ _ _ _ _ rest => do pure (← obs.atPath (p.push 1) rest.ruleName).telescope
          | _ => pure j.telescope
        let (form, readings, witness) ← withLCtx context #[] (declarationInputs src move ds tree j.value)
        let node := {node with form, readings, witness}
        if let .choose r _ _ _ _ just _ := tree then
          if move.isOfKind ``Arta.eachChoose then
            return ← justify obs {node with headSpan := ⟨span.stop, span.stop⟩} op r just none
          return ← justify obs node op r just (Arta.justificationTerm move[7])
        return if slot == 1 then {node with form := derived "6.10" 5} else node
    nodes := nodes.push node
    if let some (i, rest) := next? tree then
      repeatItem := (tree matches .suffices ..) && !move.isOfKind ``Arta.sufficesSentence ||
        (tree matches .have ..) && (move.isOfKind ``Arta.operationSentence && slot == 0 ||
          move.isOfKind ``Arta.eachChoose || node.form == derived "6.5" 3)
      current := some rest
      p := p.push i
    else
      if tree matches .cases .. then consumed := items.size - idx
      current := none
    if repeatItem then slot := slot + 1
    else
      slot := 0
      idx := idx + consumed
  unless idx == items.size do throwError "unobserved authored sentences"
  return nodes

def capture (levels : List Name) (results : NameSet)
    (readFormula : Telescope → String → TermElabM Expr) (parsed : Parser.ParsedProof)
    (checked : HostCache) (goal : Expr) (native : IO.Ref (Array Json)) :
    TermElabM (Json × Array Node) := do
  let eliminators := checkedEliminators checked.judgments
  let src : Source := ⟨levels, id, (fun e => do return (← surfaceOccurrences eliminators e).2), native, {}⟩
  let mut nodes : Std.HashMap (Array Nat × String) CheckedJudgment := {}
  for j in checked.judgments do nodes := nodes.insert (j.path, j.rule) j
  let mut raw : Std.HashMap (Array Nat) (Array RawArgument) := {}
  for arg in checked.rawArguments do raw := raw.insert arg.path ((raw.getD arg.path #[]).push arg)
  let obs : Evidence :=
    ⟨src, nodes, raw, eliminators, results, readFormula, parsed.source, parsed.citations⟩
  let params := (← getLCtx).foldl (init := #[]) fun a d => a.push d
  let statement ← src.statement parsed.syntaxTree parsed.statement params goal
  let parts := parsed.syntaxTree[6].find? (·.isOfKind ``Arta.ProofParts.blocks)
  let items := if parsed.proof.tree matches .split .. then parts.map (fun s => #[s]) else none
  return (statement, ← walk obs #[] parsed.proof.tree (items.getD parsed.sentences))

def observe (target : Name) (levels : List Name) (results : NameSet)
    (readFormula : Telescope → String → TermElabM Expr) (parsed : Parser.ParsedProof)
    (checked : HostCache) (goal : Expr) : TermElabM Unit := do
  let some dir ← IO.getEnv "ARTA_READING_DIR" | return
  unless (← IO.getEnv "ARTA_READING_THEOREM") == some target.toString do return
  let publish ← prepare dir target (capture levels results readFormula parsed checked goal)
  publish

end ArtaCore.Input.Observation
