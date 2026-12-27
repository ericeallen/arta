import ArtaCli
import ArtaReader.Certify.Tokens
import ArtaReader.Certify.Core
import ArtaReader.Certify.RoundTrip
import ArtaReader.Theories
import ArtaReader.Prerequisites
import ArtaReader.Certify.SentenceParts

/-!
Independent reader probe for the comparison `compare_render_document.py`.

Never imports `ArtaCli.RenderDocument`. Extracts:
1. Justification spans and root `byTactic` labels (`Arta.Obligations.sentences`, `ArtaCli.Extent.of`,
   `Arta.justificationTerm`, and `AuthorReading.lean:79`'s root check).
2. Per-sentence-form formula slots and prose token spans from `Arta.Certify.Core` and
   `Arta.Certify.Tokens` (which `RenderDocument` does not consume).
3. Citation global resolutions (`Arta.Certify.RoundTrip.resolveCited` + `Scope.moduleOf`)
   and `adaptorLine` proving-theorem resolutions from Lean's elaboration `InfoTree`.
-/

open Lean Elab Command
open Arta.Certify (Span)
open Arta.Certify.Core (FormulaRole FormulaSlot ImplicitSlot Refusal Slots TransM Translated CasePattern)

/-- A reader slot and what the comparison requires of it. The reader's outer form, after
null wrappers, decides: an ordinary term must match a writer node exactly (`exact`); a word formula
or phrase is split into its positioned terms and binders, each of which must match a writer node
exactly, and its words, which no writer formula may cover. Regions the reader gives no positioned
formula for (labels, labelled lists) are `skipped`. -/
private structure RecSlot where
  start : Nat
  stop : Nat
  role : String
  exact : Bool
  pureLabel : Bool
  terms : Array (Nat × Nat)
  binders : Array (Nat × Nat)
  words : Array (Nat × Nat)
  skipped : Array (Nat × Nat)
  deriving Repr

private structure RecCitation where
  start : Nat
  stop : Nat
  fullName : String
  module : String
  deriving Repr

private structure RecSentence where
  id : Nat
  form : String
  start : Nat
  stop : Nat
  slots : Array RecSlot := #[]
  citations : Array RecCitation := #[]
  deriving Repr

private structure RecJust where
  form : String
  assign : Nat
  stop : Nat
  isTactic : Bool
  sentStart : Nat
  sentStop : Nat
  deriving Repr

private structure RecDischarge where
  start : Nat
  stop : Nat
  fullName : String
  module : String
  deriving Repr

private structure ProbeState where
  nextId : Nat := 0
  stack : Array Nat := #[]
  sentences : Array RecSentence := #[]

private def roleName : FormulaRole → String
  | .statement => "statement"
  | .value => "value"
  | .type => "type"
  | .justification => "justification"
  | .fact => "fact"
  | .judgment => "judgment"
  | .inducted => "inducted"

/-- Whether the node itself is one of the reader's word formulas, phrases or labels. -/
private def isProseKind (stx : Syntax) : Bool :=
  let k := stx.getKind
  k == ``Arta.WordFormulas.forAll ||
  k == ``Arta.WordFormulas.thereExists ||
  k == ``Arta.WordFormulas.ifThen ||
  k == ``Arta.WordFormulas.desiredResult ||
  k == ``Arta.Phrases.phrase ||
  k == ``Arta.Structures.withPhrase ||
  Arta.isLabelFormula stx ||
  k == ``Arta.labelRef ||
  k == ``Arta.labelRefs ||
  k == ``Arta.label ||
  k == ``Arta.LabelledLists.labelledBody

/-- The reader's outer form: the node under single-child null wrappers. -/
private partial def outerForm (stx : Syntax) : Syntax :=
  if stx.getKind == nullKind && stx.getNumArgs == 1 then outerForm stx[0]! else stx

private partial def isPureLabel (stx : Syntax) : Bool :=
  let k := stx.getKind
  if k == nullKind && stx.getNumArgs == 1 then isPureLabel stx[0]
  else
    Arta.isLabelFormula stx ||
    k == ``Arta.labelRef ||
    k == ``Arta.labelRefs ||
    k == ``Arta.label

private def rawSpan? (sf : ArtaCli.SourceFile) (stx : Syntax) : Option (Nat × Nat) := do
  let s ← stx.getPos?
  let e ← stx.getTailPos?
  let lo := sf.rawOffset s.byteIdx
  let hi := sf.rawOffset e.byteIdx
  guard (lo < hi)
  return (lo, hi)

/-- The positioned parts of a slot. `math` regions hold no words: an ordinary term, and the
names, separators and relation of a binder group up to its type or side. -/
private structure SlotParts where
  terms : Array (Nat × Nat) := #[]
  binders : Array (Nat × Nat) := #[]
  math : Array (Nat × Nat) := #[]
  skipped : Array (Nat × Nat) := #[]

private instance : Append SlotParts where
  append a b := {
    terms := a.terms ++ b.terms, binders := a.binders ++ b.binders,
    math := a.math ++ b.math, skipped := a.skipped ++ b.skipped }

private partial def leafSpans (sf : ArtaCli.SourceFile) (stx : Syntax) : Array (Nat × Nat) :=
  match stx with
  | .atom .. | .ident .. => (rawSpan? sf stx).toArray
  | .node _ _ args => args.flatMap (leafSpans sf)
  | .missing => #[]

private def startOf? (sf : ArtaCli.SourceFile) (stx : Syntax) : Option Nat :=
  (rawSpan? sf stx).map (·.1)

mutual
private partial def slotParts (sf : ArtaCli.SourceFile) (stx0 : Syntax) : CoreM SlotParts := do
  let stx := outerForm stx0
  if !isProseKind stx then
    return match rawSpan? sf stx with
      | some sp => { terms := #[sp], math := #[sp] }
      | none => {}
  if let some (groups, cond?, body) := Arta.WordFormulas.forAllParts? stx then
    let c ← match cond? with
      | some cond => slotParts sf cond
      | none => pure {}
    return (← groupsParts sf groups) ++ c ++ (← slotParts sf body)
  if let some (groups, body) := Arta.WordFormulas.thereExistsParts? stx then
    return (← groupsParts sf groups) ++ (← slotParts sf body)
  if let some (premise, conclusion) := Arta.WordFormulas.ifThenParts? stx then
    return (← slotParts sf premise) ++ (← slotParts sf conclusion)
  if stx.getKind == ``Arta.WordFormulas.desiredResult then
    return ← match Arta.WordFormulas.desiredResultValue? stx with
      | some (_, target) => slotParts sf target
      | none => pure {}
  if stx.getKind == ``Arta.Phrases.phrase then
    return ← allParts sf (Arta.Phrases.phraseTerms stx)
  if stx.getKind == ``Arta.Structures.withPhrase then
    return ← allParts sf (← Arta.Certify.SentenceParts.withPhraseSubterms stx)
  return { skipped := (rawSpan? sf stx).toArray }

private partial def allParts (sf : ArtaCli.SourceFile) (xs : Array Syntax) : CoreM SlotParts :=
  xs.foldlM (init := {}) fun acc x => return acc ++ (← slotParts sf x)

private partial def groupsParts (sf : ArtaCli.SourceFile) (groups : Syntax) : CoreM SlotParts := do
  let mut out : SlotParts := {}
  for g in Arta.Binders.groupsOf groups do
    let names := g.names.filterMap fun n => rawSpan? sf n.raw
    out := out ++ { binders := names }
    let upTo (side : Syntax) : SlotParts :=
      match rawSpan? sf g.ref, startOf? sf side with
      | some (lo, _), some hi => if lo < hi then { math := #[(lo, hi)] } else {}
      | _, _ => {}
    match g.domain with
    | .none => out := out ++ { math := (rawSpan? sf g.ref).toArray }
    | .type τ => out := out ++ upTo τ.raw ++ (← slotParts sf τ.raw)
    | .pred _ _ side => out := out ++ upTo side.raw ++ (← slotParts sf side.raw)
    | .noun _ _ holes => out := out ++ (← allParts sf (holes.map (·.raw)))
  return out
end

private def within (outer inner : Nat × Nat) : Bool := outer.1 ≤ inner.1 && inner.2 ≤ outer.2

private def isTransparentWrapper (k : Name) : Bool :=
  k == ``Arta.suppositionProduction ||
  k == ``Arta.reductionProduction ||
  k == ``Arta.inductionProduction ||
  k == ``Arta.caseSplitProduction ||
  k == ``Arta.endingProduction ||
  k == ``Arta.defineSentence

private partial def collectTreeConstAt (lo hi : Nat) (t : InfoTree) : Option Name :=
  match t with
  | .context _ child => collectTreeConstAt lo hi child
  | .node info children =>
    let here? : Option Name := match info with
      | .ofTermInfo ti =>
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some s, some e =>
          if s.byteIdx == lo && e.byteIdx == hi then
            ti.expr.consumeMData.getAppFn.constName?
          else none
        | _, _ => none
      | _ => none
    here? <|> children.toList.findSome? (collectTreeConstAt lo hi)
  | .hole _ => none

private partial def collectTreeLocalFVarSpans (sf : ArtaCli.SourceFile) (t : InfoTree) :
    Array (Nat × Nat) :=
  match t with
  | .context _ child => collectTreeLocalFVarSpans sf child
  | .node info children =>
    let here := match info with
      | .ofTermInfo ti =>
        if ti.expr.consumeMData.getAppFn.isFVar then
          match rawSpan? sf ti.stx with
          | some p => #[p]
          | none => #[]
        else #[]
      | _ => #[]
    here ++ children.toList.foldl (fun acc c => acc ++ collectTreeLocalFVarSpans sf c) #[]
  | .hole _ => #[]

private def recordSlot (ref : IO.Ref ProbeState) (sf : ArtaCli.SourceFile)
    (stx : Syntax) (role : String) : CoreM Unit := do
  let some (lo, hi) := rawSpan? sf stx | return
  let ps ← ref.get
  let some curId := ps.stack.back? | return
  let parts ← slotParts sf stx
  let covered := parts.math ++ parts.terms ++ parts.binders ++ parts.skipped
  let entry : RecSlot := {
    start := lo, stop := hi, role,
    exact := !isProseKind (outerForm stx),
    pureLabel := isPureLabel stx,
    terms := parts.terms, binders := parts.binders, skipped := parts.skipped,
    words := (leafSpans sf stx).filter fun w => !covered.any (within · w)
  }
  ref.modify fun s =>
    { s with sentences := s.sentences.modify curId fun rec_ =>
        { rec_ with slots := rec_.slots.push entry } }

private def recordCitation (ref : IO.Ref ProbeState) (sf : ArtaCli.SourceFile)
    (prereqScope : Arta.Prerequisites.Scope) (stx : Syntax) : CoreM Name := do
  let resolved ← Arta.Certify.RoundTrip.resolveCited stx
  if let some (lo, hi) := rawSpan? sf stx then
    let env ← getEnv
    if env.contains resolved then
      let modName := prereqScope.moduleOf resolved
      let modStr := if modName.isAnonymous then "_stdin" else modName.toString
      let ps ← ref.get
      if let some curId := ps.stack.back? then
        let cit : RecCitation := {
          start := lo, stop := hi, fullName := resolved.toString, module := modStr
        }
        ref.modify fun s =>
          { s with sentences := s.sentences.modify curId fun rec_ =>
              { rec_ with citations := rec_.citations.push cit } }
  return resolved

private def probeSlots (ref : IO.Ref ProbeState) (bindersRef : IO.Ref (Array (Nat × Nat)))
    (proseRef : IO.Ref (Array (Nat × Nat))) (eachArgsRef : IO.Ref (Array (Nat × Nat)))
    (sf : ArtaCli.SourceFile) (prereqScope : Arta.Prerequisites.Scope) :
    Slots Arta.Certify.RoundTrip.StubM where
  «elab» slot := do
    liftM (recordSlot ref sf slot.stx (roleName slot.role))
    Arta.Certify.RoundTrip.sourceSlots.«elab» slot
  implicit
    | .cited stx =>
      liftM (recordCitation ref sf prereqScope stx)
    | .sizeOf stx => do
      liftM (recordSlot ref sf stx "value")
      Arta.Certify.RoundTrip.sourceSlots.implicit (.sizeOf stx)
    | .uniquePredicate source => do
      let (_, y, typeStx, prop) := Arta.propertyDefinitionParts (← getEnv) source
      if let some sp := rawSpan? sf y.raw then
        liftM (m := IO) (bindersRef.modify (·.push sp))
      let binding? := Arta.propertyDefinitionBinding? source
      if !typeStx.isMissing then
        let role :=
          match binding?.bind fun b => (Arta.Preamble.bindingParts b).2 with
          | some stated => if stated.isOfKind ``Arta.Preamble.typeBinding then "type" else "value"
          | none => "value"
        liftM (recordSlot ref sf typeStx role)
      if let some bindStx := binding? then
        if let some (bindLo, _) := rawSpan? sf bindStx then
          if source.getNumArgs ≥ 3 then
            let introWords := (leafSpans sf source[2]).filter fun sp => sp.2 ≤ bindLo
            unless introWords.isEmpty do
              liftM (m := IO) (proseRef.modify (· ++ introWords))
      liftM (recordSlot ref sf prop "statement")
      Arta.Certify.RoundTrip.sourceSlots.implicit (.uniquePredicate source)
    | .eachPointwise source => do
      for a in Arta.eachArguments source do
        if let some sp := rawSpan? sf a then
          liftM (m := IO) (bindersRef.modify (·.push sp))
          liftM (m := IO) (eachArgsRef.modify (·.push sp))
      Arta.Certify.RoundTrip.sourceSlots.implicit (.eachPointwise source)
    | s =>
      Arta.Certify.RoundTrip.sourceSlots.implicit s

private partial def translateRecording (ref : IO.Ref ProbeState)
    (refusalsRef : IO.Ref (Array String)) (sf : ArtaCli.SourceFile)
    (stx : Syntax) : TransM Arta.Certify.RoundTrip.StubM Translated := do
  if (Arta.namedSentence? stx).isSome then
    return ← Arta.Certify.Core.translateWith (translateRecording ref refusalsRef sf) stx
  let kind := stx.getKind
  if isTransparentWrapper kind then
    return ← Arta.Certify.Core.translateWith (translateRecording ref refusalsRef sf) stx
  let form :=
    if kind == ``Arta.generalSentence then
      let mv := (Arta.generalParts stx).move.getKind
      if mv == ``Arta.claimMove then ``Arta.claimMove else kind
    else kind
  match rawSpan? sf stx with
  | none =>
    Arta.Certify.Core.translateWith (translateRecording ref refusalsRef sf) stx
  | some (lo, hi) =>
    let id ← (liftM (m := IO) (ref.modifyGet fun s =>
      let i := s.nextId
      let rec_ : RecSentence := { id := i, form := form.toString, start := lo, stop := hi }
      (i, { s with nextId := i + 1, stack := s.stack.push i, sentences := s.sentences.push rec_ })) :
      TransM Arta.Certify.RoundTrip.StubM Nat)
    try
      tryCatchThe Refusal
        (Arta.Certify.Core.translateWith (translateRecording ref refusalsRef sf) stx)
        fun r => do
          discard <| (liftM (m := IO) (refusalsRef.modify (·.push s!"{form} [{lo},{hi}): {reprStr r.kind}: {r.why}")) :
            TransM Arta.Certify.RoundTrip.StubM Unit)
          return .frames []
    finally
      discard <| (liftM (m := IO) (ref.modify fun s =>
        { s with stack := if s.stack.back? == some id then s.stack.pop else s.stack }) :
        TransM Arta.Certify.RoundTrip.StubM Unit)

private def isProseTokenItem : Arta.Certify.Item → List Span
  | .tok (.phrase _) spans => spans
  | .tok (.word _) spans => spans
  | .tok (.lead _) spans => spans
  | .dropped spans => spans
  | _ => []

private def processCommandForProbe (sf : ArtaCli.SourceFile)
    (justsRef : IO.Ref (Array RecJust))
    (sentsRef : IO.Ref (Array RecSentence))
    (proseRef : IO.Ref (Array (Nat × Nat)))
    (bindersRef : IO.Ref (Array (Nat × Nat)))
    (dischargesRef : IO.Ref (Array RecDischarge))
    (localFVarsRef : IO.Ref (Array (Nat × Nat)))
    (refusalsRef : IO.Ref (Array String))
    (cmd : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let prereqScope ← Command.liftTermElabM Arta.Prerequisites.scope
  let trees := (← IO.wait (← getInfoState).substituteLazy).trees

  -- Record local fvar term spans (for distinguishing shadowed citations)
  for t in trees do
    let fvs := collectTreeLocalFVarSpans sf t
    unless fvs.isEmpty do
      localFVarsRef.modify (· ++ fvs)

  -- 1. Independent justifications + AuthorReading root byTactic test
  for s in Arta.Obligations.sentences env cmd do
    if let some j := s.justification? then
      let ext := ArtaCli.Extent.of j
      let a := sf.rawOffset ext.assign
      let b := sf.rawOffset ext.stop
      let body? := Arta.justificationTerm (mkNullNode #[j])
      let isTac := body?.any (·.isOfKind ``Lean.Parser.Term.byTactic)
      let (sLo, sHi) := (rawSpan? sf s.stx).getD (a, b)
      justsRef.modify (·.push {
        form := s.stx.getKind.toString, assign := a, stop := b,
        isTactic := isTac, sentStart := sLo, sentStop := sHi
      })

  -- 2. Discharges (`Arta.Theories.adaptorLine`) resolved from Lean's elaboration InfoTree
  let inner := ArtaCli.unwrapCommandIn cmd
  if inner.isOfKind ``Arta.Theories.adaptorLine && inner.getNumArgs ≥ 8 then
    if let some (cLo, cHi) := rawSpan? sf cmd then
      let targetStx := inner[7]
      let resolved? : Option Name ←
        match targetStx.getPos?, targetStx.getTailPos? with
        | some s, some e =>
          let fromTree := trees.toList.findSome? (collectTreeConstAt s.byteIdx e.byteIdx)
          match fromTree with
          | some nm => pure (some nm)
          | none =>
            if !targetStx.isIdent && targetStx.getNumArgs ≥ 2 then
              match Arta.Numbering.numberText? targetStx[1] with
              | some num => liftCoreM (Arta.Numbering.resolve? num)
              | none => pure none
            else pure none
        | _, _ => pure none
      if let some fullName := resolved? then
        let modName := prereqScope.moduleOf fullName
        let modStr := if modName.isAnonymous then "_stdin" else modName.toString
        dischargesRef.modify (·.push {
          start := cLo, stop := cHi, fullName := fullName.toString, module := modStr
        })

  -- 3. Proof blocks via `Arta.Certify.Tokens` + `Arta.Certify.Core`
  let blocks := (Arta.Certify.byBlocks cmd).filter fun b =>
    (Arta.Certify.blockSentences b[1]).any (Arta.Certify.isArtaSentence env)
  for b in blocks do
    let ss := Arta.Certify.blockSentences b[1]
    -- Core sentence-form slots & citations (run first so `eachChoose` arguments read as binders
    -- are known before classifying `Tokens.Item.dropped`)
    let stateRef ← IO.mkRef ({} : ProbeState)
    let eachArgsRef ← IO.mkRef #[]
    let slots := probeSlots stateRef bindersRef proseRef eachArgsRef sf prereqScope
    let res ← liftCoreM ((Arta.Certify.Core.sentencesOf (translateRecording stateRef refusalsRef sf) ss).run { slots } |>.run {} |>.run)
    match res with
    | .ok _ => pure ()
    | .error r =>
      refusalsRef.modify (·.push s!"{reprStr r.kind}: {r.why}")
    let ps ← stateRef.get
    sentsRef.modify (· ++ ps.sentences)
    let eachArgs ← eachArgsRef.get

    -- Tokens prose spans (phrases/words/leads/dropped, excluding `eachChoose` arguments that
    -- SentenceParts reads as binders) and binder spans (`nameTok` / `.binderNames`)
    let (tokItems, tokState) ← liftCoreM ((Arta.Certify.sentences Arta.Certify.sentence ss).run
      { recordSyntax := true })
    let mut pSpans : Array (Nat × Nat) := #[]
    for item in tokItems do
      let isDropped := match item with | .dropped _ => true | _ => false
      for sp in isProseTokenItem item do
        let lo := sf.rawOffset sp.start
        let hi := sf.rawOffset sp.stop
        if lo < hi && !(isDropped && eachArgs.any fun a => within (lo, hi) a) then
          pSpans := pSpans.push (lo, hi)
    proseRef.modify (· ++ pSpans)
    let mut bSpans : Array (Nat × Nat) := #[]
    for rec_ in tokState.recorded do
      if rec_.role == .binderName then
        for p in rec_.parts do
          if let some sp := rawSpan? sf p then
            bSpans := bSpans.push sp
      else if rec_.role == .hole then
        if rec_.item matches .hole .binderNames _ then
          for p in rec_.parts do
            if p.isIdent then
              if let some sp := rawSpan? sf p then
                bSpans := bSpans.push sp
            else if p.getKind == ``Arta.Binders.groups then
              for g in Arta.Binders.groupsOf p do
                for n in g.names do
                  if let some sp := rawSpan? sf n.raw then
                    bSpans := bSpans.push sp
    unless bSpans.isEmpty do
      bindersRef.modify (· ++ bSpans)

private partial def probeLoop (sf : ArtaCli.SourceFile)
    (justsRef : IO.Ref (Array RecJust))
    (sentsRef : IO.Ref (Array RecSentence))
    (proseRef : IO.Ref (Array (Nat × Nat)))
    (bindersRef : IO.Ref (Array (Nat × Nat)))
    (dischargesRef : IO.Ref (Array RecDischarge))
    (localFVarsRef : IO.Ref (Array (Nat × Nat)))
    (refusalsRef : IO.Ref (Array String))
    (messages : IO.Ref MessageLog) : Frontend.FrontendM Unit := do
  let (done, logged) ← ArtaCli.processCommand
  messages.modify (· ++ logged)
  let cmd := (← get).commands.back!
  Frontend.runCommandElabM (processCommandForProbe sf justsRef sentsRef proseRef bindersRef dischargesRef localFVarsRef refusalsRef cmd)
  unless done do
    probeLoop sf justsRef sentsRef proseRef bindersRef dischargesRef localFVarsRef refusalsRef messages

private def knownFormsJson : Json :=
  let forms :=
    (Arta.Certify.clauses.map (·.1.toString)).filter
      (fun s => ![
        "Arta.suppositionProduction", "Arta.reductionProduction",
        "Arta.inductionProduction", "Arta.caseSplitProduction",
        "Arta.endingProduction", "Arta.defineSentence"
      ].contains s)
    ++ ["Arta.claimMove", "Arta.Theories.adaptorLine"]
  toJson forms.eraseDups

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: compare_render_probe.lean FILE"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let path := System.FilePath.mk file
  let setup ← ArtaCli.interpretedFileSetup path
  let snapshot ← ArtaCli.SourceSnapshot.read path
  let sf := snapshot.sourceFile
  let justsRef ← IO.mkRef #[]
  let sentsRef ← IO.mkRef #[]
  let proseRef ← IO.mkRef #[]
  let bindersRef ← IO.mkRef #[]
  let dischargesRef ← IO.mkRef #[]
  let localFVarsRef ← IO.mkRef #[]
  let refusalsRef ← IO.mkRef #[]
  let { messages, .. } ← ArtaCli.elaborateWith path setup (input? := some sf.raw)
    (probeLoop sf justsRef sentsRef proseRef bindersRef dischargesRef localFVarsRef refusalsRef)
  let errors := (messages.toList.filter (·.severity == .error)).length
  let justs ← justsRef.get
  let sents ← sentsRef.get
  let prose ← proseRef.get
  let binders ← bindersRef.get
  let discharges ← dischargesRef.get
  let localFVars ← localFVarsRef.get
  let refusals ← refusalsRef.get
  let justsJson := justs.map fun j => json% {
    "form": $(j.form),
    "assign": $(j.assign),
    "stop": $(j.stop),
    "isTactic": $(j.isTactic),
    "sentStart": $(j.sentStart),
    "sentStop": $(j.sentStop)
  }
  let sentsJson := sents.map fun s => json% {
    "form": $(s.form),
    "start": $(s.start),
    "stop": $(s.stop),
    "slots": $(s.slots.map fun sl => json% {
      "start": $(sl.start),
      "stop": $(sl.stop),
      "role": $(sl.role),
      "exact": $(sl.exact),
      "pureLabel": $(sl.pureLabel),
      "terms": $(sl.terms.map fun (a, b) => json% [$(a), $(b)]),
      "binders": $(sl.binders.map fun (a, b) => json% [$(a), $(b)]),
      "words": $(sl.words.map fun (a, b) => json% [$(a), $(b)]),
      "skipped": $(sl.skipped.map fun (a, b) => json% [$(a), $(b)])
    }),
    "citations": $(s.citations.map fun c => json% {
      "start": $(c.start),
      "stop": $(c.stop),
      "fullName": $(c.fullName),
      "module": $(c.module)
    })
  }
  let proseJson := prose.map fun (a, b) => json% [$(a), $(b)]
  let bindersJson := binders.map fun (a, b) => json% [$(a), $(b)]
  let dischargesJson := discharges.map fun d => json% {
    "start": $(d.start),
    "stop": $(d.stop),
    "fullName": $(d.fullName),
    "module": $(d.module)
  }
  let localFVarsJson := localFVars.map fun (a, b) => json% [$(a), $(b)]
  IO.println (json% {
    "file": $(file),
    "errors": $(errors),
    "knownForms": $(knownFormsJson),
    "justifications": $(justsJson),
    "sentences": $(sentsJson),
    "proseSpans": $(proseJson),
    "binderSpans": $(bindersJson),
    "discharges": $(dischargesJson),
    "localFVarSpans": $(localFVarsJson),
    "coreRefusals": $(refusals)
  }).compress
  return 0
