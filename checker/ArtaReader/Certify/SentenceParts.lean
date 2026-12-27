import Lean
import ArtaReader
import ArtaReader.Certify.Tokens
import ArtaReader.Certify.Core
import ArtaReader.Certify.RoundTrip

/-!
# Syntactic proof-sentence part extractor

One extractor in `ArtaReader/Certify` built directly from certify's own clause functions:
- `Arta.Certify.Core.translateWith` (`Core.clauses`) supplies every `FormulaSlot` with its live
  `Syntax` and `FormulaRole`, every resolved `ImplicitSlot.cited`, nested block boundaries via
  `Core.TransScope.onBlock?`, and any `Core.Refusal` (`.gap` or `.unread`);
- `Arta.Certify.Tokens.sentenceWith` and `Tokens.pieces` (`Tokens.clauses`) supply every phrase,
  word, lead, relation, punctuation, label, dropped word, binder name, and `TokState.problems` /
  `Hole.gap`.

For the seven proof-sentence form families where `Tokens.lean` folds mathematics into `.phrase`,
`.hole`, or `.dropped` (`eachDefine`/`defineApplied`, `eachChoose`,
`definePropertiesSentence`/`definePropertiesBlock`, `sizeInductionSentence`,
`caseSentence`/`eachCaseSentence`/`caseHeading`, multi-group `Choose` & `, for every`, and
multi-group `Let` & multi-supposition `Suppose`), the extractor uses the exact `Syntax` handed
through `Core.ImplicitSlot` and `Tokens`'s recorded items together with ArtaReader's own parsers
(`Arta.appliedParts`, `Arta.eachBinders`, `Arta.eachArguments`, `Arta.propertyDefinitionParts`,
`Arta.casePatterns`, `Arta.Binders.groupsOf`, `Arta.splitSentence?`), without copying any clause.

The walk is purely syntactic in `CoreM`: it never elaborates formula slots and never certifies.
Any sentence the walk refuses comes back as `SentenceOutcome.refused` with its exact source
extent and diagnostic, without guessing and without aborting sibling or enclosing sentences.

This module is not part of the `ArtaReader` library, so no book's build depends on it.
-/

namespace Arta.Certify.SentenceParts

open Lean
open Arta.Certify (Span Item Hole RecordedItem RecordedRole TokState TokM spanOf? spansOfItems
  blockSentences byBlocks isArtaSentence declName? identName)
open Arta.Certify.Core (FormulaRole FormulaSlot ImplicitSlot Refusal RefusalKind Slots TransM
  Translated)

/-! ## Data model -/

/-- Where a mathematical formula part was extracted from in certify's clause walk. -/
inductive FormulaOrigin where
  /-- Directly emitted by `Core.clauses` via `Core.Slots.elab`. -/
  | coreSlot
  /-- Target expression `x` of `sizeInductionSentence` via `Core.ImplicitSlot.sizeOf`. -/
  | sizeOf
  /-- Underlying type/set of `definePropertiesSentence`/`Block` via `Arta.propertyDefinitionParts`. -/
  | uniqueType
  /-- Defining predicate of `definePropertiesSentence`/`Block` via `Arta.propertyDefinitionParts`. -/
  | uniquePredicate
  /-- Mathematical pattern of `caseSentence` / `eachCaseSentence` via `Core.ImplicitSlot.pattern`. -/
  | casePattern
  /-- Prefix binder domain/condition of `eachDefine` via `Arta.appliedParts` + `Arta.eachBinders`. -/
  | eachDefineDomain
  /-- A type, set or bound that a claim's binding lists, via `Core.ImplicitSlot.binderTypes`. -/
  | claimBinding
  /-- Domain of a multi-group `Choose` / `There exist` via `Core.ImplicitSlot.witnessType`. -/
  | multiChooseDomain
  /-- Domain of a multi-group `, for every` via `Core.ImplicitSlot.generalizedProperty`. -/
  | multiGeneralizedDomain
  /-- Original binder domain/condition inside a `Case ..., where` binding (`Arta.caseBinding`). -/
  | caseBindingDomain
  deriving BEq, Repr, Inhabited

/-- One extracted formula slot with its live `Syntax`, role, source span, and optional `Core.FormulaSlot`. -/
structure FormulaPart where
  stx : Syntax
  span? : Option Span
  role : FormulaRole
  origin : FormulaOrigin := .coreSlot
  slot? : Option FormulaSlot := none
  deriving Inhabited

/-- One extracted mathematical binder / variable / parameter name with its live `Syntax`. -/
structure BinderPart where
  name : Name
  stx : Syntax
  span? : Option Span
  deriving Inhabited

/-- Kind of non-formula prose or structural piece from `Certify.Tokens`. -/
inductive PhraseKind where
  | phrase (p : ArtaSemantics.Phrase)
  | word (w : ArtaSemantics.Word)
  | lead (text : String)
  | relation (r : ArtaSemantics.Relation)
  | punct (p : ArtaSemantics.Punct)
  | binderComma
  | label
  | heading
  | operationPhrase
  | dropped
  deriving BEq, Repr, Inhabited

/-- One extracted non-formula prose or structural piece from `Certify.Tokens`. -/
structure PhrasePart where
  kind : PhraseKind
  parts : Array Syntax
  spans : List Span
  deriving Inhabited

/-- If `p` covers a single syntax node and a single non-empty span, return `(stx, span)`. -/
def PhrasePart.singleToken? (p : PhrasePart) : Option (Syntax × Span) :=
  match p.parts.toList, p.spans with
  | [stx], [sp] => if sp.start < sp.stop then some (stx, sp) else none
  | _, _ => none

/-- One cited reference resolved by `Core.clauses` (`ImplicitSlot.cited`). -/
structure CitationPart where
  stx : Syntax
  span? : Option Span
  resolved : Name
  deriving Inhabited

/-- Why the syntactic walk refused a sentence. -/
inductive RefusalReason where
  | coreGap
  | coreUnread
  | tokenProblem
  | tokenGap
  deriving BEq, Repr, Inhabited

/-- A sentence refused by the syntactic walk, carrying its extent and diagnostic without guessing. -/
structure RefusedSentence where
  stx : Syntax
  form : Name
  extent? : Option Span
  reason : RefusalReason
  why : String
  deriving Inhabited

mutual

/-- The result of extracting one proof sentence syntactically. -/
inductive SentenceOutcome where
  | ok (sent : ExtractedSentence)
  | refused (ref : RefusedSentence)
  deriving Inhabited

/-- A syntactically extracted proof sentence, built from `Certify.Core` and `Certify.Tokens`. -/
structure ExtractedSentence where
  stx : Syntax
  form : Name
  innerForms : Array Name := #[]
  extent? : Option Span
  frameOnly : Bool := false
  formulas : Array FormulaPart := #[]
  binders : Array BinderPart := #[]
  phrases : Array PhrasePart := #[]
  citations : Array CitationPart := #[]
  nestedBlock? : Option Syntax := none
  children : Array SentenceOutcome := #[]
  deriving Inhabited

end

/-- Extraction result for one ArtaReader proof block inside a command. -/
structure ProofExtraction where
  name : Name
  start : Nat
  stop : Nat
  sentences : Array SentenceOutcome
  deriving Inhabited

/-- One visual item in a proof tactic sequence, preserving `ProofParts.blocks`, `caseHeading`,
    and `scopedSentence` nesting while extracting every proof sentence via `Core` + `Tokens`. -/
inductive BlockItem where
  | proofPart (headingSpan? : Option Span) (items : Array BlockItem)
  | caseHeader (headingSpan? : Option Span) (items : Array BlockItem)
  | scoped (stx : Syntax) (extent? : Option Span) (opener : SentenceOutcome)
           (blockSpan? : Option Span) (items : Array BlockItem)
  | sentence (outcome : SentenceOutcome) (nestedSpan? : Option Span) (nestedItems : Array BlockItem)
  deriving Inhabited

/-- String tag for `RefusalReason` in document / diagnostic output. -/
def RefusalReason.tag : RefusalReason → String
  | .coreGap => "coreGap"
  | .coreUnread => "coreUnread"
  | .tokenProblem => "tokenProblem"
  | .tokenGap => "tokenGap"

/-! ## Helpers -/

private def isTransparentWrapper (k : Name) : Bool :=
  k == ``Arta.suppositionProduction ||
  k == ``Arta.reductionProduction ||
  k == ``Arta.inductionProduction ||
  k == ``Arta.caseSplitProduction ||
  k == ``Arta.endingProduction ||
  k == ``Arta.defineSentence

private partial def unwrapForm (stx : Syntax) : Syntax :=
  if let some (_, stripped) := Arta.namedSentence? stx then unwrapForm stripped
  else if stx.getKind == ``Arta.defineSentence then unwrapForm (Arta.definitionMode stx)
  else
    let unwrapped := Arta.productionMode stx
    if unwrapped != stx then unwrapForm unwrapped
    else stx

private def primaryForm (stx : Syntax) : Name :=
  let inner := unwrapForm stx
  let k := inner.getKind
  if k == ``Arta.generalSentence then
    let mv := (Arta.generalParts inner).move.getKind
    if mv == ``Arta.claimMove then ``Arta.claimMove else k
  else k

private def spansOverlap (a b : Span) : Bool :=
  a.start < b.stop && b.start < a.stop

private def overlapsAny (s : Span) (spans : Array Span) : Bool :=
  spans.any (spansOverlap s)

/-- Collect original non-empty source atoms inside `stx` whose spans do not overlap any span in
`mathSpans`. Used to refine the coarse `Tokens` items that wrap math syntax on the seven forms. -/
private partial def proseAtomsOutside (mathSpans : Array Span) :
    Syntax → Array (Syntax × Span)
  | stx@(.atom (.original ..) _) =>
    match spanOf? stx with
    | some sp => if sp.start < sp.stop && !overlapsAny sp mathSpans then #[(stx, sp)] else #[]
    | none => #[]
  | .node _ _ args => args.flatMap (proseAtomsOutside mathSpans)
  | _ => #[]

private def binderGroupOperators (g : Arta.Binders.Group) : Array PhrasePart := Id.run do
  let mut ops : Array PhrasePart := #[]
  for sep in g.nameSeparators do
    if let some sp := spanOf? sep then
      if sp.start < sp.stop then
        ops := ops.push { kind := .binderComma, parts := #[sep], spans := [sp] }
  if let some colonStx := g.typeColon? then
    if let some sp := spanOf? colonStx then
      if sp.start < sp.stop then
        ops := ops.push { kind := .punct .colon, parts := #[colonStx], spans := [sp] }
  if let some (relStx, relStr) := g.predRelation? then
    if let some sp := spanOf? relStx then
      if sp.start < sp.stop then
        ops := ops.push {
          kind := .relation (Arta.Certify.chainRelationOf relStr)
          parts := #[relStx]
          spans := [sp]
        }
  return ops

private def addBinderGroupMath (origin : FormulaOrigin) (g : Arta.Binders.Group)
    (includeNames : Bool) : Array BinderPart × Array FormulaPart × Array PhrasePart := Id.run do
  let mut bs : Array BinderPart := #[]
  let mut fs : Array FormulaPart := #[]
  if includeNames then
    for n in g.names do
      bs := bs.push { name := identName n.raw, stx := n.raw, span? := spanOf? n.raw }
  match g.domain with
  | .type τ =>
    fs := fs.push { stx := τ.raw, span? := spanOf? τ.raw, role := .type, origin }
  | .pred _ _ side =>
    fs := fs.push { stx := side.raw, span? := spanOf? side.raw, role := .value, origin }
  | .noun _ _ holes =>
    for h in holes do
      fs := fs.push { stx := h.raw, span? := spanOf? h.raw, role := .value, origin }
  | .none => pure ()
  return (bs, fs, binderGroupOperators g)

/-! ## Core syntactic collector -/

private structure CoreAccum where
  sentStack : Array Syntax := #[]
  innerForms : Array Name := #[]
  formulas : Array FormulaPart := #[]
  extraBinders : Array BinderPart := #[]
  extraOperators : Array PhrasePart := #[]
  citations : Array CitationPart := #[]
  nestedBlock? : Option Syntax := none
  frameOnly : Bool := false
  uniqueHandled : Bool := false
  multiChooseHandled : Bool := false
  multiGenHandled : Bool := false
  eachDefHandled : Bool := false
  eachChooseHandled : Bool := false

private def extractSlots (ref : IO.Ref CoreAccum) : Slots Arta.Certify.RoundTrip.StubM where
  «elab» slot := do
    let part : FormulaPart := {
      stx := slot.stx
      span? := spanOf? slot.stx
      role := slot.role
      origin := .coreSlot
      slot? := some slot
    }
    liftM (m := IO) (ref.modify fun s => { s with formulas := s.formulas.push part })
    Arta.Certify.RoundTrip.sourceSlots.«elab» slot
  implicit
    | .cited stx => do
      let resolved ← Arta.Certify.RoundTrip.resolveCited stx
      let cit : CitationPart := { stx, span? := spanOf? stx, resolved }
      liftM (m := IO) (ref.modify fun s => { s with citations := s.citations.push cit })
      return resolved
    | .sizeOf stx => do
      let part : FormulaPart := {
        stx, span? := spanOf? stx, role := .value, origin := .sizeOf
      }
      liftM (m := IO) (ref.modify fun s => { s with formulas := s.formulas.push part })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.sizeOf stx)
    | .uniquePredicate source => do
      let acc ← liftM (m := IO) ref.get
      unless acc.uniqueHandled do
        let (_, y, typeStx, propStx) := Arta.propertyDefinitionParts (← getEnv) source
        let mut bs : Array BinderPart := #[]
        if let some ySp := spanOf? y.raw then
          bs := bs.push { name := identName y.raw, stx := y.raw, span? := some ySp }
        let mut fs : Array FormulaPart := #[]
        let mut ops : Array PhrasePart := #[]
        let binding? := Arta.propertyDefinitionBinding? source
        if let some bindStx := binding? then
          ops := binderGroupOperators (Arta.Binders.groupOf bindStx)
        if !typeStx.isMissing then
          if let some tSp := spanOf? typeStx then
            -- The witness's own binding says whether `typeStx` is a type (`y : T`) or a set (`y ∈ T`),
            -- never a binding elsewhere in the sentence.
            let role : FormulaRole :=
              match binding?.bind fun b => (Arta.Preamble.bindingParts b).2 with
              | some stated => if stated.isOfKind ``Arta.Preamble.typeBinding then .type else .value
              | none => .value
            fs := fs.push { stx := typeStx, span? := some tSp, role, origin := .uniqueType }
        fs := fs.push {
          stx := propStx, span? := spanOf? propStx, role := .statement, origin := .uniquePredicate
        }
        liftM (m := IO) (ref.modify fun s => {
          s with
          uniqueHandled := true
          extraBinders := s.extraBinders ++ bs
          extraOperators := s.extraOperators ++ ops
          formulas := s.formulas ++ fs
        })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.uniquePredicate source)
    | .eachDefinitionType source => do
      let acc ← liftM (m := IO) ref.get
      unless acc.eachDefHandled do
        let parts := Arta.appliedParts source
        let mut bs : Array BinderPart := #[]
        let mut fs : Array FormulaPart := #[]
        let mut ops : Array PhrasePart := #[]
        if let some pre := parts.prefix? then
          let (groups, such?) := Arta.eachBinders pre
          for g in groups do
            let (gbs, gfs, gops) := addBinderGroupMath .eachDefineDomain g (includeNames := true)
            bs := bs ++ gbs
            fs := fs ++ gfs
            ops := ops ++ gops
          if let some p := such? then
            fs := fs.push {
              stx := p.raw, span? := spanOf? p.raw, role := .statement, origin := .eachDefineDomain
            }
        for p in parts.parameters do
          bs := bs.push { name := identName p, stx := p, span? := spanOf? p }
        if let some eqSp := spanOf? parts.equals then
          if eqSp.start < eqSp.stop then
            ops := ops.push { kind := .punct .equals, parts := #[parts.equals], spans := [eqSp] }
        liftM (m := IO) (ref.modify fun s => {
          s with
          eachDefHandled := true
          extraBinders := s.extraBinders ++ bs
          extraOperators := s.extraOperators ++ ops
          formulas := s.formulas ++ fs
        })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.eachDefinitionType source)
    | .eachPointwise source => do
      let acc ← liftM (m := IO) ref.get
      unless acc.eachChooseHandled do
        let bs := (Arta.eachArguments source).map fun a =>
          { name := identName a, stx := a, span? := spanOf? a : BinderPart }
        liftM (m := IO) (ref.modify fun s => {
          s with
          eachChooseHandled := true
          extraBinders := s.extraBinders ++ bs
        })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.eachPointwise source)
    | .witnessType witnesses property index => do
      let acc ← liftM (m := IO) ref.get
      if index == 0 && !acc.multiChooseHandled then
        let mut fs : Array FormulaPart := #[]
        let mut ops : Array PhrasePart := #[]
        for g in Arta.witnessGroups witnesses do
          let (_, gfs, gops) := addBinderGroupMath .multiChooseDomain g (includeNames := false)
          fs := fs ++ gfs
          ops := ops ++ gops
        liftM (m := IO) (ref.modify fun s => {
          s with
          multiChooseHandled := true
          extraOperators := s.extraOperators ++ ops
          formulas := s.formulas ++ fs
        })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.witnessType witnesses property index)
    | .binderTypes form => do
      -- What a claim's binding says of the names it lists: its types, sets and bounds.
      let groups := match Arta.bindingOf form with
        | .ok binding => binding.groups
        | .error _ => #[]
      let parts := groups.map (addBinderGroupMath .claimBinding · (includeNames := false))
      liftM (m := IO) (ref.modify fun s => {
        s with
        extraOperators := s.extraOperators ++ parts.flatMap (·.2.2)
        formulas := s.formulas ++ parts.flatMap (·.2.1)
      })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.binderTypes form)
    | .generalizedProperty binding => do
      let acc ← liftM (m := IO) ref.get
      unless acc.multiGenHandled do
        let groups := Arta.Binders.groupsOf binding
        let mut fs : Array FormulaPart := #[]
        let mut ops : Array PhrasePart := #[]
        if groups.size > 1 then
          for g in groups do
            ops := ops ++ binderGroupOperators g
            match g.domain with
            | .pred _ _ side =>
              fs := fs.push {
                stx := side.raw, span? := spanOf? side.raw, role := .value,
                origin := .multiGeneralizedDomain
              }
            | .noun _ _ holes =>
              for h in holes do
                fs := fs.push {
                  stx := h.raw, span? := spanOf? h.raw, role := .value,
                  origin := .multiGeneralizedDomain
                }
            | .type _ | .none => pure ()
        liftM (m := IO) (ref.modify fun s => {
          s with
          multiGenHandled := true
          extraOperators := s.extraOperators ++ ops
          formulas := s.formulas ++ fs
        })
      Arta.Certify.RoundTrip.sourceSlots.implicit (.generalizedProperty binding)
    | .pattern patStx => do
      let acc ← liftM (m := IO) ref.get
      let cur? := acc.sentStack.back?
      match cur?.map (·.getKind) with
      | some k =>
        if k == ``Arta.caseSentence then
          let cur := cur?.get!
          let fs := (Arta.casePatterns cur).map fun p =>
            { stx := p, span? := spanOf? p, role := .value, origin := .casePattern : FormulaPart }
          liftM (m := IO) (ref.modify fun s => { s with formulas := s.formulas ++ fs })
        else if k == ``Arta.eachCaseSentence then
          let f : FormulaPart := {
            stx := patStx, span? := spanOf? patStx, role := .value, origin := .casePattern
          }
          liftM (m := IO) (ref.modify fun s => { s with formulas := s.formulas.push f })
        else
          -- `Arta.caseHeading` (`Proof of the base case`): prose heading, not a formula.
          pure ()
      | none => pure ()
      Arta.Certify.RoundTrip.sourceSlots.implicit (.pattern patStx)
    | s => Arta.Certify.RoundTrip.sourceSlots.implicit s

private partial def coreWalk (ref : IO.Ref CoreAccum) (topForm : Name) (stx : Syntax) :
    TransM Arta.Certify.RoundTrip.StubM Translated := do
  if (Arta.namedSentence? stx).isSome || isTransparentWrapper stx.getKind then
    return ← Arta.Certify.Core.translateWith (coreWalk ref topForm) stx
  let k := stx.getKind
  let depth ← liftM (m := IO) (ref.modifyGet fun s =>
    let d := s.sentStack.size
    let innerForms :=
      if d > 0 && k != topForm && !s.innerForms.contains k then s.innerForms.push k
      else s.innerForms
    (d, { s with sentStack := s.sentStack.push stx, innerForms }))
  let _ := depth
  let res ← tryCatchThe Refusal
    (do
      let t ← Arta.Certify.Core.translateWith (coreWalk ref topForm) stx
      liftM (m := IO) (ref.modify fun s => { s with sentStack := s.sentStack.pop })
      return t)
    (fun r => do
      liftM (m := IO) (ref.modify fun s => { s with sentStack := s.sentStack.pop })
      throwThe Refusal r)
  return res

/-! ## Merging Core slots and Tokens recorded items -/

private def phraseKindOfToken (form : Name) (role : RecordedRole) (item : Item) : Option PhraseKind :=
  if role == .typeColon then some (.punct .colon)
  else if role == .binderComma then some .binderComma
  else
  match item with
  | .dropped _ => some .dropped
  | .tok (.phrase p) _ => some (.phrase p)
  | .tok (.word w) _ => some (.word w)
  | .tok (.lead s) _ => some (.lead s)
  | .tok (.relation r) _ => some (.relation r)
  | .tok (.punct p) _ => some (.punct p)
  | .tok (.part _) _ | .tok (.condition _) _ | .tok (.factLabel _) _ | .tok (.display _) _ =>
    some .label
  | .tok (.name _) _ =>
    if role == .binderName then none else some .label
  | .hole (.pattern _) _ =>
    if form == ``Arta.caseHeading then some .heading else some (.phrase .case)
  | .hole (.operation _) _ => some .operationPhrase
  | .hole (.condition _) _ | .hole (.equivalence _) _ => some .label
  -- The names a list binds are the sentence's binders; what else the list writes, such as the
  -- `and` of `x ∈ S and y > 0`, is prose.
  | .hole .binderNames _ => some .dropped
  | .hole (.name _ _) _ => none
  | .hole (.gap _) _ => none
  | .hole _ _ => some .dropped
  | .tok _ _ => none

private def dedupFormulas (fs : Array FormulaPart) (dropSpans : Array Span) : Array FormulaPart := Id.run do
  let mut out : Array FormulaPart := #[]
  let mut seen : Array (Nat × Nat) := #[]
  for f in fs do
    match f.span? with
    | some sp =>
      if dropSpans.any (fun d => d.start == sp.start && d.stop == sp.stop) &&
          f.origin == .coreSlot then
        continue
      let key := (sp.start, sp.stop)
      if seen.contains key then continue
      seen := seen.push key
      out := out.push f
    | none => out := out.push f
  return out.qsort fun a b =>
    let aPos := a.span?.map (·.start) |>.getD 0
    let bPos := b.span?.map (·.start) |>.getD 0
    aPos < bPos

private def dedupBinders (bs : Array BinderPart) : Array BinderPart := Id.run do
  let mut out : Array BinderPart := #[]
  let mut seen : Array (Nat × Nat) := #[]
  for b in bs do
    match b.span? with
    | some sp =>
      let key := (sp.start, sp.stop)
      if seen.contains key then continue
      seen := seen.push key
      out := out.push b
    | none => out := out.push b
  return out.qsort fun a b =>
    let aPos := a.span?.map (·.start) |>.getD 0
    let bPos := b.span?.map (·.start) |>.getD 0
    aPos < bPos

private def dedupCitations (cs : Array CitationPart) : Array CitationPart := Id.run do
  let mut out : Array CitationPart := #[]
  let mut seen : Array (Nat × Nat) := #[]
  for c in cs do
    match c.span? with
    | some sp =>
      let key := (sp.start, sp.stop)
      if seen.contains key then continue
      seen := seen.push key
      out := out.push c
    | none => out := out.push c
  return out.qsort fun a b =>
    let aPos := a.span?.map (·.start) |>.getD 0
    let bPos := b.span?.map (·.start) |>.getD 0
    aPos < bPos

private def firstTokenGap? (items : Array Item) : Option String :=
  items.findSome? fun
    | .hole (.gap why) _ => some why
    | _ => none

/-! ## Public entry points -/

mutual

/-- Extract one proof sentence syntactically, returning its updated display numbers alongside the
outcome. When `recurseNested` is `false`, `nestedBlock?` is still reported without eagerly
extracting `children` (used by `extractBlockTree` to avoid walking nested blocks twice). -/
partial def extractSentenceWithDisplays (stx : Syntax) (displays : Array String)
    (recurseNested : Bool := true) :
    CoreM (SentenceOutcome × Array String) := do
  let form := primaryForm stx
  let extent? := spanOf? stx
  let refuse (reason : RefusalReason) (why : String) :
      CoreM (SentenceOutcome × Array String) :=
    return (.refused { stx, form, extent?, reason, why }, displays)

  -- 1. Run `Core.clauses` (`Core.translateWith`) with syntactic-only slots and block interception.
  let accRef ← IO.mkRef ({} : CoreAccum)
  let slots := extractSlots accRef
  let onBlock (blockStx : Syntax) : Arta.Certify.RoundTrip.StubM Unit :=
    liftM (m := IO) (accRef.modify fun s =>
      if s.nestedBlock?.isNone then { s with nestedBlock? := some blockStx } else s)
  let coreAction : TransM Arta.Certify.RoundTrip.StubM Bool := do
    let mut allFrameOnly := true
    let mut sawAny := false
    for sub in Arta.namedChoiceSentences stx do
      let pieces := Arta.sentencePieces sub
      for piece in pieces do
        sawAny := true
        match ← coreWalk accRef form piece with
        | .frames fs =>
          if pieces.size > 1 && fs.any Arta.Certify.Core.namesFact then
            Arta.Certify.Core.gap sub "a label on a sentence the core reads as several: the \
              label names the fact the last piece leaves, but frames the first"
        | .sentence (.mk fs _ _ _ _) =>
          allFrameOnly := false
          if pieces.size > 1 && fs.any Arta.Certify.Core.namesFact then
            Arta.Certify.Core.gap sub "a label on a sentence the core reads as several: the \
              label names the fact the last piece leaves, but frames the first"
    return sawAny && allFrameOnly
  let coreRes ← ((coreAction.run { slots, onBlock? := some onBlock }).run { displays }).run
  let (coreFrameOnly, nextDisplays) ← match coreRes with
    | .error r =>
      let reason := match r.kind with
        | .gap => RefusalReason.coreGap
        | .unread => RefusalReason.coreUnread
      return ← refuse reason r.why
    | .ok (fo, st) => pure (fo, st.displays)

  -- 2. Run `Tokens.clauses` (`Tokens.sentenceWith` + `Tokens.pieces`) with syntax recording.
  let tokAction : TokM (Array Item) := do
    let mut all : Array Item := #[]
    for sub in Arta.namedChoiceSentences stx do
      for si in ← Arta.Certify.pieces (Arta.Certify.sentenceWith Arta.Certify.sentence) sub do
        all := all ++ si.frames ++ si.body
    return all
  let (tokItems, tokState) ← tokAction.run {
    displays, recordSyntax := true, skipBlocks := true
  }
  for prob in tokState.problems do
    return ← refuse .tokenProblem prob.message
  if let some why := firstTokenGap? tokItems then
    return ← refuse .tokenGap why

  -- 3. Combine Core slots + ImplicitSlot extractions + Tokens recorded items.
  let acc ← accRef.get
  let mut formulas := acc.formulas
  let mut binders := acc.extraBinders
  let mut extraOps := acc.extraOperators
  let mut dropCaseBindingSpans : Array Span := #[]
  let mut caseBindingGroups : Array Syntax := #[]

  -- Handle `Arta.caseBinding` original `Binders.group` nodes emitted by `Tokens.caseBindingItems`.
  if form == ``Arta.caseSentence then
    for rec_ in tokState.recorded do
      if rec_.role == .formula then
        for p in rec_.parts do
          if p.getKind == ``Arta.Binders.group then
            if let some gSp := spanOf? p then
              unless dropCaseBindingSpans.any (fun d => d.start == gSp.start && d.stop == gSp.stop) do
                dropCaseBindingSpans := dropCaseBindingSpans.push gSp
                caseBindingGroups := caseBindingGroups.push p
                let (gbs, gfs, gops) :=
                  addBinderGroupMath .caseBindingDomain (Arta.Binders.groupOf p) (includeNames := true)
                binders := binders ++ gbs
                formulas := formulas ++ gfs
                extraOps := extraOps ++ gops

  -- Collect live binder names from `Tokens.nameTok` and `.hole .binderNames`.
  for rec_ in tokState.recorded do
    if rec_.role == .binderName then
      for p in rec_.parts do
        if let some sp := spanOf? p then
          binders := binders.push { name := identName p, stx := p, span? := some sp }
    else if rec_.role == .hole then
      if rec_.item matches .hole .binderNames _ then
        for p in rec_.parts do
          if p.isIdent then
            if let some sp := spanOf? p then
              binders := binders.push { name := identName p, stx := p, span? := some sp }
          else if p.getKind == ``Arta.Binders.groups then
            for g in Arta.Binders.groupsOf p do
              for n in g.names do
                if let some sp := spanOf? n.raw then
                  binders := binders.push {
                    name := identName n.raw, stx := n.raw, span? := some sp
                  }

  let finalFormulas := dedupFormulas formulas dropCaseBindingSpans
  let finalBinders := dedupBinders binders
  let finalCitations := dedupCitations acc.citations

  let mathSpans : Array Span :=
    finalFormulas.filterMap (·.span?) ++ finalBinders.filterMap (·.span?)
  let citSpans : Array Span := finalCitations.filterMap (·.span?)

  -- Build disjoint prose/structural phrases from `Tokens` recorded items and reader-extracted
  -- binder/definition operators (`extraOps`).
  let mut phrases : Array PhrasePart := #[]
  let mut seenPhraseSpans : Array (Nat × Nat) := #[]
  let pushPhrase (kind : PhraseKind) (parts : Array Syntax) (spans : List Span)
      (curPhrases : Array PhrasePart) (curSeen : Array (Nat × Nat)) :
      Array PhrasePart × Array (Nat × Nat) := Id.run do
    let fresh := spans.filter fun sp =>
      sp.start < sp.stop && !curSeen.contains (sp.start, sp.stop)
    if fresh.isEmpty then return (curPhrases, curSeen)
    let mut s := curSeen
    for sp in fresh do s := s.push (sp.start, sp.stop)
    return (curPhrases.push { kind, parts, spans := fresh }, s)

  let mut extraOpSpans : Array Span := #[]
  for op in extraOps do
    let nonMath := op.spans.filter fun sp => sp.start < sp.stop && !overlapsAny sp mathSpans
    unless nonMath.isEmpty do
      (phrases, seenPhraseSpans) := pushPhrase op.kind op.parts nonMath phrases seenPhraseSpans
      for sp in nonMath do extraOpSpans := extraOpSpans.push sp

  let protectedSpans := mathSpans ++ extraOpSpans

  for rec_ in tokState.recorded do
    if rec_.role == .formula || rec_.role == .binderName then continue
    let spans := (spansOfItems [rec_.item]).filter fun sp => sp.start < sp.stop
    if spans.isEmpty then continue
    -- Skip items already accounted for as citations.
    if spans.all (fun sp => citSpans.any (fun c => c.start == sp.start && c.stop == sp.stop)) then
      continue
    let some pKind := phraseKindOfToken form rec_.role rec_.item | continue
    let overlapsProtected := spans.any (fun sp => overlapsAny sp protectedSpans)
    if !overlapsProtected then
      (phrases, seenPhraseSpans) := pushPhrase pKind rec_.parts spans phrases seenPhraseSpans
    else
      -- Coarse token item overlapping extracted math or reader-extracted operators (the seven
      -- hidden-math forms): retain remaining non-math source atoms strictly as `.dropped` prose,
      -- never inheriting `.relation`/`.punct` onto English words (`to be the unique`).
      for part in rec_.parts do
        for (atomStx, atomSp) in proseAtomsOutside protectedSpans part do
          (phrases, seenPhraseSpans) :=
            pushPhrase .dropped #[atomStx] [atomSp] phrases seenPhraseSpans

  -- Also retain non-math prose atoms inside replaced `caseBinding` groups.
  for grp in caseBindingGroups do
    for (atomStx, atomSp) in proseAtomsOutside protectedSpans grp do
      (phrases, seenPhraseSpans) :=
        pushPhrase .dropped #[atomStx] [atomSp] phrases seenPhraseSpans

  -- 4. Recursively extract child sentences of any nested block independently.
  let children ← if recurseNested then
      match acc.nestedBlock? with
      | some blockStx => extractSentences (blockSentences blockStx) nextDisplays
      | none => pure #[]
    else pure #[]

  let extracted : ExtractedSentence := {
    stx
    form
    innerForms := acc.innerForms
    extent?
    frameOnly := coreFrameOnly
    formulas := finalFormulas
    binders := finalBinders
    phrases
    citations := finalCitations
    nestedBlock? := acc.nestedBlock?
    children
  }
  return (.ok extracted, nextDisplays)

/-- Extract a sequence of proof sentences syntactically, propagating numbered displays. -/
partial def extractSentences (ss : Array Syntax) (displays : Array String := #[]) :
    CoreM (Array SentenceOutcome) := do
  let mut out : Array SentenceOutcome := #[]
  let mut curDisplays := displays
  for s in ss do
    let (outcome, nextDisplays) ← extractSentenceWithDisplays s curDisplays
    out := out.push outcome
    curDisplays := nextDisplays
  return out

end

/-- Extract one proof sentence syntactically (no slot elaboration, no certification). -/
def extractSentence (stx : Syntax) (displays : Array String := #[]) : CoreM SentenceOutcome :=
  return (← extractSentenceWithDisplays stx displays).1

/-- Extract all sentences of a tactic block (`blockSentences`). -/
def extractBlock (block : Syntax) : CoreM (Array SentenceOutcome) :=
  extractSentences (blockSentences block)

private def phraseEnvelope? (phrases : Array PhrasePart) : Option Span := Id.run do
  let mut lo? : Option Nat := none
  let mut hi? : Option Nat := none
  for p in phrases do
    for sp in p.spans do
      if sp.start < sp.stop then
        lo? := some (match lo? with | some cur => min cur sp.start | none => sp.start)
        hi? := some (match hi? with | some cur => max cur sp.stop | none => sp.stop)
  match lo?, hi? with
  | some lo, some hi => if lo < hi then some ⟨lo, hi⟩ else none
  | _, _ => none

mutual

/-- Extract one item of a proof tactic sequence as `BlockItem`(s), preserving visual nesting for
    `ProofParts.blocks`, `Arta.scopedSentence`, `Arta.caseHeading`, and sentences with nested
    proof blocks (`Core.blockOf`). -/
partial def extractBlockItem (item : Syntax) (displays : Array String) :
    CoreM (Array BlockItem × Array String) := do
  if (Arta.ProofParts.partBlocks? item).isSome then
    return ← extractBlockTree item displays
  if let some (openerStx, blockStx) := Arta.scopedSentenceParts? item then
    let (openerOut, d1) ← extractSentenceWithDisplays openerStx displays (recurseNested := false)
    let (childItems, d2) ← extractBlockTree blockStx d1
    return (#[.scoped item (spanOf? item) openerOut (spanOf? blockStx) childItems], d2)
  let (outcome, d1) ← extractSentenceWithDisplays item displays (recurseNested := false)
  match outcome with
  | .refused ref =>
    return (#[.sentence (.refused ref) none #[]], d1)
  | .ok sent =>
    if sent.form == ``Arta.caseHeading then
      let (childItems, d2) ← match sent.nestedBlock? with
        | some b => extractBlockTree b d1
        | none => pure (#[], d1)
      return (#[.caseHeader (phraseEnvelope? sent.phrases) childItems], d2)
    else
      match sent.nestedBlock? with
      | some blockStx =>
        let (childItems, d2) ← extractBlockTree blockStx d1
        return (#[.sentence (.ok sent) (spanOf? blockStx) childItems], d2)
      | none =>
        return (#[.sentence (.ok sent) none #[]], d1)

/-- Extract a proof tactic block (`tacticSeq`, `tacticSeq1Indented`, `tacticSeqBracketed`, or
    `Arta.ProofParts.blocks`) into nested `BlockItem`s in a single syntactic pass (`CoreM`). -/
partial def extractBlockTree (stx : Syntax) (displays : Array String := #[]) :
    CoreM (Array BlockItem × Array String) := do
  if let some partPairs := Arta.ProofParts.partBlocks? stx then
    let mut out : Array BlockItem := #[]
    let mut curDisplays := displays
    for (headingStx, bodyStx) in partPairs do
      let (childItems, nextDisplays) ← extractBlockTree bodyStx curDisplays
      out := out.push (.proofPart (spanOf? headingStx) childItems)
      curDisplays := nextDisplays
    return (out, curDisplays)
  if let some seqItems := Arta.Certify.tacticSeqItems? stx then
    let mut out : Array BlockItem := #[]
    let mut curDisplays := displays
    for item in seqItems do
      let (items, nextDisplays) ← extractBlockItem item curDisplays
      out := out ++ items
      curDisplays := nextDisplays
    return (out, curDisplays)
  let kind := stx.getKind
  if kind == ``Lean.Parser.Tactic.tacticSeq || kind == nullKind then
    let mut out : Array BlockItem := #[]
    let mut curDisplays := displays
    for arg in stx.getArgs do
      let (items, nextDisplays) ← extractBlockTree arg curDisplays
      out := out ++ items
      curDisplays := nextDisplays
    return (out, curDisplays)
  extractBlockItem stx displays

end

/-- The terms in the text of a `with` clause, in their order: the definition of each operation, as the equation
    `u + v = e`, and the `V` of `of V`, from which the operations are taken. A clause that does not read has none. -/
private def withClauseTerms (structName : Name) (withText : Syntax) : CoreM (Array Syntax) := do
  let some info := Arta.Structures.infoOf? (← getEnv) structName | return #[]
  let terms : Lean.Elab.Term.TermElabM (Array Syntax) := do
    let clause ← Arta.Structures.readWithClause info withText
    return (← clause.items.filterMapM (·.equation?)) ++ clause.source?.toArray
  try terms.run'.run' catch _ => return #[]

/-- Subterms of an `Arta.Structures.withPhrase`: the subject, the clause's terms (`withClauseTerms`), and the
    phrase's holes. -/
def withPhraseSubterms (stx : Syntax) : CoreM (Array Syntax) := do
  let some (structName, subject, withText, holes) := Arta.Structures.withPhraseParts? stx
    | return #[]
  return #[subject] ++ (← withClauseTerms structName withText) ++ holes

/-- `stx` with its clause's terms (`withClauseTerms`) in the place of the text of each `with` clause in it, which is one
    token to Lean's grammar. So a clause inside a larger formula shows its terms as terms too. -/
def openWithClauses (stx : Syntax) : CoreM Syntax :=
  stx.rewriteBottomUpM fun part => do
    let some (structName, _, withText, _) := Arta.Structures.withPhraseParts? part | return part
    let terms ← withClauseTerms structName withText
    return if terms.isEmpty then part else Arta.Structures.withPhraseOpened part terms

/-- Extract every ArtaReader proof block in a command (`byBlocks` + `isArtaSentence`). -/
def extractCommand (cmd : Syntax) : CoreM (Array ProofExtraction) := do
  let env ← getEnv
  let fileMap ← getFileMap
  let line (pos : Nat) : Nat := (fileMap.toPosition ⟨pos⟩).line
  let blocks := (byBlocks cmd).filter fun b =>
    (blockSentences (Arta.Certify.byBlockSeq b)).any (isArtaSentence env)
  let base := (declName? cmd).getD (.mkSimple s!"line {line ((cmd.getPos?.getD 0).byteIdx)}")
  blocks.zipIdx.mapM fun (b, i) => do
    let ss := blockSentences (Arta.Certify.byBlockSeq b)
    let start := ((ss.findSome? Syntax.getPos?).getD 0).byteIdx
    let stop := ((ss.back?.bind (·.getTailPos?)).getD 0).byteIdx
    let name := if blocks.size == 1 then base else base.appendIndexAfter (i + 1)
    let sentences ← extractSentences ss
    return { name, start, stop, sentences }

end Arta.Certify.SentenceParts
