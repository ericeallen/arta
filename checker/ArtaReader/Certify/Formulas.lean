import ArtaReader.Certify.Diagnostics
import ArtaReader.Certify.Extract
import ArtaReader.Certify.Inputs
import ArtaReader.Certify.Progress
import ArtaSemantics.Readings

/-!
# Source formulas in the proved checker's contexts

A second translation assigns opaque markers to source slots. Their positions in the printer's
output locate the corresponding terms of the emitted text without using their values. Each
written formula is elaborated again in the context reported by `readingsOf`, against its goal.
The walk's snapshots are checked as numbered contexts before their section-variable mappings
are reused. Justifications are supplied by position and are never elaborated here.

A sentence that the text writes once can be read in several cases, and each of them is a reading of
its own, for its formulas and for what it leaves implicit (`checkImplicit`): the same words can speak
of other variables there.

The model has no universe levels, so no claim says that a formula has those of the proof's. Each
formula of a split on a disjunction is therefore compared with the kernel proof's here, before its
levels are dropped (`splitMismatch?`). Those of other sentences only the validator compares. A
substitution can change a level, so the formulas of a split are compared in each replay too
(`checkReplays`).

The relation takes the text of a replay to be the replayed block's under the replay's substitution, whose
claims are checked like any other's. The source has only the block's words, which speak there of what their
names mean where the replay stands. So each name must mean there what it means in the block
(`checkReplayedNames`). That is not all that the words need: a formula can be elaborated otherwise by an
instance that is new at the replay. Only the validator reads the sentences of a replay in full.
-/

namespace Arta.Certify.Formulas

open Lean Meta Elab Term
open ArtaSemantics hiding Term
open Core (FormulaSlot SlotPoint)

inductive Failure where
  | readings (why : String)
  | formulas (why : String)

/-- Only the source scope needed for re-elaboration; the goal always comes from Reading. -/
structure SourceScope where
  sentence : Syntax
  lctx : LocalContext
  localInstances : LocalInstances
  sectionFVars : NameMap Expr
  /-- The conditions and the statement's items labels name there, in the walk's context. -/
  conditions? : Option (Array Expr) := none
  statement? : Option (Array Expr) := none
  /-- The kernel proof at the sentence, and at the heading of a disjunction's case the formula written
  there with the disjunct it states, both in the walk's context: what a split's formulas are compared
  with (`splitFormulas`). -/
  proof? : Option Expr := none
  heading? : Option (Syntax × Expr) := none

def sourceScope (snapshot : Validate.Snapshot) : SourceScope := {
  sentence := snapshot.sentence
  lctx := snapshot.lctx
  localInstances := snapshot.localInstances
  sectionFVars := snapshot.sectionFVars
  conditions? := snapshot.conditions?
  statement? := snapshot.statement?
  proof? := snapshot.proof? }

structure Request where
  slot : FormulaSlot
  marker : ArtaSemantics.Term
  caseHeader : Bool := false

structure NameRequest where
  ref : Syntax
  marker : Name
  operation : Bool := false

/-- What a sentence read in more than one case leaves implicit: its value in the reading that fills
it, a marker in the place of each term (`markTerms`). -/
structure ImplicitRequest where
  slot : Core.ImplicitSlot
  range : Nat × Nat
  marked : slot.Value

structure Located where
  path : List Nat
  token : Nat

/-- What the emitted text has where the template has a marker. -/
def Located.emitted? (location : Located) (text : Text) : Option Token := do
  (Print.sentence (← text.sentenceAt? location.path))[location.token]?

/-- Markers identify positions, not formulas: no emitted term determines its source slot. -/
def marker (i : Nat) : ArtaSemantics.Term :=
  RoundTrip.sourceTerm s!"_arta_formula_slot_{i}"

/-- The marker of the `i`th term of the implicit item `request`, by its number. -/
def implicitMarker (request i : Nat) : ArtaSemantics.Term :=
  RoundTrip.sourceTerm s!"_arta_implicit_slot_{request}_{i}"

/-- The value of the implicit item `request`, a marker in the place of each term; and its terms. -/
def markTerms (request : Nat) (slot : Core.ImplicitSlot) (value : slot.Value) :
    slot.Value × Array ArtaSemantics.Term :=
  (slot.mapTermsM (m := StateM (Array ArtaSemantics.Term)) (fun term => do
    let i := (← get).size
    modify (·.push term)
    return implicitMarker request i) value).run #[]

def mark (requests : IO.Ref (Array Request)) (slot : FormulaSlot)
    (caseHeader : Bool := false) : Slots.FillM ArtaSemantics.Term := do
  let i := (← requests.get).size
  let term := marker i
  requests.modify (·.push { slot, marker := term, caseHeader })
  return term

/-- A disjunction's written pattern is a formula too. Constructor patterns retain the shape
resolved by the walk; the round trip must compare their source tokens separately. What else a
sentence leaves implicit is filled in its first reading, which is enough where it has no other. -/
def markingSlots (walked : Validate.WalkRecord) (requests : IO.Ref (Array Request))
    (names : IO.Ref (Array NameRequest)) (implicits : IO.Ref (Array ImplicitRequest))
    (log : IO.Ref Slots.ProofSlots) : Core.Slots Slots.FillM where
  «elab» := fun slot => mark requests slot
  implicit
    | .cited ref => do
      let marker := Name.num `_arta_cited_source (← names.get).size
      names.modify (·.push { ref, marker })
      return marker
    | .operation ref => do
      let marker := Name.num `_arta_operation_source (← names.get).size
      names.modify (·.push { ref, marker, operation := true })
      return marker
    | .pattern p => do
      match ← Slots.implicitFor walked log (.pattern p) with
      | .premise _ =>
        let written := if p.getKind == nullKind then p[0] else p
        return Core.CasePattern.premise
          (← mark requests { stx := written, role := .statement, expected := .prop } true)
      | value => return value
    | slot => do
      let value ← Slots.implicitFor walked log slot
      let some range := slot.ref?.bind Slots.rangeOf? | return value
      if (Slots.readingsAt walked range .sentence).size ≤ 1 then return value
      let (marked, _) := markTerms (← implicits.get).size slot value
      implicits.modify (·.push { slot, range, marked })
      return marked

/-- The innermost sentence printing a marker. Its path uses the semantics' own block slots. -/
partial def locate (text : Text) (needle : Token)
    (pathPrefix : List Nat := []) : Option Located := Id.run do
  let mut found : Option Located := none
  for (sentence, i) in text.zipIdx do
    let path := pathPrefix ++ [i]
    if let some token := (Print.sentence sentence).idxOf? needle then
      found := some { path, token }
    for (body?, k) in sentence.slots.zipIdx do
      if let some body := body? then
        if let some nested := locate body needle (path ++ [k]) then found := some nested
  return found

/-- Every reading of the same source sentence, including repeated case scopes, without consulting
the emitted formula. -/
def snapshotScopes (record : Validate.WalkRecord) (slot : FormulaSlot) : List SourceScope :=
  match Slots.rangeOf? slot.stx with
  | none => []
  | some range => (Slots.readingsAt record range slot.point).toList.map sourceScope

/-- Snapshot numbering agrees with the checker's context entry by entry. The names are restored
from the certified context when elaborating; generated binder names are immaterial. A variable that the
text does not name has no name in the walk (`Cases.unnamed`), and the proof's in the checker's context. -/
def agreement (record : Validate.WalkRecord) (snapshot : SourceScope)
    (ctx : ArtaSemantics.Context) : TermElabM (Except String Unit) := do
  let variables := Slots.variablesOf record snapshot.lctx
  let numbering := Slots.numberingOf record snapshot.lctx
  for sourceId in variables do
    unless (numbering[sourceId]?).any (fun n => ctx.any (·.id == n)) do
      let sourceName := (snapshot.lctx.find? sourceId).map (·.userName)
      let sourceNumber := numbering[sourceId]?
      return .error s!"source variable {sourceId.name} ({sourceName}, #{sourceNumber}) has no certified context entry"
  for entry in ctx do
    let id? := variables.find? fun id => numbering[id]? == some entry.id
    if id?.isNone && entry.kind == .gone then continue
    let some id := id? | return .error s!"certified entry #{entry.id} `{entry.name}` has no source variable"
    let some decl := snapshot.lctx.find? id | return .error s!"source declaration for #{entry.id} is missing"
    unless Cases.isUnnamed decl.userName || decl.userName.eraseMacroScopes == entry.name.eraseMacroScopes do
      return .error s!"entry #{entry.id} is named `{decl.userName}`, certified as `{entry.name}`"
    match eraseShared numbering (← instantiateMVars decl.type) with
    | .error why => return .error s!"type of entry #{entry.id}: {why}"
    | .ok type => unless Slots.sameUpToBinderNames type entry.type do
        -- A kernel lambda can expand an abbreviation in a hypothesis's type while the
        -- Rule.assume application retains it. Compare types under the exact same numbered
        -- source variables, and ask the kernel to check rfl as well. Values stay structural.
        let equal ← withoutModifyingState do
          let fvarOf := variables.foldl (init := {}) fun map id =>
            match numbering[id]? with
            | some n => map.insert n id
            | none => map
          let scope : Discharge.Scope := {
            lctx := snapshot.lctx, localInstances := snapshot.localInstances, numbering, fvarOf
            fvars := snapshot.lctx.foldl (init := #[]) fun xs d => xs.push (.fvar d.fvarId) }
          scope.run <| tryCatchRuntimeEx
            (do
              let expected ← Discharge.uneraseChecked fvarOf entry.type
              unless ← isDefEq decl.type expected do return false
              Discharge.kernelRfl scope decl.type expected none
              return true)
            fun error => do
              -- Sibling cases can use the same numbered fields at different types.
              -- An ill-typed candidate is not this source scope; keep looking for
              -- its actual reading. Resource failures are not scope mismatches.
              if Discharge.isResourceFailure error then throw error
              return false
        unless equal do
          let detail := (Slots.firstDifference (Slots.eraseBinderNames type)
            (Slots.eraseBinderNames entry.type)).map Slots.differenceText |>.getD "different terms"
          return .error s!"entry #{entry.id} `{entry.name}` has a different type: source {detail}"
    match entry.value?, decl.value? with
    | none, none => pure ()
    | some value, some expression =>
      match eraseShared numbering (← instantiateMVars expression) with
      | .ok actual => unless Slots.sameUpToBinderNames actual value do
          return .error s!"entry #{entry.id} `{entry.name}` has a different local value"
      | .error why => return .error s!"value of entry #{entry.id}: {why}"
    | _, _ => return .error s!"entry #{entry.id} `{entry.name}` disagrees on local-value status"
  return .ok ()

/-- The full agreement check, retaining its Boolean interface for scope selection. -/
def agrees (record : Validate.WalkRecord) (snapshot : SourceScope) (ctx : ArtaSemantics.Context) :
    TermElabM Bool := return (← agreement record snapshot ctx).isOk

/-- How to say in the reconstructed context what the walk's context at `snapshot` says: each
variable by the one of its number. None of a term with a variable that has no binding there. -/
def rebinding (record : Validate.WalkRecord) (snapshot : SourceScope) (scope : Discharge.Scope) :
    Expr → Option Expr :=
  let numbering := Slots.numberingOf record snapshot.lctx
  let images := (Slots.variablesOf record snapshot.lctx).map fun id =>
    (id, (numbering[id]?).bind (scope.fvarOf[·]?))
  let mappings := images.filterMap fun (id, image?) =>
    image?.map fun rebound => (Expr.fvar id, Expr.fvar rebound)
  let originalFVars := mappings.map (·.1)
  let reboundFVars := mappings.map (·.2)
  fun e =>
    if images.any fun (id, image?) => image?.isNone && e.containsFVar id then none
    else some (e.replaceFVars originalFVars reboundFVars)

/-- Rebind section notation to the reconstructed context; an outside variable cannot be smuggled
into elaboration by the walk's section map. -/
def sections (record : Validate.WalkRecord) (snapshot : SourceScope)
    (scope : Discharge.Scope) : Except String (NameMap Expr) := do
  let rebind := rebinding record snapshot scope
  let mut result : NameMap Expr := {}
  for (name, value) in snapshot.sectionFVars.toList do
    let some value := rebind value
      | throw s!"source section variable `{name}` refers to an unavailable context binding"
    result := result.insert name value
  return result

/-- How many formulas a reading of the sentence reads in the header of a case, or of a group of cases.
What a group says of its cases, the `S` of `In the case p, S`, is read again in each of them, without
the header. -/
def headersRead : Sentence → Nat
  | .mk (.scope (.named patterns) :: _) _ _ _ _ => patterns.length
  | .mk _ _ _ (.split (.case ..)) _ => 1
  | _ => 0

/-- Each of `readings`, the checker's of some `what`, with a source of its own: the first of `sources`,
what the walk made of the same, whose scope agrees with it. No source is left over: what only one side
reads would be compared with nothing. -/
def paired {α : Type} (record : Validate.WalkRecord) (what : String) (readings : List Reading)
    (sources : Array α) (scopeFor : Reading → α → SourceScope) :
    TermElabM (Except String (Array (Reading × α))) := do
  let mut unread := sources
  let mut found : Array (Reading × α) := #[]
  for reading in readings do
    let mut own? : Option (α × Nat) := none
    let mut disagreement := "the walk resolved it fewer times"
    for (source, i) in unread.zipIdx do
      match ← agreement record (scopeFor reading source) reading.ctx with
      | .ok () =>
        own? := some (source, i)
        break
      | .error why => disagreement := why
    let some (source, i) := own?
      | return .error s!"a checker reading of a {what} has no source {what}: {disagreement}"
    found := found.push (reading, source)
    unread := unread.eraseIdxIfInBounds i
  unless unread.isEmpty do return .error s!"a source {what} has no checker reading"
  return .ok found

/-- The formula that the header of the disjunction's case `c` writes. -/
def headerFormula (c : Validate.ResolvedCase) : Syntax :=
  if c.sentence.getKind == ``Arta.caseSentence then c.pattern[0] else c.pattern

/-- Each reading of a formula in the header of a disjunction's case, `readings`, with the scope of one
of `resolved`, the cases that the walk resolved from such formulas, and the disjunct that case states.
Under `In each case,` one header is read once for each case above it, each time of a disjunct of its
own.

A header is read in the analysis's context, before its hypothesis is introduced. The walk records the
branch scope too; discard its later binders before comparing with Γ. Re-elaboration itself runs only
in Γ, so no branch-only name can affect the source formula. -/
def pairedCases (record : Validate.WalkRecord) (resolved : Array Validate.ResolvedCase)
    (readings : List Reading) : TermElabM (Except String (Array (Reading × SourceScope))) := do
  -- With its later binders discarded, a case under more variables agrees with a reading under fewer.
  -- The reading's own case is the smallest that agrees.
  let smallestFirst := resolved.qsort fun a b =>
    (Slots.variablesOf record a.lctx).size < (Slots.variablesOf record b.lctx).size
  let scopeFor (reading : Reading) (c : Validate.ResolvedCase) : SourceScope :=
    let numbering := Slots.numberingOf record c.lctx
    let lctx := (Slots.variablesOf record c.lctx).foldr (fun id ctx =>
      if (numbering[id]?).any (fun n => reading.ctx.any (·.id == n)) then ctx else ctx.erase id) c.lctx
    { sentence := c.sentence, lctx, localInstances := c.localInstances
      sectionFVars := c.sectionFVars, heading? := c.disjunct?.map (headerFormula c, ·) }
  return (← paired record "case" readings smallestFirst scopeFor).map
    (·.map fun (reading, c) => (reading, scopeFor reading c))

/-! ## The universe levels of a split's formulas -/

/-- What a formula that a split on a disjunction writes must be, its universe levels included. -/
structure SplitFormula where
  /-- The proof's formula for it, in the walk's context; for `the cases of h`, the proof `h`. -/
  proved : Expr
  /-- For the second formula of a pair with no reason, the first, whose negation it must be, and the
  proof's formula for that one. -/
  denied? : Option (Syntax × Expr) := none

/-- The formulas that a split on a disjunction writes at `snapshot`, each with what it must be: those of
the sentence that opens it, or a case's header; none if no such split is there. A list of cases where
the proof has no such split is refused. -/
def splitFormulas (snapshot : SourceScope) : Except String (Array (Syntax × SplitFormula)) := do
  if let some (written, proved) := snapshot.heading? then return #[(written, { proved })]
  let sentence := snapshot.sentence
  let move := if isGeneralSentence sentence then (generalParts sentence).move else sentence
  let split? := snapshot.proof?.bind (Validate.ruleArgs? · ``Rule.disjunctionCases 4)
  if move.isOfKind ``enumeratedCases then
    let items := listedCases move
    let disjuncts := (split?.map fun args => Cases.disjunctsUpTo args[0]! items.size).getD #[]
    unless disjuncts.size == items.size do
      throw "the proof has no such split where the text lists these cases"
    let first? := (unjustifiedPair? move).bind fun (first, _) => disjuncts[0]?.map (first, ·)
    return (items.zip disjuncts).mapIdx fun i (item, proved) =>
      (item, { proved, denied? := if i == 1 then first? else none })
  if move.isOfKind ``casesSentence then
    return (split?.map fun args => (move[5], { proved := args[1]! })).toArray
  return #[]

/-- What the formula `stx`, written at `snapshot`, must be, if a split on a disjunction writes it. -/
def splitFormula? (snapshot : SourceScope) (stx : Syntax) : Except String (Option SplitFormula) :=
  return (← splitFormulas snapshot).find? (fun (written, _) =>
    Slots.rangeOf? written == Slots.rangeOf? stx) |>.map (·.2)

/-- Whether the kernel proof, read as the nodes `reads`, has a split on a disjunction with `e`, said in
`scope`, as one of its cases or as the proof that one of them holds. The walk only proposes which
formula of the proof answers to one of the text. -/
def inKernelSplit (reads : Array Read) (scope : Discharge.Scope) (e : Expr) : Bool :=
  reads.any fun read =>
    match Validate.ruleArgs? read.source ``Rule.disjunctionCases 4 with
    | none => false
    | some args =>
      let here (e : Expr) := e.replace fun
        | .fvar id => ((read.levels.idxOf? id).bind (scope.fvarOf[·]?)).map .fvar
        | _ => none
      let statement := here args[0]!
      here args[1]! == e || (Cases.disjunctsOf statement).size.any fun n _ =>
        (Cases.disjunctsUpTo statement (n + 1)).contains e

/-- Why `written`, a formula of a split elaborated here, does not fit the split once universe levels
count; none if it fits. It must be `proved`, the proof's formula, with any definition unfolded, as a
claim allows. The second formula of a pair with no reason must also be the negation of the first,
with only reducible definitions unfolded, as the reader has it (`isNegationOf`); `denied?` is that
first formula and the proof's. The levels that the text leaves open are chosen to fit, one choice
for both formulas of a pair. -/
def splitMismatch? (written proved : Expr) (denied? : Option (Expr × Expr)) :
    MetaM (Option String) := do
  let same (transparencies : List TransparencyMode) (a b : Expr) : MetaM Bool :=
    transparencies.anyM fun transparency =>
      checkpointDefEq (mayPostpone := false) <| withTransparency transparency <| isDefEq a b
  let shown (e : Expr) : MetaM String := withOptions (pp.universes.set · true) do
    return (Format.nest 2 (.line ++ (← ppExpr (← instantiateMVars e)))).pretty
  let isProofs := same [.reducible, .default, .all]
  unless ← isProofs written proved do
    return some s!"with its universe levels it is not the proof's formula,{← shown proved}"
  if let some (denied, provedFirst) := denied? then
    unless (← isProofs denied provedFirst) && (← same [.reducible] written (mkNot denied)) do
      return some s!"with its universe levels it is not the negation of the first formula,{
        ← shown denied}\nso the split owes its reason"
  return none

/-- Where the checker reads a formula's context. A supposition's induction clause is read
at its continuation, after the hypothesis is introduced; its printed formula stays on the
original header. An absent continuation is a refusal. -/
def contextPath? (point : SlotPoint) (path : List Nat) : Option (List Nat) :=
  match point with
  | .sentence => some path
  | .caseBranch => some (path ++ [0, 0])
  | .afterSupposition => path.getLast?.map fun i => path.dropLast ++ [i + 1]

/-- Retain the source's type abbreviations after checking every entry against the reading.
Inversion can unfold a field's type in the kernel lambda. Reconstructing that unfolded spelling
would change implicit arguments in the same written formula. Agreement checks each conversion
with the kernel; values, names, numbers and the certificate's claim contexts stay unchanged. -/
def presentedContext (record : Validate.WalkRecord) (snapshot : SourceScope)
    (ctx : ArtaSemantics.Context) : TermElabM ArtaSemantics.Context := do
  let .ok () ← agreement record snapshot ctx
    | throwError "source type presentation has no matching certified context"
  let variables := Slots.variablesOf record snapshot.lctx
  let numbering := Slots.numberingOf record snapshot.lctx
  ctx.mapM fun entry => do
    let some id := variables.find? (fun id => numbering[id]? == some entry.id)
      | return entry
    let some decl := snapshot.lctx.find? id | throwError "missing source declaration"
    let .ok type := eraseShared numbering (← instantiateMVars decl.type)
      | throwError "source type presentation does not erase"
    return { entry with type }

/-- Check one source slot in a certified context, carrying only already re-elaborated links. Returned
with it, for a formula of a split (`split?`), is why the formula does not fit once universe levels
count (`splitMismatch?`). What it is compared with must be in the kernel proof (`reads`). -/
def elaborate (inputs : Discharge.Inputs) (record : Validate.WalkRecord)
    (snapshot : SourceScope) (reading : Reading) (slot : FormulaSlot)
    (split? : Option SplitFormula) (reads : Array Read)
    (earlier : Array Slots.SlotOutcome) : TermElabM (Slots.SlotOutcome × Option String) := do
  -- A split's formula is read where the walk read it: another case's variables can have other levels.
  let inputs ← if split?.isNone then pure inputs else do
    let (own, _) ← Inputs.recordedScope record snapshot.lctx {}
    pure { inputs with sourceOf := own.source }
  let scope ← Discharge.scopeOf inputs (← presentedContext record snapshot reading.ctx)
  let goal ← Discharge.termIn inputs scope reading.goal
  let sectionFVars ← match sections record snapshot scope with
    | .ok names => pure names
    | .error why => throwError "{why}"
  -- A pattern's name for a value a premise named again names, in the case's premises, the
  -- certified context's variable for it (`Slots.caseAliases`).
  let numbering := Slots.numberingOf record snapshot.lctx
  let aliases := match Slots.rangeOf? slot.stx with
    | some range => (Slots.caseAliases record snapshot.lctx range slot.point).filterMap fun (name, x) =>
      ((numbering[x]?).bind (scope.fvarOf[·]?)).map fun rebound => (name, Expr.fvar rebound)
    | none => #[]
  -- What labels name, carried from the walk's context into this one through the model, as the
  -- goal is (`ArtaReader.Labels`).
  let carried (items? : Option (Array Expr)) : TermElabM (Option (Array Expr)) := do
    let some items := items? | return none
    let erased ← Slots.withWalkScope snapshot.lctx snapshot.localInstances snapshot.sectionFVars do
      items.mapM fun e => (Slots.eraseUnder record snapshot.lctx #[] e : MetaM _)
    let mut out := #[]
    for t in erased do
      match t with
      | .ok t => out := out.push (← Discharge.termIn inputs scope t)
      | .error _ => return none
    return some out
  let labels : Arta.Labels.Scope :=
    { conditions? := ← carried snapshot.conditions?, statement? := ← carried snapshot.statement? }
  Arta.Labels.withScope labels <|
  scope.run <| withTheReader Term.Context ({ · with sectionFVars }) do
    -- The printed justification is already anchored to the original kernel leaf. Read its
    -- actual existential type, never elaborate its source or trust a proposed witness type.
    -- A choice after a reason with a proof (`Rule.because`) is justified in the context with
    -- the reason, which the sentence's reading outside it does not bind: read there, its own
    -- formula, the reason's, needs no existential type.
    let choice? ← match reading.sentence with
      | .mk _ _ _ (.bind _ (some (.mk _ (.term proof)))) _ =>
        try pure (some (← inferType (← Discharge.termIn inputs scope proof)))
        catch _ => pure none
      | _ => pure none
    -- Infer the whole written form once, as the native reader does. Re-elaborating its
    -- property after prebinding variables can change aliases and instance paths.
    let sourceBinders? ← Slots.sourceFor slot choice?
    Slots.withBinders goal slot.under (choice? := choice?) (sourceBinders? := sourceBinders?) fun bound =>
      tryCatchRuntimeEx (do
        let expr ← Slots.withAliases aliases do
          match sourceBinders? with
          | none => Slots.elaborate earlier snapshot.sentence slot goal bound
          | some source => Slots.instantiateSource source bound
        let expr ← instantiateMVars expr
        -- Universe holes are omitted by erasure, just as in Slots.eraseUnder.
        -- An unresolved term hole would change the formula and must still refuse.
        if expr.hasExprMVar then throwError "the re-elaborated formula has term metavariables"
        for finding in ← Junk.requiredDomainFindings expr do
          throwErrorAt slot.stx finding.messageData
        let mismatch? ← split?.bindM fun split => do
          let ofProof (e : Expr) : TermElabM Expr := do
            let some e := rebinding record snapshot scope e
              | throwError "the proof's formula refers to an unavailable context binding"
            unless inKernelSplit reads scope e do
              throwError "the kernel proof has no split with this formula"
            return e
          let why? ← splitMismatch? expr (← ofProof split.proved) <|
            ← split.denied?.mapM fun (first, proved) =>
              return (← Slots.elaborate earlier snapshot.sentence { slot with stx := first } goal bound,
                ← ofProof proved)
          why?.mapM fun why => return s!"{← RoundTrip.quoted slot.stx}: {why}"
        let abstracted := expr.abstract bound
        match eraseShared scope.numbering abstracted with
        | .error why => throwError "{why}"
        | .ok term =>
          let stated : Slots.Stated := { expr := abstracted, binders := bound.size }
          return ({ slot, fill := .elaborated term, stated? := some stated }, mismatch?)) fun error => do
        match error with
        | .error ref message => throw <| .error ref (← addMessageContext message)
        | error => throw error

/-- Check that what a sentence leaves implicit has, in each reading the walk made of it, the terms that
the emitted text gives it, under the renamings of the checker's reading there. The text's own were
read in the first case alone, and in another case the same words can speak of other variables. -/
def checkImplicit (record : Validate.WalkRecord) (template text : Text) (readings : List Reading)
    (number : Nat) (request : ImplicitRequest) : TermElabM (Except Failure Unit) :=
  withCurrHeartbeats do
  let some ref := request.slot.ref? | return .ok ()
  let what := s!"{← RoundTrip.quoted ref}: its {request.slot.kindName}, which it leaves implicit,"
  for snapshot in Slots.readingsAt record request.range .sentence do
    let value ← match ← Slots.implicitIn record snapshot request.slot with
      | .ok value => pure value
      | .error why => return .error (.formulas s!"{what} is not read in each case: {why}")
    let (marked, terms) := markTerms number request.slot value
    unless marked == request.marked do
      return .error (.formulas s!"{what} differs from the emitted text's in one of its cases")
    for (term, i) in terms.zipIdx do
      -- A term that the core leaves out of the text is in no claim.
      let some location := locate template (.formula (implicitMarker number i)) | continue
      let some (.formula emitted) := location.emitted? text
        | return .error (.formulas s!"{what} is absent from the emitted text")
      let own ← (readings.filter (·.path == location.path)).filterM fun reading =>
        agrees record (sourceScope snapshot) reading.ctx
      if own.isEmpty then
        return .error (.readings s!"{what} has a case with no checker reading at {location.path}")
      for reading in own do
        let expected := reading.renamings.foldl (fun term mapping => term.rename mapping.apply) emitted
        unless Slots.sameUpToBinderNames term expected do
          let detail := (Slots.firstDifference (Slots.eraseBinderNames term)
            (Slots.eraseBinderNames expected)).map Slots.differenceText |>.getD "different terms"
          return .error (.formulas s!"{what} differs from the emitted term in one of its cases: {detail}")
  return .ok ()

/-- Check the formulas of the splits on a disjunction that replays read again, in the opening sentences
and in the headers of cases: each reading that the walk made of one takes one of the checker's
(`replays`), and its formula is compared with the kernel proof's there, levels included. `slots` are
the source's formulas, which the replays read. The result is as `check`'s. -/
def checkReplays (inputs : Discharge.Inputs) (record : Validate.WalkRecord) (reads : Array Read)
    (slots : Array FormulaSlot) (replays : Diagnostics.Replays) :
    TermElabM (Except Failure (Option String)) := do
  let openings ← match (record.snapshots.filter (·.replayed)).map sourceScope |>.filterM
      fun scope => return !(← splitFormulas scope).isEmpty with
    | .ok openings => pure openings
    | .error why => return .error (.readings why)
  let openings ← match ← paired record "split" replays.openings openings fun _ scope => scope with
    | .ok openings => pure openings
    | .error why => return .error (.readings s!"in a replay, {why}")
  let headers ← match ← pairedCases record
      (record.cases.filter fun c => c.replayed && c.disjunct?.isSome)
      (replays.items.flatMap fun reading => .replicate (headersRead reading.sentence) reading) with
    | .ok headers => pure headers
    | .error why => return .error (.readings s!"in a replay, {why}")
  let mut mismatch? : Option String := none
  for (reading, scope) in openings ++ headers do
    let formulas ← match splitFormulas scope with
      | .ok formulas => pure formulas
      | .error why => return .error (.readings why)
    for (written, split) in formulas do
      let some slot := slots.find? fun slot => Slots.rangeOf? slot.stx == Slots.rangeOf? written
        | return .error (.formulas "a formula of a replayed split is none of the source's")
      try
        let (_, why?) ← withCurrHeartbeats <|
          elaborate inputs record scope reading slot (some split) reads #[]
        mismatch? := mismatch?.orElse fun _ => why?
      catch e =>
        Unanswered.rethrow e
        return .error (.formulas
          s!"{← RoundTrip.quoted written}, in a replay: {← e.toMessageData.toString}")
  return .ok mismatch?

/-- What `meaning?` knows of `x`, or else of what `x` is a field of: `h.mp` is `h`'s unless something is named
`h.mp`, as Lean resolves a name among the variables. -/
def firstKnown? {α : Type} (meaning? : Name → Option α) : Name → Option α
  | .anonymous => none
  | .str outer field => meaning? (.str outer field) <|> firstKnown? meaning? outer
  | .num outer i => meaning? (.num outer i) <|> firstKnown? meaning? outer

/-- A name that a block writes, where it writes it. -/
structure WrittenName where
  name : Name
  site : Syntax
  /-- Whether a formula has it, rather than a reason that cites it or a sentence that gives it. -/
  inFormula : Bool
  /-- Whether it cites a result, by its name, its number or a word for it, which no constant need have. -/
  result : Bool := false

/-- The names that `stx` writes outside its justifications. A term has also those that its notations stand for,
since a book's can stand for a name that is looked up where the notation is used
(`Structures.notationCommand`); a hygienic one is no variable's. -/
partial def writtenNames (isTerm : SyntaxNodeKind → Bool) (isFormula : Syntax → Bool) (stx : Syntax) :
    TermElabM (Array WrittenName) := do
  if stx.isOfKind ``Arta.justification then return #[]
  if stx.isIdent then return #[{ name := stx.getId, site := stx, inFormula := isFormula stx }]
  unless isTerm stx.getKind do return ← stx.getArgs.flatMapM (writtenNames isTerm isFormula)
  let names := (Names.identsIn stx ++ Names.identsIn (← liftMacroM <| expandMacros stx)).map (·.getId)
  return names.filter (!·.hasMacroScopes) |>.map ({ name := ·, site := stx, inFormula := true })

/-- The result that a reason cites, as a name that a fact of the context could have too. -/
def NameRequest.written? (request : NameRequest) : Option WrittenName := do
  if request.operation then none
  let name ← if request.ref.isIdent then some (identName request.ref)
    else (request.ref.isLit? scientificLitKind).map .mkSimple
  return { name, site := request.ref, inFormula := false, result := true }

/-- Where the walk read the words at `range` of a block, each time that it read them where they stand: the innermost
sentence that has them, or the case whose heading has them, which is no sentence of its own. -/
def scopesAt (record : Validate.WalkRecord) (range : Nat × Nat) : Array (LocalContext × LocalInstances) :=
  let read := (record.snapshots.filter (!·.replayed)).map (fun s => (s.sentence, s.lctx, s.localInstances)) ++
    (record.cases.filter (!·.replayed)).map fun c => (c.sentence, c.lctx, c.localInstances)
  let around := read.filterMap fun (sentence, scope) => do
    let whole ← Slots.rangeOf? sentence
    if Slots.within range whole then some (whole.2 - whole.1, scope) else none
  let innermost? := (around.map (·.1)).toList.min?
  around.filterMap fun (length, scope) => if some length == innermost? then some scope else none

/-- Whether a formula that has `x` binds it itself, as `∀ id : ℕ, id = id` does: the formula then reads the same where
something else has that name. -/
def bindsItself (record : Validate.WalkRecord) (x : WrittenName) : TermElabM Bool := do
  let some range := Slots.rangeOf? x.site | return false
  let around := record.elaborations.filter fun formula => (Slots.rangeOf? formula.stx).any (Slots.within range)
  around.anyM fun formula => do
    let readBeside (name : Name) : TermElabM (Option Expr) :=
      Slots.withWalkScope formula.lctx formula.localInstances formula.sectionFVars <|
        withLocalDeclD name (mkConst ``PUnit [1]) fun _ => withoutModifyingState <|
          Unanswered.trial? <| Validate.elabHere formula.stx formula.expected? formula.ensureType
    let some usual ← readBeside (← mkFreshUserName x.name) | return false
    return (← readBeside x.name).any (· == usual)

/-- Whether `x` is the name of a rule at the head of a case's pattern, as `succ` in `Case succ j` is, each time that the
walk read the case, in the block and at a replay of it. The case is matched with its rule by that word, so nothing is
looked up by it. In a case that is read as a value, as a computation's is, each name is looked up. -/
def namesCaseRule (record : Validate.WalkRecord) (x : WrittenName) : Bool := Id.run do
  let some site := Slots.rangeOf? x.site | return false
  let cases := record.cases.filter fun c => Slots.rangeOf? (headerFormula c) == some site
  return !cases.isEmpty && cases.all fun c => c.disjunct?.isNone && c.matchedRule?.any fun rule =>
    (Cases.ruleHead? (headerFormula c) rule).any fun (head, _) => head.getId == x.name

/-- Check that the names of each block that a replay reads again mean at the replay what they mean in the block
(`starts` are the checker's readings of the replays' beginnings): a variable is the same one, or the replay's `let`
has put another in its place; what the block's own sentences introduce, the replay's introduce again; and
any other name is no variable's at the replay either, unless its formula binds it, or it names the rule of a case. -/
def checkReplayedNames (record : Validate.WalkRecord) (slots : Array FormulaSlot)
    (cited : Array NameRequest) (starts : List Reading) : TermElabM (Except Failure Unit) := do
  let replays ← match ← paired record "replay" starts record.replays fun _ replay =>
      { sentence := mkNullNode replay.sentences.toArray, lctx := replay.lctx
        localInstances := replay.localInstances, sectionFVars := replay.sectionFVars } with
    | .ok replays => pure replays
    | .error why => return .error (.readings why)
  let isTerm := Justification.termKindsIn (← getEnv)
  for (reading, replay) in replays do
    let inBlock (stx : Syntax) : Bool := (Slots.rangeOf? stx).any fun range =>
      replay.sentences.any fun s => (Slots.rangeOf? s).any (Slots.within range)
    let slots := slots.filter fun slot => slot.role != .justification && inBlock slot.stx
    let isFormula (stx : Syntax) : Bool := (Slots.rangeOf? stx).any fun range =>
      slots.any fun slot => (Slots.rangeOf? slot.stx).any (Slots.within range)
    let written := (← replay.sentences.toArray.flatMapM (writtenNames isTerm isFormula)).filter
      (!namesCaseRule record ·)
    let results := cited.filter (inBlock ·.ref) |>.filterMap (·.written?)
    let numbering := Slots.numberingOf record replay.lctx
    let variables := Slots.variablesOf record replay.lctx
    for x in written ++ results do
      let here? := (firstKnown? reading.ctx.named? x.name).bind fun entry =>
        variables.find? (numbering[·]? == some entry.id)
      let scopes := (Slots.rangeOf? x.site).elim #[] (scopesAt record)
      if scopes.isEmpty then
        return .error (.readings s!"{← RoundTrip.quoted x.site}, in a block that is replayed, has no source snapshot")
      for (lctx, localInstances) in scopes do
        let there? := (firstKnown? lctx.findFromUserName? x.name).filter (!record.outside.contains ·.fvarId)
        let same ← match there? with
          -- A name of no constant is one that the block itself binds, as the `k` of `∀ k, k = k`.
          | none =>
            if here?.isNone || !x.result && (← resolveGlobalName x.name).isEmpty then pure true
            else if x.inFormula then bindsItself record x
            else pure false
          | some there =>
            if !replay.first.contains there.fvarId then pure true
            else if here?.any fun here => here == there.fvarId || replay.lets.contains here then pure true
            -- The core has a cited fact by its name, which the replay's reading looks up again.
            else if x.inFormula then pure false
            else withLCtx lctx localInstances (isProp there.type)
        unless same do
          return .error (.formulas s!"{← RoundTrip.quoted x.site}: `{x.name}` means another thing where a \
            replay reads it again")
  return .ok ()

/-- Whether two readings are of one sentence, in one context and against one goal. -/
def sameReading (a b : Reading) : Bool :=
  a.path == b.path && a.renamings == b.renamings && a.goal == b.goal && a.ctx == b.ctx

/-- Re-elaborate every explicit formula in the context of its actual reading. Intermediate
readings of a transformed sentence are selected by their checked snapshot, rather than by a
source formula's value. A missing reading or numbering disagreement is a refusal. Each formula
and citation receives the configured finite allowance, independently of earlier formulas. `reads`
are the nodes the kernel proof was read as, `replays` what replays read of splits, and `handedOn` those of
`readings` whose sentence a step hands on in the same context.

The result is the first reason, if there is one, why a formula of a split does not fit it once
universe levels count (`splitMismatch?`). It is a refusal for the caller to report after the claims:
they judge the same formulas without levels, so one that differs otherwise is refused by its claim. -/
def check (block : Syntax) (slots : Slots.ProofSlots) (text : Text) (readings : List Reading)
    (inputs : Discharge.Inputs) (reads : Array Read) (replays : Diagnostics.Replays) (handedOn : List Reading) :
    TermElabM (Except Failure (Option String)) := do
  let requests ← IO.mkRef (#[] : Array Request)
  let names ← IO.mkRef (#[] : Array NameRequest)
  let implicits ← IO.mkRef (#[] : Array ImplicitRequest)
  let log ← IO.mkRef ({ name := slots.name } : Slots.ProofSlots)
  let template ← (Core.text (Arta.Certify.blockSentences block)
    (markingSlots slots.walked requests names implicits log)).run
  let .ok template := template
    | return .error (.formulas "the source could not be translated for the formula round trip")

  -- Formula and resolved-citation slots are checked below. Every other printed token must
  -- already be the source's: equivalent judgments do not license changing its words.
  let citedMarkers := (← names.get).foldl (fun set request => set.insert request.marker) ({} : NameSet)
  let expected := template.print
  let actual := text.print
  unless expected.length == actual.length && (expected.zip actual).all (fun (a, b) =>
      match a, b with
      | .name name, .name _ => citedMarkers.contains name || a.erase == b.erase
      | _, _ => a.erase == b.erase) do
    return .error (.readings "the emitted text changes the source's fixed words or structure")

  -- One reading is taken out for each that is handed on, since another case can have the same one and keep it.
  let kept := handedOn.foldl (fun left on => left.eraseP (sameReading on)) readings
  let mismatch ← IO.mkRef (none : Option String)
  let mut earlier : Array (ArtaSemantics.Context × Slots.SlotOutcome) := #[]
  for request in ← requests.get do
    if request.slot.role == .justification then continue
    let outcome : Except Failure (Array (ArtaSemantics.Context × Slots.SlotOutcome)) ← withCurrHeartbeats do
      let mut earlier := earlier
      let some location := locate template (.formula request.marker)
        | return .error (.formulas "a written formula is absent from the core print")
      let some path := contextPath? request.slot.point location.path
        | return .error (.readings "the source formula has no context position")
      let candidates := readings.filter (·.path == path)
      if candidates.isEmpty then
        return .error (.readings s!"no checker reading for source formula at {path}")
      -- Every source scope must have a certified reading. Checking only one matching branch
      -- would silently skip another elaboration of the same written sentence.
      unless request.caseHeader do
        for snapshot in snapshotScopes slots.walked request.slot do
          unless ← candidates.anyM (fun reading => agrees slots.walked snapshot reading.ctx) do
            let detail ← match candidates.head? with
              | none => pure "no candidate scope"
              | some reading => do
                match ← agreement slots.walked snapshot reading.ctx with
                | .error why => pure why
                | .ok () => pure ""
            return .error (.readings s!"a source case scope has no checker reading at {path}: {detail}")
      let mut matching : Array (Reading × SourceScope) := #[]
      let mut disagreement := "no source snapshot"
      if request.caseHeader then
        let resolved := slots.walked.cases.filter fun c => !c.replayed && c.disjunct?.isSome &&
          Slots.rangeOf? (headerFormula c) == Slots.rangeOf? request.slot.stx
        match ← pairedCases slots.walked resolved (candidates.filter (headersRead ·.sentence > 0)) with
        | .ok own => matching := own
        | .error why => return .error (.readings s!"at {path}, {why}")
      else
        -- Readings visit the outer frame before the move it frames. With the same context,
        -- an aim can change the goal before an introduction reads it. Prefer that innermost
        -- checked reading; the outer goal need not bind the introduction's variable.
        for reading in candidates.reverse do
          for snapshot in snapshotScopes slots.walked request.slot do
            match ← agreement slots.walked snapshot reading.ctx with
            | .ok () => matching := matching.push (reading, snapshot)
            | .error why => disagreement := why
      if matching.isEmpty then
        return .error (.readings s!"snapshot numbering/context disagrees at {path}: {disagreement}")
      let some sourceSentence := text.sentenceAt? location.path
        | return .error (.formulas "the emitted text has no sentence at the source position")
      let some (.formula expected) := (Print.sentence sourceSentence)[location.token]?
        | return .error (.formulas "the emitted text has no formula at the source position")
      -- Equal contexts with the same authenticated transport and the same goal, which can give a value its type,
      -- need only one elaboration. The goal of a sentence that is handed on does not count: the goal after it does.
      -- Different cases or transports are checked independently at a shared source sentence. A split's formula
      -- is compared with its universe levels, which these contexts do not have: there the formula of
      -- the proof's must be the same too, and the walk's variables, whose types have them.
      let mut checkedContexts : List (ArtaSemantics.Term × ArtaSemantics.Context × List VariableRenaming ×
        Option (Expr × Array FVarId)) := []
      for (reading, snapshot) in matching do
        let split? ← match splitFormula? snapshot request.slot.stx with
          | .ok split? => pure split?
          | .error why => return .error (.readings why)
        let scopeKey := (reading.ctx, reading.renamings,
          split?.map fun split => (split.proved, Slots.variablesOf slots.walked snapshot.lctx))
        if checkedContexts.any fun (goal, key) =>
            key == scopeKey && (goal == reading.goal || !kept.any (sameReading reading)) then continue
        checkedContexts := (reading.goal, scopeKey) :: checkedContexts
        try
          let prior := earlier.filterMap fun (ctx, result) =>
            if ctx == reading.ctx then some result else none
          if arta.certify.progress.get (← getOptions) then
            let written ← RoundTrip.quoted request.slot.stx
            Progress.report slots.name s!"source formula at {path}: {written.take 160}"
          let (result, mismatch?) ←
            elaborate inputs slots.walked snapshot reading request.slot split? reads prior
          mismatch.modify (·.orElse fun _ => mismatch?)
          let .elaborated actual := result.fill
            | return .error (.formulas "the source formula was not re-elaborated")
          let actual := actual.foldValues (← Slots.localValues slots.walked snapshot.lctx)
          let expected := reading.renamings.foldl
            (fun term mapping => term.rename mapping.apply) expected
          unless Slots.sameUpToBinderNames actual expected do
            let source ← RoundTrip.quoted request.slot.stx
            let detail := (Slots.firstDifference (Slots.eraseBinderNames actual)
              (Slots.eraseBinderNames expected)).map Slots.differenceText |>.getD "different terms"
            return .error (.formulas s!"{source}: source formula differs from the emitted term: {detail}")
          earlier := earlier.push (reading.ctx, result)
        catch e =>
          Unanswered.rethrow e
          let source ← RoundTrip.quoted request.slot.stx
          return .error (.formulas s!"{source}: {← e.toMessageData.toString}")
      return .ok earlier
    match outcome with
    | .error failure => return .error failure
    | .ok next => earlier := next
  let written := (← requests.get).map (·.slot)
  if let .error failure ← checkReplayedNames slots.walked written (← names.get) replays.starts then
    return .error failure
  match ← checkReplays inputs slots.walked reads written replays with
  | .error failure => return .error failure
  | .ok why? => mismatch.modify (·.orElse fun _ => why?)
  for (request, number) in (← implicits.get).zipIdx do
    if let .error failure ← checkImplicit slots.walked template text readings number request then
      return .error failure
  for request in ← names.get do
    let outcome : Except Failure Unit ← withCurrHeartbeats do
      let some location := locate template (.name request.marker)
        | return .error (.formulas "a cited name is absent from the core print")
      let some sourceSentence := text.sentenceAt? location.path
        | return .error (.formulas "the emitted text has no sentence at a cited name")
      let some (.name expected) := (Print.sentence sourceSentence)[location.token]?
        | return .error (.formulas "the emitted text has no name at the source citation")
      let some range := Slots.rangeOf? request.ref
        | return .error (.readings "the cited name has no source position")
      let snapshots := (Slots.readingsAt slots.walked range .sentence).map sourceScope
      if snapshots.isEmpty then
        return .error (.readings "the cited name has no source snapshot")
      let candidates := readings.filter (·.path == location.path)
      for snapshot in snapshots do
        unless ← candidates.anyM (fun reading => agrees slots.walked snapshot reading.ctx) do
          return .error (.readings s!"a source citation scope has no checker reading at {location.path}")
      let mut matched := false
      for reading in candidates do
        for snapshot in snapshots do
          unless ← agrees slots.walked snapshot reading.ctx do continue
          matched := true
          if arta.certify.progress.get (← getOptions) then
            Progress.report slots.name s!"source citation at {location.path}: {request.ref}"
          let scope ← Discharge.scopeOf inputs reading.ctx
          let actual ← scope.run do
            if request.operation then
              let sectionFVars ← match sections slots.walked snapshot scope with
                | .ok names => pure names
                | .error why => throwError "{why}"
              return ← withTheReader Term.Context ({ · with sectionFVars }) do
                return (← Arta.derive request.ref).operationName
            if request.ref.isIdent then
              if let some localDecl := scope.lctx.findFromUserName? (identName request.ref) then
                return localDecl.userName.eraseMacroScopes
              -- A word that names nothing, but labels an axiom of a structure an instance here
              -- has, `By commutativity`, as the slots resolve it.
              if (← resolveGlobalName (identName request.ref)).isEmpty then
                if let .str .anonymous w := identName request.ref then
                  if let some proj ← (try Numbering.axiomCited? request.ref [w] catch _ => pure none)
                  then return proj
            RoundTrip.resolveCited request.ref
          unless actual == expected do
            return .error (.formulas s!"{if request.operation then "operation declaration" else "cited name"} resolves to {actual}, not emitted {expected}")
      unless matched do
        return .error (.readings s!"no matching checker context for cited name at {location.path}")
      return .ok ()
    if let .error failure := outcome then return .error failure
  return .ok (← mismatch.get)

end Arta.Certify.Formulas
