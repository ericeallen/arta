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

def sourceScope (snapshot : Validate.Snapshot) : SourceScope := {
  sentence := snapshot.sentence
  lctx := snapshot.lctx
  localInstances := snapshot.localInstances
  sectionFVars := snapshot.sectionFVars
  conditions? := snapshot.conditions?
  statement? := snapshot.statement? }

structure Request where
  slot : FormulaSlot
  marker : ArtaSemantics.Term
  caseHeader : Bool := false

structure NameRequest where
  ref : Syntax
  marker : Name
  operation : Bool := false

structure Located where
  path : List Nat
  token : Nat

/-- Markers identify positions, not formulas: no emitted term determines its source slot. -/
def marker (i : Nat) : ArtaSemantics.Term :=
  RoundTrip.sourceTerm s!"_arta_formula_slot_{i}"

def mark (requests : IO.Ref (Array Request)) (slot : FormulaSlot)
    (caseHeader : Bool := false) : Slots.FillM ArtaSemantics.Term := do
  let i := (← requests.get).size
  let term := marker i
  requests.modify (·.push { slot, marker := term, caseHeader })
  return term

/-- A disjunction's written pattern is a formula too. Constructor patterns retain the shape
resolved by the walk; the round trip must compare their source tokens separately. -/
def markingSlots (walked : Validate.WalkRecord) (requests : IO.Ref (Array Request))
    (names : IO.Ref (Array NameRequest)) (log : IO.Ref Slots.ProofSlots) : Core.Slots Slots.FillM where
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
    | s => Slots.implicitFor walked log s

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

/-- The snapshot used to fill a source formula, without consulting the emitted formula. -/
def snapshotFor? (record : Validate.WalkRecord) (slot : FormulaSlot) : Option SourceScope := do
  let range ← Slots.rangeOf? slot.stx
  (Slots.snapshotFor? record range slot.point).map sourceScope

/-- Every reading of the same source sentence, including repeated case scopes. The existing
slot locator selects the innermost source range; equal ranges retain all of the walk's scopes. -/
def snapshotScopes (record : Validate.WalkRecord) (slot : FormulaSlot) : List SourceScope :=
  match snapshotFor? record slot with
  | none => []
  | some selected =>
    let range := Slots.rangeOf? selected.sentence
    record.snapshots.toList.filterMap fun snapshot => do
      if snapshot.replayed then none else
      if Slots.rangeOf? snapshot.sentence == range then some (sourceScope snapshot) else none

/-- Snapshot numbering agrees with the checker's context entry by entry. The names are restored
from the certified context when elaborating; generated binder names are immaterial. -/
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
    unless decl.userName.eraseMacroScopes == entry.name.eraseMacroScopes do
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
              let expected ← Discharge.unerase fvarOf entry.type
              Meta.check expected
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

/-- Rebind section notation to the reconstructed context; an outside variable cannot be smuggled
into elaboration by the walk's section map. -/
def sections (record : Validate.WalkRecord) (snapshot : SourceScope)
    (scope : Discharge.Scope) : Except String (NameMap Expr) := do
  let variables := Slots.variablesOf record snapshot.lctx
  let numbering := Slots.numberingOf record snapshot.lctx
  let mappings := variables.filterMap fun id =>
    ((numbering[id]?).bind (scope.fvarOf[·]?)).map fun rebound => (Expr.fvar id, Expr.fvar rebound)
  let originalFVars := mappings.map (·.1)
  let reboundFVars := mappings.map (·.2)
  let mut result : NameMap Expr := {}
  for (name, value) in snapshot.sectionFVars.toList do
    for id in variables do
      if value.containsFVar id && ((numbering[id]?).bind (scope.fvarOf[·]?)).isNone then
        throw s!"source section variable `{name}` refers to an unavailable context binding"
    result := result.insert name (value.replaceFVars originalFVars reboundFVars)
  return result

/-- A case header is read in the analysis's context, before its hypothesis is introduced.
The walk records the branch scope too; discard its later binders before comparing with Γ.
Re-elaboration itself runs only in Γ, so no branch-only name can affect the source formula. -/
def caseSnapshot? (record : Validate.WalkRecord) (slot : FormulaSlot) (reading : Reading) :
    Option SourceScope := do
  let range ← Slots.rangeOf? slot.stx
  let c ← record.cases.find? fun c =>
    Slots.rangeOf? (if c.sentence.getKind == ``Arta.caseSentence then c.pattern[0] else c.pattern) == some range
  let numbering := Slots.numberingOf record c.lctx
  let lctx := (Slots.variablesOf record c.lctx).foldr (fun id ctx =>
    if (numbering[id]?).any (fun n => reading.ctx.any (·.id == n)) then ctx else ctx.erase id) c.lctx
  return { sentence := c.sentence, lctx, localInstances := c.localInstances, sectionFVars := c.sectionFVars }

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

/-- Check one source slot in a certified context, carrying only already re-elaborated links. -/
def elaborate (inputs : Discharge.Inputs) (record : Validate.WalkRecord)
    (snapshot : SourceScope) (reading : Reading) (slot : FormulaSlot)
    (earlier : Array Slots.SlotOutcome) : TermElabM Slots.SlotOutcome := do
  let scope ← Discharge.scopeOf inputs (← presentedContext record snapshot reading.ctx)
  let goal ← Discharge.termIn inputs scope reading.goal
  let sectionFVars ← match sections record snapshot scope with
    | .ok names => pure names
    | .error why => throwError "{why}"
  -- A pattern's name for a value a premise named again names, in the case's premises, the
  -- certified context's variable for it (`Slots.caseAliases`).
  let numbering := Slots.numberingOf record snapshot.lctx
  let aliases := match Slots.rangeOf? slot.stx with
    | some range => (Slots.caseAliases record range slot.point).filterMap fun (name, x) =>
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
        let abstracted := expr.abstract bound
        match eraseShared scope.numbering abstracted with
        | .error why => throwError "{why}"
        | .ok term =>
          let stated : Slots.Stated := { expr := abstracted, binders := bound.size }
          return { slot, fill := .elaborated term, stated? := some stated }) fun error => do
        match error with
        | .error ref message => throw <| .error ref (← addMessageContext message)
        | error => throw error

/-- Re-elaborate every explicit formula in the context of its actual reading. Intermediate
readings of a transformed sentence are selected by their checked snapshot, rather than by a
source formula's value. A missing reading or numbering disagreement is a refusal. Each formula
and citation receives the configured finite allowance, independently of earlier formulas. -/
def check (block : Syntax) (slots : Slots.ProofSlots) (text : Text) (readings : List Reading)
    (inputs : Discharge.Inputs) : TermElabM (Except Failure Unit) := do
  let requests ← IO.mkRef (#[] : Array Request)
  let names ← IO.mkRef (#[] : Array NameRequest)
  let log ← IO.mkRef ({ name := slots.name } : Slots.ProofSlots)
  let template ← (Core.text (Arta.Certify.blockSentences block)
    (markingSlots slots.walked requests names log)).run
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
      -- Readings visit the outer frame before the move it frames. With the same context,
      -- an aim can change the goal before an introduction reads it. Prefer that innermost
      -- checked reading; the outer goal need not bind the introduction's variable.
      for reading in candidates.reverse do
        let snapshots := if request.caseHeader then
            (caseSnapshot? slots.walked request.slot reading).toList
          else snapshotScopes slots.walked request.slot
        for snapshot in snapshots do
          match ← agreement slots.walked snapshot reading.ctx with
          | .ok () => matching := matching.push (reading, snapshot)
          | .error why => disagreement := why
      if matching.isEmpty then
        return .error (.readings s!"snapshot numbering/context disagrees at {path}: {disagreement}")
      let some sourceSentence := text.sentenceAt? location.path
        | return .error (.formulas "the emitted text has no sentence at the source position")
      let some (.formula expected) := (Print.sentence sourceSentence)[location.token]?
        | return .error (.formulas "the emitted text has no formula at the source position")
      -- Equal contexts with the same authenticated transport need only one elaboration.
      -- Different cases or transports are checked independently at a shared source sentence.
      let mut checkedContexts : List (ArtaSemantics.Context × List VariableRenaming) := []
      for (reading, snapshot) in matching do
        let scopeKey := (reading.ctx, reading.renamings)
        if checkedContexts.contains scopeKey then continue
        checkedContexts := scopeKey :: checkedContexts
        try
          let prior := earlier.filterMap fun (ctx, result) =>
            if ctx == reading.ctx then some result else none
          if arta.certify.progress.get (← getOptions) then
            let written ← RoundTrip.quoted request.slot.stx
            Progress.report slots.name s!"source formula at {path}: {written.take 160}"
          let result ← elaborate inputs slots.walked snapshot reading request.slot prior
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
          ResourceLimit.rethrow e
          let source ← RoundTrip.quoted request.slot.stx
          return .error (.formulas s!"{source}: {← e.toMessageData.toString}")
      return .ok earlier
    match outcome with
    | .error failure => return .error failure
    | .ok next => earlier := next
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
      let some recorded := Slots.snapshotFor? slots.walked range .sentence
        | return .error (.readings "the cited name has no source snapshot")
      let snapshots := slots.walked.snapshots.toList.filterMap fun snapshot =>
        if !snapshot.replayed &&
            Slots.rangeOf? snapshot.sentence == Slots.rangeOf? recorded.sentence then
          some (sourceScope snapshot) else none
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
  return .ok ()

end Arta.Certify.Formulas
