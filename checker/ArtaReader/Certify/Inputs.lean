import ArtaReader.Certify.Slots
import ArtaReader.Certify.Discharge
import ArtaReader.Certify.Progress
import ArtaReader.Certify.Search

/-!
# Untrusted expression preferences for certified claims

The walk supplies candidates, never judgments. A source matches the claim's numbered entries
by erased type, and discharge checks each expression again in the reconstructed scope. Missing
or incompatible candidates fall back to structural un-erasure. No proof leaf supplies a context.

One thing the walk alone can say: the letters of a goal that a claim is said to be, as the text writes it,
and what the text calls the variables there (`Discharge.CompletedClaim`). Discharge computes the closing
from them again, and refuses a closing that the walk did not record. (`Slots.misnamedWitness?` does the
like for a claim that names its own witness.)
-/

namespace Arta.Certify.Inputs

open Lean Meta
open ArtaSemantics hiding Term
open Discharge

initialize registerTraceClass `arta.certify.claims

/-- One recorded scope, with its local entries and their erased types. -/
structure RecordedScope where
  entries : Array (Nat × ArtaSemantics.Term × EntryExpr) := #[]

/-- The entries of `Γ` that this recorded scope identifies by number and erased type. -/
def RecordedScope.source (recorded : RecordedScope) (Γ : ArtaSemantics.Context) : ContextSource :=
  Γ.foldl (init := {}) fun source entry =>
    match recorded.entries.find? fun (id, type, _) => id == entry.id && type == entry.type with
    | some (_, _, exact) => source.insert entry.id exact
    | none => source

/-- The same exact entry lookup, shared by ordinary selection and its finite cache. -/
def RecordedScope.entry? (recorded : RecordedScope) (id : Nat)
    (type : ArtaSemantics.Term) : Option EntryExpr :=
  (recorded.entries.find? fun (i, t, _) => i == id && t == type).map (·.2.2)

/-- Immutable entry matches prepared for one verification run. -/
abbrev SourceCache := Std.HashMap Nat
  (Array (ArtaSemantics.Term × Array (Option EntryExpr)))

/-- Removed entries retain their numbers, but cannot make an obsolete source scope preferable
to the one that contains the live continuation. Keep their matches when available. -/
def liveCoverage (ctx : ArtaSemantics.Context) (source : ContextSource) : Nat :=
  ctx.countP fun entry => entry.kind != .gone && source.contains entry.id

/-- Compute the recurring pure lookups once, before constructing the source-selection closure. -/
def prepareSources (scopes : Array RecordedScope)
    (contexts : List ArtaSemantics.Context) : SourceCache := Id.run do
  let mut cache : SourceCache := {}
  for ctx in contexts do
    for entry in ctx do
      let seen := cache[entry.id]?.getD #[]
      unless seen.any (fun (type, _) => type == entry.type) do
        let foundEntries := scopes.map (fun scope => scope.entry? entry.id entry.type)
        cache := cache.insert entry.id (seen.push (entry.type, foundEntries))
  return cache

/-- A cache miss repeats the original lookup. Prefer coverage of live entries; ties retain the
first scope. These remain untrusted preferences checked by `Discharge.scopeOf`. -/
def sourceWithCache (scopes : Array RecordedScope) (cache : SourceCache)
    (ctx : ArtaSemantics.Context) : ContextSource := Id.run do
  let mut sources : Array ContextSource := Array.replicate scopes.size {}
  for entry in ctx do
    let foundEntries : Array (Option EntryExpr) :=
      match (cache[entry.id]?.getD #[]).find? (fun (type, _) => type == entry.type) with
      | some (_, foundEntries) => foundEntries
      | none => scopes.map (fun scope => scope.entry? entry.id entry.type)
    for i in [:sources.size] do
      if let some exact := foundEntries[i]?.getD none then
        sources := sources.modify i (·.insert entry.id exact)
  return (sources.foldl (init := (({} : ContextSource), 0)) fun (best, coverage) source =>
    let found := liveCoverage ctx source
    if found > coverage then (source, found) else (best, coverage)).1

/-- An expression's erasure depends only on the numbering of its own free variables. Missing
entries remain part of the key: an erasure outside the context must still fail. -/
structure ErasureVariants where
  fvars : Array FVarId
  results : Std.HashMap (Array (Option Nat)) (Except String ArtaSemantics.Term) := {}

/-- Immutable erasures shared only while building one proof's untrusted preferences. Structural
expression equality preserves binder names, which ordinary `Expr` equality ignores. -/
abbrev ErasureCache := ExprStructMap ErasureVariants

/-- Reuse the pure erasure for exactly this expression and relevant numbering. The selected
preferences still undergo independent erasure and kernel checks in `Discharge`. -/
def eraseCached (numbering : Numbering) (expr : Expr) :
    StateT ErasureCache MetaM (Except String ArtaSemantics.Term) := do
  let variants := match (← get)[ExprStructEq.mk expr]? with
    | some variants => variants
    | none => { fvars := (collectFVars {} expr).fvarIds }
  let key := variants.fvars.map (numbering[·]?)
  if let some result := variants.results[key]? then return result
  let result := eraseShared numbering expr
  modify (·.insert (ExprStructEq.mk expr) { variants with results := variants.results.insert key result })
  return result

private def rememberCached (numbering : Numbering) (index : TermIndex) (expr : Expr) :
    StateT ErasureCache MetaM TermIndex := do
  match ← eraseCached numbering expr with
  | .ok t => return index.insert t expr
  | .error _ => return index

private def recordedScopeCached (record : Validate.WalkRecord) (lctx : LocalContext)
    (index : TermIndex) : StateT ErasureCache MetaM (RecordedScope × TermIndex) := do
  let variables := Slots.variablesOf record lctx
  let numbering := Slots.numberingOf record lctx
  let mut index := index
  let mut entries := #[]
  for fvarId in variables do
    let some id := numbering[fvarId]? | continue
    let some decl := lctx.find? fvarId | continue
    let type ← instantiateMVars decl.type
    let value? ← decl.value?.mapM instantiateMVars
    match ← eraseCached numbering type with
    | .error _ => continue
    | .ok erased =>
      entries := entries.push (id, erased, { fvarId, type, value? })
      index := index.insert erased type
      if let some value := value? then index ← rememberCached numbering index value
  return ({ entries }, index)

/-- A local context's numbered entries, and exact forms of its types and values. -/
def recordedScope (record : Validate.WalkRecord) (lctx : LocalContext) (index : TermIndex) :
    MetaM (RecordedScope × TermIndex) := do
  (recordedScopeCached record lctx index).run' {}

/-- Build preferences from recorded formula elaborations and local declarations. Sources are
chosen by matching actual numbered types; the highest coverage wins, with no claim inferred
from a mismatch. Discharge still checks every chosen entry and term independently. -/
def ofSlots (slots : Slots.ProofSlots) (contexts : List ArtaSemantics.Context := []) :
    MetaM Discharge.Inputs := StateT.run' (s := ({} : ErasureCache)) do
  let record := slots.walked
  let mut scopes : Array RecordedScope := #[]
  let mut index : TermIndex := {}
  for snapshot in record.snapshots do
    let (scope, next) ← recordedScopeCached record snapshot.lctx index
    scopes := scopes.push scope
    let numbering := Slots.numberingOf record snapshot.lctx
    index ← rememberCached numbering next (← instantiateMVars snapshot.goal)
    for expr in snapshot.conditions?.getD #[] do index ← rememberCached numbering index expr
    if let some (_, expr) := snapshot.defining? then index ← rememberCached numbering index expr
  for elaboration in record.elaborations do
    let (scope, next) ← recordedScopeCached record elaboration.lctx index
    scopes := scopes.push scope
    let numbering := Slots.numberingOf record elaboration.lctx
    index ← rememberCached numbering next (← instantiateMVars elaboration.expr)
    if let some expr := elaboration.expected? then index ← rememberCached numbering index expr
  let mut completed := #[]
  for { lctx, claim, goal, glue, written } in record.completed do
    let numbering := Slots.numberingOf record lctx
    let (.ok claim, .ok goal, .ok glue) := (← eraseCached numbering claim, ← eraseCached numbering goal,
      ← eraseCached numbering glue) | continue
    let erased ← eraseCached numbering written
    if let .ok erased := erased then index := index.insert erased written
    let names := lctx.foldl (init := {}) fun names decl =>
      match numbering[decl.fvarId]? with
      | some id => names.insert id decl.userName
      | none => names
    completed := completed.push { claim, goal, glue, written := erased, names }
  if arta.certify.progress.get (← getOptions) then
    let entries := contexts.flatMap id
    let unique := entries.foldl (init := ([] : List ArtaSemantics.Entry)) fun seen entry =>
      if seen.any (fun old => old.id == entry.id && old.type == entry.type) then seen else entry :: seen
    IO.eprintln s!"source lookup inputs: {entries.length} entries, {unique.length} distinct id/type pairs, {scopes.size} recorded scopes"
  let cache := prepareSources scopes contexts
  let built ← IO.mkRef ({} : ScopeCache)
  return { index, sourceOf := sourceWithCache scopes cache, scopes := some built, completed }

/-- Candidate types selected at actual operation sites, paired with the source's selection
rule. They guide search only: discharge independently recomputes the exact selected identities
in the full certified context. The largest implicit operand list has two equations. -/
def operationSelectionTypes (slots : Slots.ProofSlots) :
    Elab.Term.TermElabM (List (LatestSelection × ArtaSemantics.Term)) := do
  let mut found := []
  for snapshot in slots.walked.snapshots do
    unless snapshot.sentence.isOfKind ``Arta.operationSentence do continue
    let selection := Core.operationSelection snapshot.sentence[0]
    let numbering := Slots.numberingOf slots.walked snapshot.lctx
    let count := if selection == .equations then 2 else 1
    let facts ← withLCtx snapshot.lctx snapshot.localInstances <|
      Discharge.selectedOperationFacts selection count
    for fact in facts do
      if let .ok type := eraseShared numbering (← withLCtx snapshot.lctx snapshot.localInstances <| inferType fact) then
        let selected := (selection, type)
        unless found.contains selected do found := selected :: found
  return found

/-- Recorded case domains disambiguate constructors shared by nested inductive motives.
These order candidates, never bypass the independent checks or remove other assignments. -/
def casePreferences (slots : Slots.ProofSlots) : Elab.Term.TermElabM (List Search.CasePreference) := do
  let mut hints := []
  for resolved in slots.walked.cases do
    let variables := Slots.variablesOf slots.walked resolved.lctx
    if variables.size < resolved.names.size then continue
    let bound := variables.extract (variables.size - resolved.names.size) variables.size
    let mut types := #[]
    let mut complete := true
    for id in bound do
      let some decl := resolved.lctx.find? id | throwError "recorded case variable is missing"
      match ← Slots.eraseUnder slots.walked resolved.lctx #[] decl.type with
      | .ok type => types := types.push type
      | .error _ => complete := false
    if complete then
      let hint : Search.CasePreference := {
        constructor := resolved.constructor
        names := resolved.names.toList.map (·.eraseMacroScopes)
        binderTypes := types.toList }
      hints := hints ++ [hint]
  return hints

/-- Known conjunction projections for a choice's written `Because` reason. These are
untrusted candidates: KnownProof checks every intermediate type and the obligation must use
the exact projected value. No proof term is traversed to discover candidates. -/
def reasonProjections (slots : Slots.ProofSlots) : Elab.Term.TermElabM (List ArtaSemantics.Term) := do
  let mut found := []
  for snapshot in slots.walked.snapshots do
    -- `Because p, there exist …`: a general sentence whose move is a choice.
    unless Arta.isGeneralSentence snapshot.sentence do continue
    let parts := Arta.generalParts snapshot.sentence
    unless parts.move.isOfKind ``Arta.existSentence || parts.move.isOfKind ``Arta.choiceMove do
      continue
    let some because := parts.reasons.find? (·.isOfKind ``Arta.becauseReason) | continue
    let reason := because[1]
    let some outcome := slots.formulas.find? (fun outcome => outcome.slot.stx == reason)
      | continue
    let some stated := outcome.stated? | continue
    unless stated.binders == 0 do continue
    if stated.expr.hasExprMVar || stated.expr.hasAnyFVar (fun id => !snapshot.lctx.contains id) then continue
    let selected ← withoutModifyingState <|
      Slots.withWalkScope snapshot.lctx snapshot.localInstances snapshot.sectionFVars <|
        Arta.knownPart? stated.expr
    let some (_, value) := selected | continue
    let .ok erasedProof ← Slots.eraseUnder slots.walked snapshot.lctx #[] value | continue
    match erasedProof with
    | .app (.app (.app (.ref (.const `And.left)) _) _) _
    | .app (.app (.app (.ref (.const `And.right)) _) _) _ =>
      unless found.contains erasedProof do found := found ++ [erasedProof]
    | _ => pure ()
  return found

/-- The strictest presentation transparency at which a conversion succeeds. No successful
comparison is reused: discharge repeats it and also asks the kernel to check `rfl`. -/
def transparencyFor (inputs : Discharge.Inputs) (Γ : ArtaSemantics.Context)
    (a b : ArtaSemantics.Term) (cap : Transparency := .all) : MetaM (Except String Transparency) :=
  withoutModifyingState do
    tryCatchRuntimeEx
      (do
        Progress.report .anonymous s!"conversion selection: context ({Γ.length} entries)"
        let scope ← scopeOf inputs Γ
        Progress.report .anonymous "conversion selection: terms"
        let ea ← termIn inputs scope a
        let eb ← termIn inputs scope b
        Progress.report .anonymous "conversion selection: presentation"
        for transparency in [Transparency.reducible, .instances, .default, .all] do
          if cap.rank < transparency.rank then continue
          let saved ← saveState
          if ← scope.run <| withTransparency (transparencyMode transparency) (isDefEq ea eb) then
            return .ok transparency
          saved.restore
        return .error "no presentation transparency makes the conversion hold")
      fun error => do
        if Discharge.isResourceFailure error then throw error
        return .error (← error.toMessageData.toString)

/-- Assert exactly a claim returned by the checker, using the strictest conversion
transparency, inspection's first named attempt, or the kind's recomputation. -/
def assertion (inputs : Discharge.Inputs) (claim : TrustedClaim) :
    MetaM (Except String Discharge.Assertion) := do
  match claim with
  | .conv Γ a b =>
    return (← transparencyFor inputs Γ a b).map fun t => ⟨claim, .kernel t⟩
  | .convWithin cap Γ a b =>
    return (← transparencyFor inputs Γ a b cap).map fun t => ⟨claim, .kernel t⟩
  | .evident .. => return .ok ⟨claim, .inspection "grind"⟩
  | _ => return .ok ⟨claim, .recompute⟩

/-- A short name for a claim in diagnostics, without printing its potentially large terms. -/
def kind : TrustedClaim → String
  | .conv .. | .convWithin .. => "conv" | .evident .. => "evident" | .eliminator .. => "eliminator"
  | .recursor .. => "recursor" | .unfolds .. => "unfolds" | .given .. => "given"
  | .latestEquations .. => "latestEquations" | .derives .. => "derives" | .isProp .. => "isProp" | .implication .. => "implication"
  | .fields .. => "fields" | .premises .. => "premises"

/-- Independent refusal of one actual checker claim, with its position and exact contextual
identity. Resource/runtime exceptions are thrown, never represented as rejected claims. -/
structure ClaimFailure where
  position : Nat
  claim : TrustedClaim
  why : String
  /-- The claims after it that are refused too. -/
  later : List TrustedClaim

/-- The existing concise diagnostic, without rendering potentially enormous model terms. -/
def ClaimFailure.message (failure : ClaimFailure) : String :=
  s!"claim {failure.position + 1}: ({kind failure.claim}): {failure.why}"

/-- Discharge the actual checker output, and report every claim that is refused, the first with the
reason. Each claim is discharged by itself, so one refused here is refused in every other candidate
too, and refinement can leave all of them out at once. The typed failure supports it without guessing
identity from a diagnostic string. Once a claim is refused, a later discharge that cannot complete
ends the pass, which has its answer already. -/
def dischargeClaimsDetailed (inputs : Discharge.Inputs) (claims : List TrustedClaim)
    (name : Name := .anonymous) : MetaM (Except ClaimFailure Unit) := do
  let mut refused? : Option ClaimFailure := none
  for h : i in [:claims.length] do
    let claim := claims[i]
    trace[arta.certify.claims] "claim {i + 1}: {repr claim}"
    Progress.report name s!"claim {i + 1}/{claims.length} ({kind claim}): begin"
    let discharged : MetaM (Except String Unit) := withCurrHeartbeats do
      Progress.report name s!"claim {i + 1}/{claims.length} ({kind claim}): assertion"
      let verdict ← match ← assertion inputs claim with
        | .error why => pure (.error why)
        | .ok asserted =>
          Progress.report name s!"claim {i + 1}/{claims.length} ({kind claim}): discharge"
          Discharge.discharge inputs asserted
      Progress.report name s!"claim {i + 1}/{claims.length} ({kind claim}): finished"
      return verdict
    match refused? with
    | none =>
      if let .error why := ← discharged then
        refused? := some { position := i, claim, why, later := [] }
    | some first =>
      let verdict? ← tryCatchRuntimeEx (some <$> discharged) fun error =>
        if error.isInterrupt then throw error else return none
      let some verdict := verdict? | break
      if verdict matches .error _ then
        refused? := some { first with later := first.later ++ [claim] }
  return match refused? with
    | none => .ok ()
    | some first => .error first

/-- String-reporting compatibility wrapper; runtime failures still propagate unchanged. -/
def dischargeClaims (inputs : Discharge.Inputs) (claims : List TrustedClaim) :
    MetaM (Except String Unit) := do
  return (← dischargeClaimsDetailed inputs claims).mapError (·.message)

end Arta.Certify.Inputs
