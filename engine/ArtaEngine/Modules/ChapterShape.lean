module
public import ArtaEngine.Modules.SourceShape

public section
/-! # Validated chapter shapes

Freeze the declarations, byte spans, scopes, and citation holes of one parsed chapter into an
immutable `ChapterShape` shared by both page rendering and challenge checking.

**Validation at the constructor boundary.** `ChapterShape` hides its constructor (`private mk ::`)
behind `ChapterShape.ofReadings`. Every invariant downstream consumers assume is checked once here:
non-anonymous chapter identity, no self or duplicate imports, strictly increasing scope boundaries
starting at byte 0 within `namespaceRoot`, distinct non-anonymous row owners in each scope,
non-overlapping written spans, generated declarations contained inside their written parent's span,
safe exported constants, and closed de Bruijn and universe scopes across all headers, definitions,
recursor rules, and citation holes.

**Single-pass bounded term inspection.** `InterfaceTerm.fold` and `foldHeader` walk `Lean.Expr`
through `Structural.transform` with an explicit node budget and a separate universe-node budget,
returning `.unavailable` on exhaustion instead of unbounded recursion. `ParameterCursor` tracks
which `forallE` binders belong to the source header telescope in the same preorder pass.

**Parts.** `DeclarationRecord`, `BookKind`, and `ChapterShape` define the frozen chapter record;
`InterfaceTerm` provides bounded expression/level folds and parameter counting; `termScoped`,
`checkSignature`, and `checkExport` validate scoping and safety; `ChapterShape.ofReadings`,
`select`, `shapeChapter`, and `shapeDisplayed` build and query validated shapes.
-/
namespace ArtaEngine.Modules
open Lean

/-- Check that a declaration's syntactic kind matches the kernel export form it carries. -/
private def DeclarationKind.permits (kind : DeclarationKind) (record : KernelExport) : Bool :=
  match kind with
  | .theoremHeading | .conjecture | .proofField | .domain | .discharge => (record matches .theoremHeader ..)
  | .definition | .instanceDecl | .projection => (record matches .definition ..)
  | .structureDecl | .classDecl | .inductiveType => (record matches .inductiveType ..)
  | .constructor => (record matches .constructor ..)
  | .recursor => (record matches .recursor ..)

/-- A declaration reading paired with the index of the `ChapterScope` active at its source site. -/
structure DeclarationRecord (scopeCount : Nat) extends DeclarationReading where
  scope : Fin scopeCount

/-- Whether a chapter belongs to a regular book or a statement-only book. -/
inductive BookKind where | ordinary | statementBook
  deriving BEq, Repr

/-- An output of the trusted reader or a fixed fixture. It carries no kernel acceptance. -/
structure ChapterShape where
  private mk ::
  id : ChapterId
  namespaceRoot : Name
  publishedSource : Name
  bookKind : BookKind
  source : SourceSnapshot
  imports : Array ImportPin
  scopes : Array ChapterScope
  declarations : Array (DeclarationRecord scopes.size)
  /-- Indices into the declarations of this source, excluding imported and generated theorems. -/
  headings : Array (Fin declarations.size)
  /-- Digest of the installation's pinned book rows, when supplied to the reader. -/
  rowsDigest : Option Digest := none

/-! ## Bounded expression and universe traversal -/

namespace InterfaceTerm

/-- Visit universe constructors in prefix order. The returned fuel belongs to the next
universe in the same term, including a universe attached to a different constant. -/
def foldLevels {α : Type} (visit : α → Level → Except AdmissionError α) :
    Nat → List Level → α → Except AdmissionError (Nat × α)
  | fuel, [], acc => return (fuel, acc)
  | 0, _ :: _, _ => throw (.unavailable "universe traversal budget exhausted")
  | fuel + 1, u :: rest, acc => do
    let next := match u with
      | .succ v => v :: rest
      | .max v w | .imax v w => v :: w :: rest
      | .zero | .param _ | .mvar _ => rest
    foldLevels visit fuel next (← visit acc u)

/-- The shared traversal supplies every expression occurrence and its binder depth.
Its expression budget and the single budget for all universe occurrences are independent.
The two consumers see each node's payload before its children. -/
def fold {α : Type} (budget : Nat) (term : Expr) (start : α)
    (onNode : α → Nat → Expr → Except AdmissionError α)
    (onLevel : α → Level → Except AdmissionError α) : Except AdmissionError α := do
  let visit := fun (prior : Except AdmissionError (Nat × α)) depth node => do
    let (remaining, acc) ← prior
    let acc ← onNode acc depth node
    match node with
    | .sort u => foldLevels onLevel remaining [u] acc
    | .const _ us => foldLevels onLevel remaining us acc
    | .bvar _ | .fvar _ | .mvar _ | .app .. | .lam .. | .forallE .. | .letE .. |
      .lit _ | .mdata .. | .proj .. => return (remaining, acc)
  let (_, result) ← (Structural.transform budget term (.ok (budget, start)) visit (fun _ e => e)).mapError
    AdmissionError.unavailable
  return (← result).2

/-- Count the remaining source parameters and the subtrees before the next one.
In preorder a parameter's entire domain precedes the next parameter. -/
private structure ParameterCursor where
  remaining : Nat
  skipSubtrees : Nat

/-- Advance the preorder parameter cursor across one expression node. When `skipSubtrees` is zero
and `remaining > 0`, a `forallE` marks one source parameter and schedules its domain subtree to be
skipped before the next parameter; a `letE` skips its type and value subtrees to reach the body. -/
private def ParameterCursor.visit : ParameterCursor → Expr → Except AdmissionError (Bool × ParameterCursor)
  | ⟨0, _⟩, _ => return (false, ⟨0, 0⟩)
  | ⟨n+1, 0⟩, .forallE .. => return (true, ⟨n, 1⟩)
  | ⟨n, 0⟩, .letE .. => return (false, ⟨n, 2⟩)
  | ⟨_, 0⟩, _ => throw (.refused "source parameters exceed the header telescope")
  | ⟨n, k+1⟩, e =>
    let children := match e with
      | .app .. | .lam .. | .forallE .. => 2
      | .letE .. => 3
      | .proj .. | .mdata .. => 1
      | .sort _ | .const .. | .bvar _ | .fvar _ | .mvar _ | .lit _ => 0
    return (false, ⟨n, k + children⟩)

/-- Identify the source parameters in the same traversal that reads the header. -/
def foldHeader {α : Type} (parameters budget : Nat) (term : Expr) (start : α)
    (onNode : α → Nat → Bool → Expr → Except AdmissionError α)
    (onLevel : α → Level → Except AdmissionError α) : Except AdmissionError α := do
  if parameters == 0 then return ← fold budget term start (fun a depth => onNode a depth false) onLevel
  let cursor : ParameterCursor := ⟨parameters, 0⟩
  let (_, result) ← fold budget term (cursor, start) (fun (c, a) depth node => do
    let (parameter, next) ← c.visit node
    return (next, ← onNode a depth parameter node)) fun (c, a) u => do return (c, ← onLevel a u)
  return result

end InterfaceTerm

/-! ## Scoping and export validation -/

/-- Each universe parameter's first position in the declaration, plus the validity of the list. -/
structure UniverseParams where
  private mk ::
  private positions : Std.TreeMap Name Nat Name.quickCmp
  /-- The parameters are distinct and none is anonymous. -/
  distinct : Bool

/-- Index even an invalid parameter list so that scoping and encoding preserve the order of checks. -/
def UniverseParams.ofList (names : List Name) : UniverseParams := Id.run do
  let mut positions : Std.TreeMap Name Nat Name.quickCmp := {}
  let mut distinct := true
  for (name, i) in names.zipIdx do
    let (seen, next) := positions.containsThenInsertIfNew name i
    positions := next
    distinct := distinct && !seen && !name.isAnonymous
  return ⟨positions, distinct⟩

/-- The first occurrence, including in a list that repeats a parameter. -/
def UniverseParams.position? (params : UniverseParams) (name : Name) : Option Nat :=
  params.positions.get? name

/-- Check that a universe level references only declared `params` and contains no metavariable. -/
private def scopedLevel (params : UniverseParams) (valid : Bool) (u : Level) : Except AdmissionError Bool :=
  return valid && match u with
    | .param n => (params.position? n).isSome
    | .mvar _ => false
    | .zero | .succ _ | .max .. | .imax .. => true

/-- Check every binder reference at the depth supplied by the shared traversal. -/
private def scopedIn (params : UniverseParams) (depth : Nat) (term : Expr) (budget : Nat := Structural.termBudget)
    (parameterCount : Nat := 0) :
    Except AdmissionError Bool :=
  InterfaceTerm.foldHeader parameterCount budget term true (fun valid nested _ node => pure <| valid && match node with
    | .bvar i => i < depth + nested
    | .const n _ | .proj n .. => !n.isAnonymous
    | .fvar _ | .mvar _ | .mdata .. => false
    | .sort _ | .lit _ | .app .. | .lam .. | .forallE .. | .letE .. => true) (scopedLevel params)

/-- Check the scope of a term under the given universe parameters and binder depth. -/
def termScoped (params : List Name) (depth : Nat) (term : Expr) (budget : Nat := Structural.termBudget)
    (parameterCount : Nat := 0) :
    Except AdmissionError Bool :=
  scopedIn (.ofList params) depth term budget parameterCount

/-- Check that a citation hole's witness (for notions) and proposition are closed at `depth`. -/
private def signatureScoped (params : UniverseParams) (depth : Nat) (s : HoleSignature) : Except AdmissionError Bool :=
  match s with
  | .result p => scopedIn params depth p
  | .notion w p => do return (← scopedIn params depth w) && (← scopedIn params depth p)

/-- Check one citation premise: defined key, scoped universe arguments, and closed signature. -/
private def checkPremise (params : UniverseParams) (depth : Nat) (p : CitationPremise) : Except AdmissionError Unit := do
  let (_, valid) ← InterfaceTerm.foldLevels (scopedLevel params) Structural.termBudget p.levels true
  unless p.key.defined && valid do throw (.refused "invalid citation identity or universes")
  unless ← signatureScoped params depth p.signature do throw (.refused "unscoped citation signature")

/-- Whether `xs` has no repeated element, in O(n log n) comparisons; it stops at the first repeat. -/
private def noRepeats {α : Type} (cmp : α → α → Ordering) (xs : List α) : Bool :=
  go xs ∅
where
  go : List α → Std.TreeSet α cmp → Bool
    | [], _ => true
    | x :: rest, seen =>
      let (duplicate, next) := seen.containsThenInsert x
      !duplicate && go rest next

/-- Validate a citation hole: valid source span, distinct non-anonymous universe parameters, and a
telescope of prerequisites where prerequisite `i` may refer to the `i` preceding premises. -/
private def checkSignature (source : SourceSnapshot) (use : CitationUse) : Except AdmissionError Unit := do
  discard <| (use.site.text source).mapError .refused
  let params := UniverseParams.ofList use.levelParams
  unless params.distinct do throw (.refused "invalid citation universes")
  for h : i in [:use.prerequisites.size] do checkPremise params i use.prerequisites[i]
  checkPremise params use.prerequisites.size ⟨use.key,use.levels,use.signature⟩

/-- Validate an exported declaration's universe parameters and header scoping, then check per-kind
invariants: safe/non-unsafe status, scoped value (definitions) or rule RHSs (recursors),
non-anonymous inductive owner (constructors), self-membership and duplicate-freedom in `all`
(theorem headers and definitions), and self-membership in `all` (inductive types; recursors do not
check `all`). -/
private def checkExport (r : KernelExport) (parameterCount : Nat) : Except AdmissionError Unit := do
  let cv := r.header
  let params := UniverseParams.ofList cv.levelParams
  -- The type is traversed before the list is judged, so an exhausted budget is no verdict even
  -- when the list also repeats a name.
  let headerScoped ← scopedIn params 0 cv.type (parameterCount := parameterCount)
  unless params.distinct && headerScoped do throw (.refused s!"unscoped declaration header {cv.name}")
  let ok : Bool ← match r with
    | .theoremHeader _ all => pure (all.contains cv.name && noRepeats Name.quickCmp all)
    | .definition d => do
      let valid ← scopedIn params 0 d.value
      pure (d.safety == .safe && valid && d.all.contains d.name && noRepeats Name.quickCmp d.all)
    | .inductiveType d => pure (!d.isUnsafe && d.all.contains d.name)
    | .constructor d => pure (!d.isUnsafe && !d.induct.isAnonymous)
    | .recursor d => do
      let valid ← d.rules.allM (fun rule => scopedIn params 0 rule.rhs)
      pure (!d.isUnsafe && valid)
  unless ok do throw (.refused s!"invalid exported declaration {cv.name}")

/-! ## Chapter construction and heading selection -/

/-- Freeze the reader's declarations in the scope in force at each original site.
Source parsing supplies the readings. No serialized shape or report is an input to a book check. -/
def ChapterShape.ofReadings (id : ChapterId) (namespaceRoot publishedSource : Name) (bookKind : BookKind)
    (source : SourceSnapshot) (imports : Array ImportPin) (scopes : Array ChapterScope)
    (readings : Array DeclarationReading) (rowsDigest : Option Digest := none) : Except AdmissionError ChapterShape := do
  if [id.book, id.chapter, namespaceRoot, publishedSource].any Name.isAnonymous then
    throw (.refused "missing chapter identity")
  let importIds := imports.toList.map (·.id)
  let chapterCmp (a b : ChapterId) : Ordering := (Name.quickCmp a.book b.book).then (Name.quickCmp a.chapter b.chapter)
  unless !importIds.contains id && noRepeats chapterCmp importIds do throw (.refused "duplicate or self import")
  unless (scopes[0]?.map (·.fromByte)) == some 0 do throw (.refused "missing initial scope")
  let mut previous : Option Nat := none
  for scope in scopes do
    unless source.boundary scope.fromByte && previous.all (· < scope.fromByte) &&
        namespaceRoot.isPrefixOf scope.namespaceName do throw (.refused "invalid scope position or namespace")
    let rowNames := scope.rows.toList
    unless rowNames.all (!·.isAnonymous) && noRepeats Name.quickCmp rowNames do
      throw (.refused "invalid or duplicate row owner in scope")
    previous := some scope.fromByte
  -- Each declaration's scope is the last one starting at or before it, found in a map built once
  -- (the starts strictly increase, checked above); a generated declaration's owner is the first
  -- reading of that name, as `readings.find?` finds it, from an index built once.
  let starts : Std.TreeMap Nat (Fin scopes.size) :=
    (Array.finRange scopes.size).foldl (fun m i => m.insert scopes[i].fromByte i) {}
  let owners : Std.TreeMap Name (Fin readings.size) Name.quickCmp :=
    (Array.finRange readings.size).foldl (fun m i => m.insertIfNew readings[i].name i) {}
  let mut decls : Array (DeclarationRecord scopes.size) := #[]
  let mut names : NameSet := {}
  let mut writtenEnd := 0
  for d in readings do
    let span := d.origin.span
    discard <| (span.text source).mapError .refused
    unless !d.name.isAnonymous && !names.contains d.name && namespaceRoot.isPrefixOf d.name &&
        d.name != namespaceRoot do throw (.refused s!"duplicate or foreign declaration {d.name}")
    unless d.kind.permits d.record && d.firstProofOrdinal > 0 do throw (.refused s!"inconsistent declaration {d.name}")
    unless d.item.all Arta.CiteKey.defined do throw (.refused "invalid published item identity")
    checkExport d.record d.parameterCount
    match d.origin with
    | .written _ =>
      unless writtenEnd ≤ span.startByte do throw (.refused "overlapping or unordered source declarations")
      writtenEnd := span.endByte
    | .generated owner _ =>
      let some i := owners.get? owner | throw (.refused "missing generating declaration")
      let parent := readings[i]
      unless (parent.origin matches .written _) && parent.origin.span.startByte ≤ span.startByte &&
          span.endByte ≤ parent.origin.span.endByte do throw (.refused "invalid generation site")
    for hole in d.dependencies.holes do checkSignature source hole
    let some (_, scope) := starts.getEntryLE? span.startByte | throw (.refused "missing declaration scope")
    decls := decls.push ⟨d, scope⟩
    names := names.insert d.name
  let headings := (Array.finRange decls.size).filter fun i =>
    (decls[i].origin matches .written _) && decls[i].kind == .theoremHeading
  return ⟨id, namespaceRoot, publishedSource, bookKind, source, imports, scopes, decls, headings, rowsDigest⟩

/-- Select the unique written theorem heading in `s`, optionally filtered by `requested` name. -/
def ChapterShape.select (s : ChapterShape) (requested : Option Name) :
    Except String (DeclarationRecord s.scopes.size) := do
  let candidates := s.headings.filter fun i => requested.all (· == s.declarations[i].name)
  let #[i] := candidates | throw "expected exactly one matching theorem heading in this source"
  return s.declarations[i]

/-- Synthetic records for structural controls. Source and page readback use the registered Ch6A heading. -/
def ChapterShape.fixture : Except String ChapterShape := do
  let text := "Theorem 1.1 identity (identity)\n  Then ∀ P : Prop, P → P.\n"
  let source ← SourceSnapshot.freeze text.toUTF8 (Digest.ofBytes text.toUTF8)
  let claim := Expr.forallE `P (.sort .zero)
    (.forallE .anonymous (.bvar 0) (.bvar 1) .default) .default
  let cv : ConstantVal := ⟨`Pilot.identity, [], claim⟩
  (ofReadings ⟨`Pilot, `ChapterOne⟩ `Pilot `PilotSource .ordinary source #[] #[⟨0, `Pilot, #[], #[], #[]⟩]
    #[{ record := .theoremHeader cv [cv.name], kind := .theoremHeading, parameterCount := 0,
        origin := .written ⟨0, text.utf8ByteSize - 1⟩,
        item := some (.item `PilotSource `Theorem (.str .anonymous "1.1") none),
        title := some "identity" }]).mapError AdmissionError.message

/-- Every byte of the chapter, inside comments and literals too, first passes the reader's one
source screen (FA2-3, Reader §4.1). -/
def shapeChapter (base : ShapingBase) (source : SourceSnapshot) : Except AdmissionError ChapterShape := do
  discard <| (ArtaReader.SourceText.decode source.bytes).mapError .refused
  let readings ← base.readChapter source
  ChapterShape.ofReadings base.chapter base.namespaceRoot base.publishedSource .ordinary source
    readings.imports readings.scopes readings.declarations base.bookRows.digest

/-- The fresh reader takes no original shape, scope, declaration table or cache. -/
def shapeDisplayed (base : ShapingBase) (bytes : ByteArray) : Except AdmissionError ChapterShape := do
  shapeChapter base (← (SourceSnapshot.freeze bytes (Digest.ofBytes bytes)).mapError .refused)

end ArtaEngine.Modules
