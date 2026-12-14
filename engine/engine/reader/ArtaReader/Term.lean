module
public import ArtaReader.Lexicon
public import Lean.Data.Json.Basic
import ArtaEngine.GeneratedName
import ArtaReader.Tokens
import Lean.PrivateName

/-!
# Reader Contexts, Name Resolution, Typing, and Wire Graph Encoding

Defines the reader's signature table (`Signatures`), closed host library (`Library`), name
resolution and binder checks (`Library.resolveWith`, `BinderIndex`), scoped typing context (`Context Γ`), type
checking (`Context.typeOf`, `Context.classify`), two-phase snapshot decoding (`checkSnapshot`,
`judgeSnapshot`), and hash-consed JSON DAG wire encoding (`WireGraph`, `Term.encodeWire`).

**Design choices:**
- **Lazy weakened declarations with proof (`ScopedDeclarations`).** Looking up a variable in a
  nested `Telescope Γ` requires weakening its type through all newer binders. `ScopedDeclarations`
  memoizes each position in a `Thunk` vector together with a proof `agrees` that every forced entry
  equals `t.lookup i`, avoiding quadratic weakening without breaking pure semantics.
- **Closed manifest name resolution (`Library`).** Formulas can only resolve local data variables
  or constants from the fixed `Library.host` manifest (restricted by `Scope.chapterNames`),
  rejecting raw dotted host paths (`Scope.rejectPath`) and private generated names.
- **Two-phase snapshot decoding.** `Context.checkSnapshot` validates wire format and active
  instance classes on every captured entry first (reporting engine defects as `Search` errors),
  while `Context.judgeSnapshot` reports author defects (unresolved metavariables, anonymous visible
  locals) afterward as `Refusal`.
- **Hash-consed wire graph (`WireGraph`).** `Term.encodeWire` interns identical subterms into an
  indexed JSON node array so repeated instance paths and shared types stay compact on the wire.

**Map:**
- `ClosedExpr`, `sameInterface`, `Signature`, `Signatures`, `PathLocator`: exported signatures and
  diagnostic locators.
- `Scope`, `HostName`, `Library`, `BinderIndex`: manifest scoping, name resolution, and binder
  freshness / list-stem conflict checks against an index of the scope's binders.
- `LocalInfo`, `Telescope`, `Context`, `RangeLocal`: local context, numeric equations, and the
  binding the range layer reads for each name.
- `Context.typeOf`, `Context.classify`, `Signatures.dataHead`: scoped type inference and
  proposition/data classification.
- `CapturedLocal`, `InitialContext`, `Context.checkSnapshot`, `Context.judgeSnapshot`: two-phase
  telescope ingestion.
- `WireNode`, `WireGraph`, `Term.encodeWire`, `Term.wire`: DAG serialization to JSON.
-/

public section
namespace ArtaReader
open Lean

/-- The export and the row resolver share one closed, scoped representation. -/
abbrev ClosedExpr := Term []

private def requireClosed (e : Expr) : Read Unit := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then throw "open expression at an exported declaration root"

/-- A closed root, from an export or a row: an open root is refused before decoding, and the one
decoder charges every node against the caller's allowance within `InputLimits.termDepth`. -/
def ClosedExpr.fromWire (e : Expr) : Search ClosedExpr := do
  requireClosed e
  Term.fromWire [] e

def Term.raw (term : ClosedExpr) : SearchWork Expr := term.erase 0

/-- The pinned superclass projections that may unfold for a path witness. -/
def pathDefinitions : List Name :=
  [`InvolutiveStar.toStar, `StarAddMonoid.toInvolutiveStar, `StarRing.toStarAddMonoid,
   `StarMul.toInvolutiveStar, `StarRing.toStarMul, `AddMonoid.toAdd,
   `AddMonoid.toAddSemigroup, `AddSemigroup.toAdd]

structure Constructor where
  inductiveName : Name
  params : Nat
  fields : Nat

/-- Metadata for one exported Lean declaration: universe parameters, closed type, optional
unfolding bodies for path certificates and templates, constructor info, and safety flags. -/
structure Signature where
  levels : List Name
  type : ClosedExpr
  pathBody : Option ClosedExpr := none
  templateBody : Option ClosedExpr := none
  constructorInfo : Option Constructor := none
  /-- A safe definition, inductive type or constructor: the export's part of `Signatures.dataHead`. -/
  safeHead : Bool := false
  /-- An inductive type, a constructor, an axiom or an opaque constant: a constant Lean's kernel
  never unfolds, so a type headed by it is rigid. -/
  neverUnfolds : Bool := false
  forbiddenBinder : Bool := false
  valueUsesForbiddenParam : Bool := false

abbrev Signatures := Std.HashMap Name Signature

/-- Identities in a kernel-built path. Field indices and telescope ordinals are zero-based. -/
inductive PathStep where
  | declaration (name : Name)
  | projection (structureName : Name) (field : Nat)
  | localSlot (ordinal : Nat)
  deriving BEq

inductive PathLocator where
  | written (span : OperandSpan)
  | kernel (steps : List PathStep) (side : Option Nat := none)
  deriving BEq

def PathLocator.render : PathLocator → String
  | .written s => s!"bytes {s.startByte}–{s.endByte}"
  | .kernel steps side =>
    let names := steps.map fun
      | .declaration n => n.toString
      | .projection n field => s!"{n}.{field}"
      | .localSlot ordinal => s!"local {ordinal}"
    let path := if names.isEmpty then "operand" else String.intercalate " via " names
    side.elim path (fun n => s!"{path} (side {n})")

instance : ToString PathLocator := ⟨PathLocator.render⟩

/-- A declaration contributes its identity. Continue only into its dictionary
parameters or a kernel projection's base. Explicit data and proof bodies have no
place in a diagnostic. -/
private def pathSteps (sigs : Signatures) (t : Term Γ) : List PathStep := (visit t).1
where
  modes {Δ : Binders} : Term Δ → List BinderInfo
    | .forallE _ _ body bi => bi :: modes body
    | _ => []
  visit {Δ : Binders} : Term Δ → List PathStep × List BinderInfo
    | .const n _ => ([.declaration n], sigs[n]?.elim [] (fun s => modes s.type))
    | .proj n i base => (.projection n i :: (visit base).1, [])
    | .var i => ([.localSlot i.rev.val], [])
    | .app f arg _ =>
      let (path, remaining) := visit f
      match remaining with
      | .instImplicit :: rest => (path ++ (visit arg).1, rest)
      | _ :: rest => (path, rest)
      | [] => (path, [])
    | .lam .. | .forallE .. | .letE .. | .lit .. | .sort .. => ([], [])

/-- Prefer declarations alone. If those coincide, include the local ordinals,
then the sides of the directed witness if the two paths still share a name. -/
def PathLocator.pair (sigs : Signatures) (a b : Term Γ) : PathLocator × PathLocator := Id.run do
  let left := pathSteps sigs a
  let right := pathSteps sigs b
  let names := fun (path : List PathStep) => path.filter fun step => !(step matches .localSlot _)
  let short := fun path => if (names path).isEmpty then path else names path
  if short left != short right then return (.kernel (short left), .kernel (short right))
  if left != right || a == b then return (.kernel left, .kernel right)
  return (.kernel left (some 1), .kernel right (some 2))

def PathLocator.ofOperand (sigs : Signatures) (t : Term Γ) (span : Option OperandSpan) : PathLocator :=
  match span with
  | some s => .written s
  | none => .kernel (pathSteps sigs t)

def Term.locator (t : Term Γ) : PathLocator := PathLocator.ofOperand {} t none

def PathLocator.inputs (inputs : List (Term Γ)) (span : Option OperandSpan) : String :=
  match span with
  | some s => (PathLocator.written s).render
  | none => "[" ++ String.intercalate ", " (inputs.map (·.locator.render)) ++ "]"

def Term.lastArg (e : Term Γ) (span : Option OperandSpan := none) : Read (Term Γ) :=
  match e with
  | .app _ x _ => pure x
  | _ => throw s!"expected an application, found {PathLocator.ofOperand {} e span}"

def signatureAt (sigs : Signatures) (n : Name) (levels : List Level) : Read Signature := do
  let some sig := sigs[n]? | throw s!"absent from inert export: {n}"
  unless levels.length == sig.levels.length do throw s!"wrong universe arity for {n}"
  return sig

/-! ## Manifest Scoping and Name Resolution -/

/-- One `open` directive active in a chapter's lexical scope: either an opened namespace with hidden
names or an explicit short-name alias. -/
inductive OpenName where
  | simple (ns : Name) (hidden : List Name)
  | alias (short full : Name)

inductive FormulaSite where | heading | ordinary | quotation
  deriving DecidableEq

/-- A native snapshot supplies the identities at each qualified spelling.
Chapter interfaces and earlier snapshots supply their declaration names directly. -/
inductive NameBindings where
  | declarations (moduleName : Name)
  | captured (entries : Std.HashMap Name (List Name))

structure Scope where
  namespaceName : Name := .anonymous
  opens : List OpenName := []
  activeScopes : List Name := []
  chapterNames : Std.HashSet Name := {}
  site : FormulaSite := .ordinary
  bindings : NameBindings := .declarations .anonymous

inductive HostName where
  | real | nat | int | complex | fin | finset | set | list | rangeIndex | withBot | outParam | norm | fieldChoice | innerSpace
  | scalars | linearMap | orthogonal | vectorNorm | dim | orthonormalBasis | realPart | imagPart | star | sqrt
  deriving DecidableEq, Repr

def HostName.kernelName : HostName → Name
  | .real => `Real
  | .nat => `Nat
  | .int => `Int
  | .complex => `Complex
  | .fin => `Fin
  | .finset => `Finset
  | .rangeIndex => `Arta.Almanac.RangeLists.Index
  | .set => `Set
  | .list => `List
  | .withBot => `WithBot
  | .outParam => `outParam
  | .norm => `Norm
  | .fieldChoice => `Corpus.Axler.RealOrComplex
  | .innerSpace => `Corpus.Axler.InnerProductSpace
  | .scalars => `Arta.Standing.Scalars
  | .linearMap => `Corpus.Axler.LinearMap
  | .orthogonal => `Corpus.Axler.IsOrthogonal
  | .vectorNorm => `Corpus.Axler.vectorNorm
  | .dim => `Corpus.Axler.dim
  | .orthonormalBasis => `Corpus.Axler.IsOrthonormalBasis
  | .realPart => `RCLike.re
  | .imagPart => `RCLike.im
  | .star => `Star.star
  | .sqrt => `Real.sqrt

def chapterRoot (n : Name) : Option Name :=
  [HostName.innerSpace.kernelName, HostName.vectorNorm.kernelName, `Corpus.Axler.innerSpaceNorm,
   HostName.orthogonal.kernelName, HostName.dim.kernelName,
   HostName.orthonormalBasis.kernelName].find? (·.isPrefixOf n)

/-- Step 1's manifest is fixed host data. Its only declarations are formula
constants. In particular it declares no citable library results. `dim` and
`orthonormalBasis` are book names gated by `chapterRoot` for v0.3.0 (debt for
per-book profiles). -/
structure Library where
  private mk ::
  private names : List HostName

def Library.host : Library := ⟨[.real, .nat, .int, .complex, .fin, .finset, .set, .list, .rangeIndex, .withBot, .outParam, .norm, .fieldChoice,
  .innerSpace, .scalars, .linearMap, .orthogonal, .vectorNorm, .dim, .orthonormalBasis, .realPart, .imagPart, .star, .sqrt]⟩

/-- An occurrence can restrict the fixed interface. Its export and its opens
can never introduce a new source name. -/
def Library.atScope (s : Scope) : Library :=
  ⟨Library.host.names.filter (fun h => (chapterRoot h.kernelName).all s.chapterNames.contains)⟩

def Library.declares (lib : Library) (h : HostName) := h ∈ lib.names

abbrev GlobalRef (lib : Library) := {h : HostName // lib.declares h}

def privateHostName (n : Name) : Bool :=
  (`Arta.Standing).isPrefixOf n || (`Arta.Cited).isPrefixOf n || (`Arta.CitedNotion).isPrefixOf n ||
    n.components.any fun
      | .str _ part => ArtaEngine.GeneratedName.isGeneratedComponent part
      | _ => false

private def Library.bindingsAt (lib : Library) (scope : Scope) (key : Name) : List Name :=
  match scope.bindings with
  | .captured entries => entries[key]?.getD []
  | .declarations mod =>
    let declared := scope.chapterNames.contains key || lib.names.any (·.kernelName == key)
    let privateKey := mkPrivateNameCore mod key
    let hasPrivate := !mod.isAnonymous && scope.chapterNames.contains privateKey
    if hasPrivate && (!declared || key.isAtomic) then
      privateKey :: (if declared then [key] else [])
    else if declared then [key] else []

/-- The nearest enclosing namespace with a declaration or an export wins. Otherwise the
root and all open declarations compete, including names outside the host interface. -/
def Library.candidates (lib : Library) (scope : Scope) (id : Ident) : List Name := Id.run do
  let n := id.name
  let atName := lib.bindingsAt scope
  let rec enclosing : Name → List Name
    | .anonymous => []
    | ns@(.str parent _) | ns@(.num parent _) =>
      match atName (id.inNamespace ns) with
      | [] => enclosing parent
      | found => found
  let nearest := enclosing scope.namespaceName
  unless nearest.isEmpty do return nearest
  let opened := scope.opens.flatMap fun
    | .simple ns hidden =>
        if hidden.contains n then [] else atName (id.inNamespace ns)
    | .alias short full => if n == short then [full] else []
  return ((Lexicon.fixedSpellings.lookup id.spelling).toList ++ atName n ++ opened).eraseDups

/-- A raw path cannot name a formula constant. Its spelling may identify an offered alias. -/
def Scope.rejectPath (scope : Scope) (text : String) : Read α := do
  let path := text.splitOn "."
  if ["Arta.Standing", "Arta.Cited", "Arta.CitedNotion"].any (fun s => text == s || text.startsWith (s ++ ".")) ||
      path.any ArtaEngine.GeneratedName.isGeneratedComponent then throw s!"private host name: {text}"
  if let some (.alias short _) := scope.opens.find? (fun | .alias _ full => full.toString == text | _ => false) then
    throw s!"host path {text}: write {short}"
  throw s!"write an unqualified public name in place of {text}"

/-- The word a local's name is to the scanner: its one string component, when the scanner reads all of it
as one word. `Name.toString` escapes a component that is not a Lean identifier, printing `x′` as `«x′»`, so
no spelling is compared through it. A name of two components, or a string such as `x₁ + y₂` (three tokens),
is no word at all. -/
private def nameWord? : Name → Option String
  | .str .anonymous spelling => if Tokens.oneWord spelling then some spelling else none
  | _ => none

private def publicSpelling? (word : String) : Option Ident :=
  (Lexicon.check .publicName word).toOption

/-- The name a source writes for a local, when one can: its word, if the lexicon admits it as a public name.
Any other name, such as `1₁y₂` (no name), `x₁.y₂` (a host path) or one that is no word, is one no source can
write, so no check compares it. -/
def writtenSpelling? (n : Name) : Option Ident :=
  (nameWord? n).bind publicSpelling?

/-- A local hint is a source key only if it is visible and has a written spelling. -/
def Binder.alias? (b : Binder) : Option Ident := do
  guard b.visible
  writtenSpelling? b.name

/-- A balanced map keyed by spelling. `Std.DTreeMap` is already in the reader through
`Lean.Data.Json.Basic`; `Std.TreeMap`, its non-dependent wrapper, would be a new toolchain import. -/
abbrev SpellingMap (β : Type) := Std.DTreeMap String (fun _ => β) compare

/-- The binders of `Γ` as the scope checks see them, indexed by written spelling, so that admitting a
binder, checking a list stem and resolving a local each take O(log |Γ|) map operations instead of a
scan of `Γ` that lexes every spelling again. A context indexes its binders with their
inferred range-family flags; the parser indexes the flags it has read.

The bound, unmetered like every check in `Read`: `ofBinders` lexes each spelling of `Γ` once and makes
O(|Γ| log |Γ|) map operations; `push`, `checkAndPush`, `findLocal`, `hasLocal` and
`conflictsWithList` each make O(log |Γ|). A parse builds one index, so its binder checks and name
lookups make O(n log n) map operations in its n bytes, which `InputLimits.lineBytes` bounds. The
census of expression traversals cannot see a walk over binders, so the bound is stated
here, and the heartbeat growth control in ScopeTests.lean and smoke.py's `linear_binders` check it.

- `depth`: `Γ.length`, kept so that no lookup walks `Γ`.
- `pushed`: the number of binders pushed since `ofBinders`. The binder that `ofBinders` found at de
  Bruijn index `i` is stored at `-(i + 1 : Int)` and the `m`-th pushed binder at `(m : Int)`, so an
  entry at `p` has de Bruijn index `pushed - 1 - p`.
- `names`: each visible written spelling, to the position of its newest binder.
- `familySpellings`: the spellings of the visible range families.
- `visibleStems`: the subscript-stripped stems of the visible binders with a written spelling. -/
structure BinderIndex (Γ : Binders) where
  private mk ::
  private depth : Nat
  private depth_eq : depth = Γ.length
  private pushed : Nat
  private names : SpellingMap Int
  private familySpellings : SpellingMap Unit
  private visibleStems : SpellingMap Unit

def BinderIndex.empty : BinderIndex [] := ⟨0, rfl, 0, {}, {}, {}⟩

/-- The same index for a telescope of the same length. -/
def BinderIndex.cast (idx : BinderIndex Γ) (h : Γ.length = Δ.length) : BinderIndex Δ :=
  ⟨idx.depth, idx.depth_eq.trans h, idx.pushed, idx.names, idx.familySpellings, idx.visibleStems⟩

/-- Extends the index by `b`, whose written spelling, when it has one, is `id?`. -/
private def BinderIndex.insertSpelling (idx : BinderIndex Γ) (b : Binder) (id? : Option Ident) :
    BinderIndex (b :: Γ) :=
  match id? with
  | none => ⟨idx.depth + 1, by simp [idx.depth_eq], idx.pushed + 1, idx.names, idx.familySpellings, idx.visibleStems⟩
  | some id =>
    let s := id.spelling
    ⟨idx.depth + 1, by simp [idx.depth_eq], idx.pushed + 1, idx.names.insert s (idx.pushed : Int),
     if b.rangeFamily then idx.familySpellings.insert s () else idx.familySpellings,
     idx.visibleStems.insert (splitSubscript s).1 ()⟩

def BinderIndex.push (idx : BinderIndex Γ) (b : Binder) : BinderIndex (b :: Γ) :=
  idx.insertSpelling b b.alias?

/-- Indexes `Γ` in one pass, newest binder first, so that each spelling keeps its newest binder. -/
def BinderIndex.ofBinders (Γ : Binders) : BinderIndex Γ :=
  let (names, families, stems) := go Γ 0 {} {} {}
  ⟨Γ.length, rfl, 0, names, families, stems⟩
where
  go : Binders → Nat → SpellingMap Int → SpellingMap Unit → SpellingMap Unit →
      SpellingMap Int × SpellingMap Unit × SpellingMap Unit
    | [], _, names, families, stems => (names, families, stems)
    | b :: bs, i, names, families, stems =>
      match b.alias? with
      | none => go bs (i + 1) names families stems
      | some id =>
        let s := id.spelling
        go bs (i + 1) (names.insertIfNew s (-((i : Int) + 1)))
          (if b.rangeFamily then families.insert s () else families) (stems.insert (splitSubscript s).1 ())

/-- The newest visible binder written `id`. A stored position outside `Γ` would break the index's
invariant: it is an inconsistency, never a reason to read the name as a global. -/
def BinderIndex.findLocal (idx : BinderIndex Γ) (id : Ident) : Read (Option (Var Γ)) := do
  let some p := Std.DTreeMap.Const.get? idx.names id.spelling | return none
  let d : Int := (idx.pushed : Int) - 1 - p
  if h : 0 ≤ d ∧ d.toNat < idx.depth then
    return some ⟨d.toNat, by have := idx.depth_eq; omega⟩
  throw "inconsistent binder index"

def BinderIndex.hasLocal (idx : BinderIndex Γ) (id : Ident) : Bool :=
  idx.names.contains id.spelling

/-- `Γ.any fun old => old.visible && old.conflictsWithList id incomingIsList`, as two set queries. -/
def BinderIndex.conflictsWithList (idx : BinderIndex Γ) (id : Ident) (incomingIsList : Bool) : Bool :=
  idx.familySpellings.contains (splitSubscript id.spelling).1 ||
    (incomingIsList && idx.visibleStems.contains id.spelling)

/-- The newest visible binder of `Γ` written `id`. -/
def Ident.findLocal (id : Ident) (Γ : Binders) : Read (Option (Var Γ)) :=
  (BinderIndex.ofBinders Γ).findLocal id

inductive Resolved (lib : Library) (Γ : Binders) where
  | localVar (name : Var Γ)
  | global (name : GlobalRef lib)

/-- The one manifest declaration that a written name denotes in this scope. -/
private def Library.resolveGlobal (lib : Library) (scope : Scope) (id : Ident) (span : Option OperandSpan) :
    Read (GlobalRef lib) := do
  let outside := s!"name outside the fixed interface or scope: {id}"
  let candidates := lib.candidates scope id
  -- Archived public-name answers use the original diagnostic. Native captures
  -- and formerly unrecognized private declarations locate the written occurrence.
  let located := (scope.bindings matches .captured _) || candidates.any isPrivateName
  let where_ := if located then span.elim "" (fun s => s!" at {PathLocator.written s}") else ""
  match candidates with
  | [full] =>
    let some h := lib.names.attach.find? (·.val.kernelName == full) | throw s!"{outside} ({full}){where_}"
    if let some (spelling, _) := Lexicon.fixedSpellings.find? (·.2 == full) then
      unless id.spelling == spelling do throw s!"write {spelling} in place of {id}"
    if privateHostName full then throw s!"private host name: {full}"
    return h
  | [] => throw (outside ++ where_)
  | many => throw s!"ambiguous name: {id} ({String.intercalate ", " (many.map toString)}){where_}"

/-- A written name denotes its newest visible local, and otherwise the one manifest declaration it
names in this scope. -/
def Library.resolveWith (lib : Library) (scope : Scope) (idx : BinderIndex Γ) (id : Ident)
    (span : Option OperandSpan := none) : Read (Resolved lib Γ) := do
  if let some i := (← idx.findLocal id) then return .localVar i
  return .global (← lib.resolveGlobal scope id span)

/-- `resolveWith` against a fresh index of `Γ`. -/
def Library.resolve (lib : Library) (scope : Scope) (Γ : Binders) (id : Ident) (span : Option OperandSpan := none) :
    Read (Resolved lib Γ) :=
  lib.resolveWith scope (BinderIndex.ofBinders Γ) id span

/-- A list stem claims its spelling followed by a subscript: under the stem `x′`, the written `x′₁`
selects an entry. -/
def Binder.conflictsWithList (old : Binder) (incoming : Ident) (incomingIsList : Bool) : Bool :=
  (old.rangeFamily || incomingIsList) && (writtenSpelling? old.name).any fun other =>
    (old.rangeFamily && (splitSubscript incoming.spelling).1 == other.spelling) ||
    (incomingIsList && (splitSubscript other.spelling).1 == incoming.spelling)

/-- Every spelling that can collide with a list stem: the scope's aliases, the fixed spellings and the
last component of each declared or captured name. -/
def Library.manifestSpellings (lib : Library) (scope : Scope) : List String :=
  let aliases := scope.opens.filterMap fun | .alias (.str _ short) _ => some short | _ => none
  let declared : List Name := match scope.bindings with
    | .declarations _ => lib.names.map HostName.kernelName ++ scope.chapterNames.toList
    | .captured entries => entries.keys
  let imported := declared.filterMap fun
    | .str _ short => some short
    | .anonymous | .num .. => none
  aliases ++ Lexicon.fixedSpellings.map Prod.fst ++ imported

/-- The manifest spellings by subscript-stripped stem, built once per scope, so that a list binder's
check reads the spellings of one stem instead of scanning the manifest. -/
def Library.manifestStems (lib : Library) (scope : Scope) : SpellingMap (List String) :=
  (lib.manifestSpellings scope).foldl (init := {}) fun stems short =>
    let stem := (splitSubscript short).1
    stems.insert stem (short :: Std.DTreeMap.Const.getD stems stem [])

/-- Every spelling that can collide with a list stem is checked using the same
namespace and open-declaration lookup as an ordinary reference. -/
private def Library.conflictsWithStem (lib : Library) (scope : Scope) (stems : SpellingMap (List String))
    (stem : Ident) : Bool :=
  (Std.DTreeMap.Const.getD stems stem.spelling []).any fun short =>
    (publicSpelling? short).any (fun id => !(lib.candidates scope id).isEmpty)

/-- Admits `b` against the indexed scope and extends the index by it. All source and imported binders
pass through this spelling check, including binders whose family type is known only after inference.
`stems` is the scope's `Library.manifestStems`, which only a range family reads. -/
def BinderIndex.checkAndPush (idx : BinderIndex Γ) (scope : Scope) (b : Binder) (requireFresh := false)
    (stems : Thunk (SpellingMap (List String)) := Thunk.mk fun _ => (Library.atScope scope).manifestStems scope) :
    Read (BinderIndex (b :: Γ)) := do
  unless b.visible && !b.name.isAnonymous do return idx.insertSpelling b none
  let some word := nameWord? b.name | return idx.insertSpelling b none
  if compactProduct? word matches .ok (some _) then throw "a compact product cannot be a binder name"
  let some id := publicSpelling? word | return idx.insertSpelling b none
  let text := id.spelling
  if (Lexicon.fixedSpellings.lookup text).isSome then throw s!"fixed name cannot be rebound: {text}"
  if requireFresh && idx.hasLocal id then
    throw s!"formula binder already in scope: {text}"
  if idx.conflictsWithList id b.rangeFamily then
    throw s!"binder conflicting with a list stem: {text}"
  if b.rangeFamily && (Library.atScope scope).conflictsWithStem scope stems.get id then
    throw s!"list stem conflicts with a manifest name: {text}"
  return idx.insertSpelling b (some id)

/-- `BinderIndex.checkAndPush` against a fresh index of `Γ`. -/
def checkBinder (scope : Scope) (Γ : Binders) (b : Binder) (requireFresh := false) : Read Unit :=
  discard <| (BinderIndex.ofBinders Γ).checkAndPush scope b requireFresh

/-! ## Local Contexts, Range Prefixes, and Scoped Type Inference -/

/-- Public view of one local binder in `Context Γ`: its weakened type, binder visibility, optional
active typeclass head, coordinate flag, and optional leading-ellipsis offset metadata. -/
structure LocalInfo (Γ : Binders) where
  type : Term Γ
  info : BinderInfo := .default
  activeClass : Option Name := none
  coordinate : Bool := false
  leadingOffset? : Option (Term Γ × Nat) := none

private structure LocalDeclaration (Γ : Binders) extends LocalInfo Γ where
  value : Option (Term Γ × Bool) := none

private inductive Telescope : Binders → Type where
  | empty : Telescope []
  | snoc (base : Telescope Γ) (b : Binder) (entry : LocalDeclaration Γ) : Telescope (b :: Γ)

private def Telescope.lookup : Telescope Γ → Var Γ → LocalDeclaration Γ
  | .empty, i => Fin.elim0 i
  | .snoc tail b entry, i =>
    let d := Var.split entry tail.lookup i
    {d with type := d.type.weaken b, value := d.value.map fun (v, nondep) => (v.weaken b, nondep)
            leadingOffset? := d.leadingOffset?.map fun (t,j) => (t.weaken b,j)}

/-- Weakening a declaration through its entire prefix is a pure function of
the telescope and position. Each position is forced at most once per context. -/
private structure ScopedDeclarations (t : Telescope Γ) where
  entries : Thunk (Vector (Thunk (LocalDeclaration Γ)) Γ.length)
  agrees : ∀ i : Var Γ, ((entries.get.get i).get) = t.lookup i

private def Telescope.declarations (t : Telescope Γ) : ScopedDeclarations t :=
  ⟨Thunk.mk (fun _ => Vector.ofFn fun i => Thunk.mk fun _ => t.lookup i),
   fun i => by
     simp [Thunk.get, Vector.get]
     exact congrArg t.lookup (Fin.ext rfl)⟩

private def Telescope.close (asType : Bool) : Telescope Γ → Term Γ → Term []
  | .empty, e => e
  | .snoc tail b d, e =>
    match d.value with
    | some (v, nondep) => tail.close asType (.letE b d.type v e nondep)
    | none => tail.close asType (if asType then .forallE b d.type e d.info else .lam b d.type e d.info)

/-- The sole local context. A declaration's type and value live in its prefix.
Its instance status belongs to that entry. No other fact or instance set exists. -/
structure Context (Γ : Binders) where
  private mk ::
  sigs : Signatures
  scope : Scope
  freshLevel : Name
  private telescope : Telescope Γ
  private declarations : ScopedDeclarations telescope
  /-- The telescope's binders as the scope checks see them, indexed once and extended per binder. -/
  private binderIndex : Thunk (BinderIndex Γ)
  /-- The scope's `Library.manifestStems`, built at most once for a context and its extensions. -/
  private manifestStems : Thunk (SpellingMap (List String))
  operandSpan : Option OperandSpan := none
  expectedSpan : Option OperandSpan := none

private def Telescope.identical : Telescope Γ → Telescope Δ → Bool
  | .empty, .empty => true
  | .snoc ts b d, .snoc us f e =>
    b == f && d.info == e.info && d.coordinate == e.coordinate && d.activeClass == e.activeClass &&
      (match d.leadingOffset?, e.leadingOffset? with
        | none, none => true
        | some (x,i), some (y,j) => i == j && Term.identical x y
        | _, _ => false) && Term.identical d.type e.type && (match d.value,e.value with
        | none,none => true
        | some (x,nd),some (y,md) => nd == md && Term.identical x y
        | _,_ => false) && ts.identical us
  | _,_ => false

/-- Within one resolution call all children inherit the root's signatures, name
scope and fresh level. This compares the part extended by premise or key binders. -/
def Context.sameTelescope (c : Context Γ) (d : Context Δ) := c.telescope.identical d.telescope

/-- Reuse this scoped prefix after the reader registers generated declarations. -/
def Context.withSignatures (c : Context Γ) (sigs : Signatures) : Context Γ :=
  {c with sigs}

def Context.atOperand (c : Context Γ) (span : Option OperandSpan) (expected : Option OperandSpan := none) : Context Γ :=
  {c with operandSpan := span, expectedSpan := expected}

def Context.operand (c : Context Γ) (t : Term Γ) : PathLocator :=
  PathLocator.ofOperand c.sigs t c.operandSpan

def Context.lookup (c : Context Γ) (i : Var Γ) : LocalInfo Γ :=
  (c.declarations.entries.get.get i).get.toLocalInfo

def Context.empty (sigs : Signatures) (scope : Scope := {}) (fresh : Name := .anonymous) : Context [] :=
  {sigs, scope, freshLevel := fresh, telescope := .empty, declarations := Telescope.empty.declarations,
   binderIndex := Thunk.pure .empty, manifestStems := Thunk.mk fun _ => (Library.atScope scope).manifestStems scope}

/-- Give this binder's formula its own fresh universes in the group's lexical scope. -/
def Context.atBinder (c : Context Γ) (name : Name) : {site : Context Γ // site.scope = c.scope} :=
  ⟨{c with freshLevel := c.freshLevel ++ name}, rfl⟩

/-- Abstract the actual context, including local definitions and binder visibility. -/
def Context.close (c : Context Γ) (e : Term Γ) : Term [] := c.telescope.close false e

def Context.closeType (c : Context Γ) (e : Term Γ) : Term [] := c.telescope.close true e

/-- Inspect the declaration in its own prefix. Definedness is invariant under weakening. -/
def Context.isDefined (c : Context Γ) (i : Var Γ) : Bool :=
  go c.telescope i
where
  go {Δ : Binders} : Telescope Δ → Var Δ → Bool
    | .empty, j => Fin.elim0 j
    | .snoc tail _ entry, j => Var.split entry.value.isSome (go tail) j

/-- Collect definition flags in de Bruijn order. The overlap check needs only the
presence of a value, so it never weakens a declaration through its prefix. -/
def Context.definitionFlags (c : Context Γ) : SearchWork (Array Bool) :=
  go c.telescope #[]
where
  go {Δ : Binders} : Telescope Δ → Array Bool → SearchWork (Array Bool)
    | .empty, flags => pure flags
    | .snoc tail _ entry, flags => do
      Search.step
      go tail (flags.push entry.value.isSome)

structure RangeBinding (Γ : Binders) where
  type : Term Γ
  info : BinderInfo
  equation? : Option (Term Γ × Bool)

structure RangeLocal (Γ : Binders) where
  recorded : RangeBinding Γ
  numericEquation? : Option Nat

/-- Entries are pushed oldest first. Use the array's stored size to reverse the index. -/
private def equationAt (values : Array (Option Nat)) (i : Var Γ) : Option Nat :=
  if h : i.val < values.size then values[(⟨i.val, h⟩ : Fin values.size).rev] else none

/-- Only the fixed Nat constructors and earlier such equations can certify conversion.
Every retained equation thus has only conversion-safe prerequisites. -/
private def Telescope.naturalEquationsM [Monad m] (visit : m Unit)
    (evaluate : {Δ : Binders} → (Var Δ → Option Nat) → Term Δ → m (Option Nat)) :
    Telescope Γ → m (Array (Option Nat))
  | .empty => pure #[]
  | .snoc prefix_ _ d => do
    visit
    let values ← prefix_.naturalEquationsM visit evaluate
    let value ← match d.value with
      | some (rhs, _) => if d.type.isConstOf `Nat then evaluate (equationAt values) rhs else pure none
      | none => pure none
    return values.push value

/-- The range layer sees a name and its recorded equation. A conversion relying on
a numeric equation and the signature enclosing that conversion share this entry. -/
def Context.rangeLocals (c : Context Γ) : Var Γ → RangeLocal Γ :=
  let values := c.telescope.naturalEquationsM (m := Id) (pure ()) Term.natValueWith?
  fun i =>
    let d := c.telescope.lookup i
    ⟨⟨d.type, d.info, d.value⟩, equationAt values i⟩

def Context.natValue? (c : Context Γ) (e : Term Γ) : Option Nat := do
  if let some n := e.natValue? then return n
  let locals := c.rangeLocals
  e.natValueWith? fun i => (locals i).numericEquation?

/-- The first variable reached by numeric evaluation demands its prefix's equations. Later
variables in this operand index the same array. A closed value or an early miss needs no prefix. -/
def Context.natValueWork? (c : Context Γ) (e : Term Γ) : SearchWork (Option Nat) :=
  (e.natValueWorkWith? localValue).run' none
where
  localValue (i : Var Γ) : StateT (Option (Array (Option Nat))) SearchWork (Option Nat) := do
    let values ← match ← get with
      | some values => pure values
      | none => do
        let values ← c.telescope.naturalEquationsM Search.step fun locals rhs =>
          rhs.natValueWorkWith? (fun j => pure (locals j))
        set (some values)
        pure values
    return equationAt values i

def Context.library (c : Context Γ) := Library.atScope c.scope

def rangeIndexName := `Arta.Almanac.RangeLists.Index

def isRangeFamily : Term Γ → Bool
  | .forallE _ dom _ _ => dom.isAppOfArity rangeIndexName 2
  | _ => false

/-- The binder as the scope checks see it: a range family when written as one or when its type is one. -/
private def effectiveBinder (b : Binder) (d : LocalDeclaration Γ) : Binder :=
  {b with rangeFamily := b.rangeFamily || isRangeFamily d.type}

private def Context.extendWith (c : Context Γ) (b : Binder) (d : LocalDeclaration Γ)
    (idx : Thunk (BinderIndex (b :: Γ))) : Context (b :: Γ) :=
  let t := c.telescope.snoc b d
  ⟨c.sigs, c.scope, c.freshLevel, t, t.declarations, idx, c.manifestStems, c.operandSpan, c.expectedSpan⟩

/-- Opens a binder without a scope check. Its index entry is pushed when a later check reads it. -/
private def Context.extend (c : Context Γ) (b : Binder) (d : LocalDeclaration Γ) : Context (b :: Γ) :=
  c.extendWith b d (Thunk.mk fun _ => (c.binderIndex.get.push (effectiveBinder b d)).cast rfl)

private def Telescope.visibleBinders : Telescope Γ → Binders
  | .empty => []
  | .snoc tail b d => effectiveBinder b d :: tail.visibleBinders

private theorem Telescope.visibleBinders_length : (t : Telescope Γ) → t.visibleBinders.length = Γ.length
  | .empty => rfl
  | .snoc tail _ _ => congrArg (· + 1) tail.visibleBinders_length

/-- Renumber the generated constants already captured in local types and let values.
Binder identities, instance roles and the written names in scope are preserved. The scope index is
rebuilt from the renumbered telescope, as the scope checks saw it before the index existed. -/
def Context.mapConstants (c : Context Γ) (names : Name → Name) (sigs : Signatures) : Context Γ :=
  let t := go c.telescope
  {c with sigs, telescope := t, declarations := t.declarations,
          binderIndex := Thunk.mk fun _ => (BinderIndex.ofBinders t.visibleBinders).cast t.visibleBinders_length}
where
  go {Δ : Binders} : Telescope Δ → Telescope Δ
    | .empty => .empty
    | .snoc tail b d =>
      .snoc (go tail) b {d with
        type := d.type.mapConstants names
        value := d.value.map fun (v, flag) => (v.mapConstants names, flag)
        leadingOffset? := d.leadingOffset?.map fun (t,j) => (t.mapConstants names,j)}

/-- Check the actual family types even when the parser inferred the domain of a
generator. Types and values supplied by an imported telescope use this same entry. -/
private def Context.introduce (c : Context Γ) (b : Binder) (d : LocalDeclaration Γ) : Read (Context (b :: Γ)) := do
  let family := isRangeFamily d.type
  if b.rangeFamily && !family then throw "a list binder requires a range domain"
  let next ← c.binderIndex.get.checkAndPush c.scope {b with rangeFamily := family} (stems := c.manifestStems)
  return c.extendWith b d (Thunk.pure (next.cast rfl))

/-- Open a kernel binder while retaining its actual type, visibility and optional definition. -/
def Context.underBinder (c : Context Γ) (b : Binder) (t : Term Γ) (bi : BinderInfo)
    (value : Option (Term Γ × Bool) := none) : Context (b :: Γ) :=
  c.extend b {type := t, info := bi, value}

def Context.underCoordinate (c : Context Γ) (b : Binder) (t : Term Γ) (bi : BinderInfo) :
    Context (b :: Γ) :=
  c.extend b {type := t, info := bi, coordinate := true}

private def familyHead : Term Γ → Option Name
  | .forallE _ _ t _ => familyHead t
  | e => match e.getAppFn with | .const n _ => some n | _ => none

def Context.underGuard (c : Context Γ) (b : Binder) (t : Term Γ) : Read (Context (b :: Γ)) := do
  let some cls := familyHead t | throw "a guard must return a class application"
  return c.extend b {type := t, info := .instImplicit, activeClass := some cls}

def Context.underArrow (c : Context Γ) (domain : Term Γ) (leadingOffset? : Option (Term Γ × Nat) := none) :
    Context (implicationBinder :: Γ) :=
  c.extend implicationBinder {type := domain, leadingOffset?}

def Context.constant (ctx : Context Γ) (n : Name) (levels : List Level := []) : Read (Term Γ) := do
  let _ ← signatureAt ctx.sigs n levels
  return .const n levels

def unwrapType (e : Term Γ) : Term Γ :=
  match e with
  | .app f a _ => if f.isConstOf `outParam || f.isConstOf `semiOutParam then a else e.headBeta
  | _ => e

/-- Types follow the scoped term. Under a host binder the body already
references the extended telescope, so typing never opens or closes by name. Typing trusts the locals'
types: see the boundary contract at `Context.fromSnapshot`. -/
def Context.typeOf (c : Context Γ) : Term Γ → Read (Term Γ)
  | .const n us => do
    let s ← signatureAt c.sigs n us
    return s.type.atLevels (s.levels.zip us)
  | .var i => return (c.lookup i).type
  | .sort u => return .sort (.succ u)
  | .lit (.natVal _) => c.constant `Nat
  | .lit (.strVal _) => c.constant `String
  | .app f x _ => do
    let .forallE _ _ body _ := unwrapType (← c.typeOf f) | throw s!"not a function: {c.operand f}"
    return (body.instantiate x).headBeta
  | .forallE b t body bi => do
    let .sort u := unwrapType (← c.typeOf t) | throw "binder domain is not a type"
    let inner := c.underBinder b t bi
    let .sort v := unwrapType (← inner.typeOf body) | throw "binder body is not a type"
    return .sort (mkLevelIMax' u v)
  | .lam b t body bi => do
    let inner := c.underBinder b t bi
    return .forallE b t (← inner.typeOf body) bi
  | .letE b t val body nondep => do
    let inner := c.underBinder b t .default (some (val, nondep))
    return (← inner.typeOf body).instantiate val
  | .proj .. => throw "projection type outside the formula fragment"

/-- Return the level as typed. Callers write it into constants such as Eq and Exists.
Lean's Level.normalize can replace it by a level the kernel distinguishes. -/
def Context.sortOf (c : Context Γ) (t : Term Γ) : Read Level := do
  let .sort u := unwrapType (← c.typeOf t) | throw s!"expected a type, found {c.operand t}"
  return u

def Context.universe (c : Context Γ) (t : Term Γ) : Search Level := do
  let some u ← Term.typeUniverse? (← c.sortOf t) | throw s!"expected a carrier in Type, found {c.operand t}"
  return u

/-- Whether the inhabitants of a checked type are proofs or data. -/
inductive TypeClass where
  | proposition | data
  deriving BEq, Repr

/-- The one judgment that tells a proof from data: Γ ⊢ A : Sort ℓ, and A is a proposition exactly
when ℓ is equivalent to zero. It is read from the elaborated type. A declaration's keyword, the
sentence that introduced a binder and a manifest tag decide nothing. `Context.classify` alone
makes one. -/
structure ClassifiedType {Γ : Binders} (c : Context Γ) (type : Term Γ) where
  private mk ::
  level : Level
  cls : TypeClass

def Context.classify (c : Context Γ) (type : Term Γ) : Read (ClassifiedType c type) := do
  let level ← c.sortOf type
  return ⟨level, if level.isEquiv .zero then .proposition else .data⟩

def Context.isProposition (c : Context Γ) (type : Term Γ) : Read Bool :=
  return (← c.classify type).cls == .proposition

/-- Formula, lambda and generator bodies have one additional data variable.
This rule cannot introduce a citable fact, bind a proof, or activate an instance. -/
def Context.bind (c : Context Γ) (n : Name) (t : Term Γ) (family : Bool := false) :
    Read (Context ({name := n, rangeFamily := family} :: Γ)) := do
  if ← c.isProposition t then throw "a formula binder requires a data domain"
  c.introduce {name := n, rangeFamily := family} {type := t}

/-- A head that a written row may apply: a safe definition, inductive type or constructor whose
whole declared type is data, at its declared universe parameters. A declaration whose type is a
proposition names a proof, whatever its keyword. A predicate, whose type ends in Prop, names data.
A type the judgment cannot classify offers no head. The decoder built `sig.type`, so the judgment
reads it as it is: decoding its erasure again would return the same term. -/
def Signatures.dataHead (sigs : Signatures) (head : Name) : Read Bool := do
  let some sig := sigs[head]? | return false
  unless sig.safeHead do return false
  return !(← (Context.empty sigs).isProposition sig.type)

/-- Wire entries exist only at the oracle boundary. They are decoded from left
to right. A self-reference or forward reference cannot inhabit LocalDeclaration Γ. -/
structure CapturedLocal where
  name : Name
  type : Expr
  value : Option (Expr × Bool)
  info : BinderInfo
  visible : Bool
  activeClass : Option Name

/-- E-A records local proof arguments, but never supplies a derivation of a
fact-introduction rule. An initial formula context therefore admits no citations. -/
structure InitialContext where
  binders : Binders
  context : Context binders
  noCitations : FactRef binders → False

/-- A captured local holds an unresolved metavariable, which is the author's defect. -/
def CapturedLocal.unresolved? (d : CapturedLocal) : Option ArtaEngine.Core.Refusal :=
  let exprs := d.type :: d.value.toList.map (·.1)
  if exprs.any Expr.hasExprMVar then some ⟨"unresolved term metavariable in input"⟩
  else if exprs.any Expr.hasLevelMVar then some ⟨"unresolved universe metavariable in input"⟩
  else none

/-- The head of a type's family on the wire, as `familyHead` reads it from the decoded term:
`none` when an unresolved metavariable stands there, since only the author's term can decide it. -/
private def wireFamilyHead : Expr → Option (Option Name)
  | .mdata _ e | .forallE _ _ e _ => wireFamilyHead e
  | e => appHead e
where
  /-- The application's head, through metadata at every step, as `decode` reads it. -/
  appHead : Expr → Option (Option Name)
    | .mdata _ e | .app e _ => appHead e
    | .mvar _ => none
    | .const n _ => some (some n)
    | _ => some none

/-- An active instance's class against its type's head. It needs no typing, so phase 1 checks it on
every entry, before and after an unresolved one. -/
private def CapturedLocal.checkClass (d : CapturedLocal) : Search Unit := do
  if let some cls := d.activeClass then
    if let some head := wireFamilyHead d.type then
      unless head == some cls do throw "active instance has the wrong class"

/-- Phase 1 of a captured telescope: the checks of the engine's own input, which are machine errors.
Every entry's wire, and every active instance's class against its type's head, is checked. Entries are typed in order while they hold no unresolved
metavariable. An entry that holds one cannot be typed, and neither can any later entry, since its
context includes that one. The result is the context when the whole telescope was typed. An
anonymous visible local is introduced hidden: it is the author's defect, judged in phase 2. Typing an
entry classifies it and trusts its type, as the boundary contract at `Context.fromSnapshot` states. -/
def Context.checkSnapshot (sigs : Signatures) (scope : Scope) (fresh : Name)
    (locals : List CapturedLocal) : Search (Option InitialContext) := do
  let start : Option InitialContext := some ⟨[], .empty sigs scope fresh, fun h => Fin.elim0 h.val⟩
  let (typed, _) ← locals.foldlM (init := (start, 0)) fun (typed, position) d => Search.within s!"telescope[{position}]" do
    match typed, d.unresolved? with
    | some ⟨Γ, c, noCitations⟩, none =>
      let t ← Term.fromWire Γ d.type
      let v ← d.value.mapM fun (value, nondep) => return (← Term.fromWire Γ value, nondep)
      d.checkClass
      let proof ← c.isProposition t
      let b : Binder := {
        name := d.name
        visible := d.visible && !d.name.isAnonymous
        rangeFamily := isRangeFamily t
        role := if proof then .proofLocal else .data
      }
      let entry : LocalDeclaration Γ := {type := t, value := v, info := d.info, activeClass := d.activeClass}
      have ordinary : b.role ≠ .fact := by dsimp [b]; split <;> decide
      let next : InitialContext := ⟨b :: Γ, ← c.introduce b entry, fun h =>
        (fact_under_nonfact b ordinary h).elim fun old _ => noCitations old⟩
      return (some next, position + 1)
    | _, _ =>
      Term.checkWire position d.type
      d.value.forM fun (value, _) => Term.checkWire position value
      d.checkClass
      return (none, position + 1)
  return typed

/-- Phase 2 of a captured telescope: the author's defects, after phase 1 found none of the engine's. -/
def Context.judgeSnapshot (locals : List CapturedLocal) (typed : Option InitialContext) :
    Except ArtaEngine.Core.Refusal InitialContext := do
  if let some why := locals.findSome? CapturedLocal.unresolved? then throw why
  if locals.any (fun d => d.visible && d.name.isAnonymous) then throw ⟨"visible local has an anonymous name"⟩
  -- Phase 1 stops typing only at an entry that `unresolved?` refuses above.
  match typed with
  | some context => return context
  | none => throw ⟨"unresolved term metavariable in input"⟩

def Context.decodeSnapshot (sigs : Signatures) (scope : Scope) (fresh : Name)
    (locals : List CapturedLocal) : ExceptT ArtaEngine.Core.Refusal Search InitialContext := do
  let typed ← Context.checkSnapshot sigs scope fresh locals
  liftExcept (Context.judgeSnapshot locals typed)

/-- The context of a captured telescope: `checkSnapshot`, then `judgeSnapshot`.

Precondition, the reader's boundary contract: Lean's kernel accepts every local of `locals` in the
context of the locals before it, so each type is a type and each let value has its type. The reader does
not check this. It decodes each local's type and value against the signatures, and types the type only
as far as classifying the local as a proof or as data needs (`isProposition`), which does not check an
application's argument against the function's domain, a lambda's domain or a let value. A local of an
ill-typed type can be classified wrongly, and a formula over it read wrongly.

The types are trusted because of where they come from. On the reader wire (`decodeRequest`), the Lean
frontend has Lean's kernel check every captured local, the expected term and the instance list before it
writes a snapshot, and refuses one that fails, naming it. A wire snapshot's universe parameters come
from Lean's elaborator; the producer's kernel check does not check universe scope, and Lean's kernel
checks it when the declaration is admitted.

In the engine (`SourceShape.atSite`), the locals are the engine's own binders. Every argument in a term
the reader builds has its domain's type. Every application the reader builds from new arguments goes
through `Context.apply`. The construction census, which the build runs, lists the rest: reductions, row
constructions typed by equality, and generated range declarations. `Context.apply` checks each explicit
and implicit argument against the function's domain, up to the reader's conversion, with universe
levels compared up to normalization.

An instance argument is typed by its source. `Context.apply` accepts only a dictionary from one of three
sources, and only of the domain's class:

- An active local instance. The producer kernel-checks each local's type and the request's instance
  list. The engine's own instance binders are built by `Context.apply`.
- A book row. A reading takes no dictionary from a book row: book and host rows supply dictionaries
  only through canonical election, which only the validation harnesses run, and there admission
  kernel-checks each row's template against its declared class. A row's own instance parameters
  come from the other two sources and must match its declared domain.
- A fixed path. Each fixed path states its output class where it is defined. Its dictionaries are
  applications of its constant, or class parameters it reads off the type of a typed term, stated as
  their declared binder's class. `Context.apply` checks each use against the stated class. The
  dictionary control kernel-checks every reading and certificate of CORE-2 and Ch6A.

The construction census fails the build on any declaration that mints a dictionary or defines a fixed
path and is not in its reviewed table, so no fourth source can be added unreviewed.

Book rows are typed only by equality to an export declaration, a kernel-checked definition or a
snapshot local. An export's own typing is outside this contract.

Snapshots from anywhere else, such as tests, fixtures and requests built by hand or by a script, are
outside the guarantee. No typing check can catch a well-typed false local, such as an assumption
`h : 1 = 2`: the reader reads under it as given. -/
def Context.fromSnapshot (sigs : Signatures) (scope : Scope) (fresh : Name)
    (locals : List CapturedLocal) : Search InitialContext := do
  liftM (m := Read) ((← (Context.decodeSnapshot sigs scope fresh locals).run).mapError (·.message))

/-! ## Wire Graph Serialization

Encodes scoped `Term` values into a bottom-up, hash-consed JSON array of nodes so shared subterms
(such as repeated algebraic instance paths) are serialized once. -/

/-- Encodes a `Lean.Name` as a JSON array of string and natural components. -/
def nameParts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nameParts p).push (.str s)
  | .num p i => (nameParts p).push i

def levelJson : Level → Json
  | .zero => .arr #["zero"]
  | .succ u => .arr #["succ", levelJson u]
  | .max u v => .arr #["max", levelJson u, levelJson v]
  | .imax u v => .arr #["imax", levelJson u, levelJson v]
  | .param n => .arr #["param", .arr (nameParts n)]
  | .mvar id => .arr #["levelMVar", .arr (nameParts id.name)]

def binderText : BinderInfo → String
  | .default => "explicit" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instance"

/-- One node of the answer graph. Its operands are indices of earlier nodes, so two subterms are
equal exactly when their nodes are, and finding a node costs the node, not its subterm. -/
inductive WireNode where
  | const (name : Name) (levels : List Level)
  | sort (level : Level)
  | slot (index : Nat)
  | bvar (index : Nat)
  | lit (value : Literal)
  | app (fn arg : Nat)
  | binder (lam : Bool) (name : Name) (info : BinderInfo) (dom body : Nat)
  | letE (name : Name) (type value body : Nat) (nondep : Bool)
  | proj (typeName : Name) (idx base : Nat)
  deriving BEq, Hashable

def WireNode.json : WireNode → Json
  | .const n us => .arr #["const", .arr (nameParts n), .arr (us.toArray.map levelJson)]
  | .sort u => .arr #["sort", levelJson u]
  | .slot i => .arr #["local", i]
  | .bvar i => .arr #["bvar", i]
  | .lit (.natVal n) => .arr #["nat", n]
  | .lit (.strVal s) => .arr #["string", s]
  | .app f x => .arr #["app", f, x]
  | .binder lam n bi t b => .arr #[if lam then "lam" else "forall", .arr (nameParts n), binderText bi, t, b]
  | .letE n t v b d => .arr #["let", .arr (nameParts n), t, v, b, .bool d]
  | .proj n i b => .arr #["proj", .arr (nameParts n), i, b]

/-- Keep sharing so a long instance path is recorded only once in the response. -/
structure WireGraph where
  memo : Std.HashMap WireNode Nat := {}
  nodes : Array Json := #[]

/-- The answer is written inside the request's allowance. -/
abbrev WireEncode := StateT WireGraph Search

private def WireGraph.add (node : WireNode) : WireEncode Nat := do
  if let some i := (← get).memo.get? node then return i
  let i := (← get).nodes.size
  modify fun g => {memo := g.memo.insert node i, nodes := g.nodes.push node.json}
  return i

/-- `Term.eraseWith n none` and its encoding in one pass, one step per subterm visited: the oldest
`n` binders are telescope slots. A pure walk cannot see that two subterms are one shared object,
so a subterm that occurs twice is visited twice; the step charge keeps that inside the allowance. -/
def Term.encodeWire (n : Nat) (e : Term Γ) : WireEncode Nat := do
  Search.step
  match e with
  | .var i => WireGraph.add (if i.rev.val < n then .slot i.rev.val else .bvar i.val)
  | .const name us => WireGraph.add (.const name us)
  | .sort u => WireGraph.add (.sort u)
  | .lit v => WireGraph.add (.lit v)
  | .app f a _ => WireGraph.add (.app (← f.encodeWire n) (← a.encodeWire n))
  | .forallE b t body bi => WireGraph.add (.binder false b.name bi (← t.encodeWire n) (← body.encodeWire n))
  | .lam b t body bi => WireGraph.add (.binder true b.name bi (← t.encodeWire n) (← body.encodeWire n))
  | .letE b t v body d =>
    WireGraph.add (.letE b.name (← t.encodeWire n) (← v.encodeWire n) (← body.encodeWire n) d)
  | .proj name i base => WireGraph.add (.proj name i (← base.encodeWire n))

/-- The graph form of `Term.toWireExpr`. -/
def Term.wire (e : Term Γ) : WireEncode Nat := e.encodeWire Γ.length

end ArtaReader
