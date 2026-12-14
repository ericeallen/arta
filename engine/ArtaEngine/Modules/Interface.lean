module
public import ArtaEngine.Modules.ChapterShape

public section
/-! # Canonical chapter interfaces

Serialize the public content of a `ChapterShape` into canonical bytes and hash it into a
`ChapterInterface` digest used to pin chapter imports and detect interface changes.

**Semantic identity over source layout.** Two revisions of a chapter produce the same interface
hash if they expose the same declarations, dependencies, and pins, even when proofs, comments,
byte offsets, or declaration order change. Theorem proof bodies and source byte spans are omitted;
universe parameters are encoded by positional index rather than name; imports and declarations are
sorted (already unique in `ChapterShape`), and citation holes and conjecture dependencies are
sorted and deduplicated before hashing.

**Selective binder preservation.** In a declaration header, `InterfaceTerm.foldHeader` passes
`keep = true` for the leading `parameterCount` source parameters so their binder names and
`BinderInfo` (implicit, strict-implicit, instance-implicit) enter the hash. Everywhere else
(`conventions = false`, including bodies, recursor rules, and citation premises), binder names and
`BinderInfo` are stripped, and `.regular _` hints erase their numeric reducibility height.

**Not yet covered by this format.** Version 3 (`"Arta chapter interface"`, tag `3`) refuses any
scope with notation rows (`!scope.rows.isEmpty`) as `.unavailable`, because notation tables require
checked row and world records from their owner.

**Parts.** `Encoding` defines the binary writer (`Write`), primitive codecs, bounded expression and
record encoders, and `Encoding.interface`; `ChapterInterface` and `ChapterInterface.extract` pair a
`ChapterShape` with its canonical bytes and SHA-256 `Digest`.
-/
namespace ArtaEngine.Modules
open Lean

/-! ## Canonical binary encoding -/

namespace Encoding
/-- Append-only byte-buffer writer carrying `AdmissionError` failures. -/
abbrev Write := StateT ByteArray (Except AdmissionError)

private def tag (n : UInt8) : Write Unit := modify (·.push n)
private def nat (n : Nat) : Write Unit := modify fun out => (out ++ (toString n).toUTF8).push 0
private def flag (b : Bool) : Write Unit := tag (if b then 1 else 0)
private def text (s : String) : Write Unit := do
  let bytes := s.toUTF8
  nat bytes.size
  modify (· ++ bytes)

private def seq {α : Type} (emit : α → Write Unit) (xs : List α) : Write Unit := do
  nat xs.length
  xs.forM emit

private def opt {α : Type} (emit : α → Write Unit) : Option α → Write Unit
  | none => tag 0
  | some x => do tag 1; emit x

private def name : Name → Write Unit
  | .anonymous => tag 0
  | .str p s => do tag 1; name p; text s
  | .num p i => do tag 2; name p; nat i

/-- Encode a universe level, mapping bound `.param` names to their positional index in `params`. -/
private def levelNode (params : UniverseParams) : Level → Write Unit
  | .zero => tag 0
  | .succ _ => tag 1
  | .max .. => tag 2
  | .imax .. => tag 3
  | .param p => do
    let some i := params.position? p | throw (.refused "undefined interface universe")
    tag 4; nat i
  | .mvar _ => throw (.refused "unresolved interface universe")

private def writeLevel (params : UniverseParams) (out : ByteArray) (u : Level) : Except AdmissionError ByteArray :=
  Prod.snd <$> (levelNode params u).run out

private def binder : BinderInfo → Write Unit
  | .default => tag 0
  | .implicit => tag 1
  | .strictImplicit => tag 2
  | .instImplicit => tag 3

/-- Encode one expression node. When `conventions` is true (source header parameters), include
binder names and `BinderInfo`; otherwise erase them. Reject `.mdata`, `.mvar`, and `.fvar`. -/
private def exprNode (conventions : Bool) : Expr → Write Unit
  | .bvar n => do tag 0; nat n
  | .sort _ => tag 1
  | .const n us => do tag 2; name n; nat us.length
  | .app .. => tag 3
  | .lam n _ _ bi => do
    tag 4
    if conventions then name n; binder bi
  | .forallE n _ _ bi => do
    tag 5
    if conventions then name n; binder bi
  | .letE _ _ _ _ nd => do tag 6; flag nd
  | .lit (.natVal n) => do tag 7; nat n
  | .lit (.strVal s) => do tag 8; text s
  | .proj n i _ => do tag 9; name n; nat i
  | .mdata .. | .mvar _ | .fvar _ => throw (.refused "invalid interface term")

private def writeNode (keepBinder : Bool) (out : ByteArray) (e : Expr) : Except AdmissionError ByteArray :=
  Prod.snd <$> (exprNode keepBinder e).run out

/-- Write the canonical prefix encoding. An exhausted traversal returns no bytes. -/
private def exprIn (params : UniverseParams) (conventions : Bool) (term : Expr)
    (budget : Nat := Structural.termBudget) : Write Unit := fun out => do
  let bytes ← InterfaceTerm.fold budget term out (fun acc _ => writeNode conventions acc) (writeLevel params)
  return ((), bytes)

/-- Encode a term under the given universe parameters, preserving their listed positions. -/
def expr (params : List Name) (conventions : Bool) (term : Expr)
    (budget : Nat := Structural.termBudget) : Write Unit :=
  exprIn (.ofList params) conventions term budget

/-- Encode an exported kernel constant: name, universe arity, parameter-aware header type, and
kind-specific payload (omitting theorem proof terms and numeric `.regular` hint heights). -/
private def record (r : KernelExport) (parameterCount : Nat) : Write Unit := do
  let cv := r.header
  let params := UniverseParams.ofList cv.levelParams
  name cv.name
  nat cv.levelParams.length
  let emit := fun term => exprIn params false term
  nat parameterCount
  let header ← liftM <| InterfaceTerm.foldHeader parameterCount Structural.termBudget cv.type (← get)
    (fun acc _ keep => writeNode keep acc) (writeLevel params)
  set header
  match r with
  | .theoremHeader _ all => tag 0; seq name all
  | .definition d =>
    tag 1; seq name d.all
    flag (d.safety == .safe)
    match d.hints with
    | .abbrev => tag 0
    | .opaque => tag 1
    | .regular _ => tag 2
    emit d.value
  | .inductiveType d =>
    tag 2; nat d.numParams; nat d.numIndices; seq name d.all; seq name d.ctors
    nat d.numNested; flag d.isRec; flag d.isUnsafe; flag d.isReflexive
  | .constructor d =>
    tag 3; name d.induct; nat d.cidx; nat d.numParams; nat d.numFields; flag d.isUnsafe
  | .recursor d =>
    tag 4; seq name d.all; nat d.numParams; nat d.numIndices; nat d.numMotives; nat d.numMinors
    flag d.k; flag d.isUnsafe
    seq (fun rule => do name rule.ctor; nat rule.nfields; emit rule.rhs) d.rules

private def key : Arta.CiteKey → Write Unit
  | .item s k n p => do tag 0; name s; name k; name n; opt name p
  | .obligation s n => do tag 1; name s; name n

private def premise (params : UniverseParams) (p : CitationPremise) : Write Unit := do
  key p.key
  nat p.levels.length
  let (_, bytes) ← liftM <| InterfaceTerm.foldLevels (writeLevel params) Structural.termBudget p.levels (← get)
  set bytes
  let emit := fun term => exprIn params false term
  match p.signature with
  | .result prop => tag 0; emit prop
  | .notion w predicate => tag 1; emit w; emit predicate

private def citation (c : CitationUse) : Write Unit := do
  let params := UniverseParams.ofList c.levelParams
  nat c.levelParams.length
  seq (premise params) c.prerequisites.toList
  premise params ⟨c.key,c.levels,c.signature⟩

private def kind : DeclarationKind → Write Unit
  | .theoremHeading => tag 0
  | .conjecture => tag 1
  | .definition => tag 2
  | .instanceDecl => tag 3
  | .inductiveType => tag 4
  | .structureDecl => tag 5
  | .classDecl => tag 6
  | .constructor => tag 7
  | .recursor => tag 8
  | .projection => tag 9
  | .proofField => tag 10
  | .domain => tag 11
  | .discharge => tag 12

/-- Lexicographic order on `ChapterId` used to sort import pins canonically. -/
def chapterBefore (a b : ChapterId) : Bool :=
  if a.book == b.book then Name.lt a.chapter b.chapter else Name.lt a.book b.book

private def pin (p : ImportPin) : Write Unit := do name p.id.book; name p.id.chapter; text p.interfaceHash.hex

/-- Encode one declaration without its source span; sort and deduplicate its citation holes and
conjecture dependencies so presentation order does not perturb the hash. -/
private def declaration (d : DeclarationReading) (scopeRows : Array Name) : Write Unit := do
  record d.record d.parameterCount
  kind d.kind
  match d.origin with
  | .written _ => tag 0
  | .generated owner _ => tag 1; name owner
  opt key d.item
  opt text d.title
  seq name scopeRows.toList
  let uses ← d.dependencies.holes.toList.mapM fun c => do
    let (_, bytes) ← liftM ((citation c).run ByteArray.empty)
    pure bytes
  seq (fun (b : ByteArray) => do nat b.size; modify (· ++ b))
    (uses.mergeSort fun a b => a.data.toList < b.data.toList).eraseReps
  seq name ((d.dependencies.conjectures.toList.mergeSort Name.lt).eraseReps)

/-- The current source reader supplies declaration records, heading titles, direct pins, and
the installation's pinned book rows. -/
def interface (s : ChapterShape) : Except AdmissionError ByteArray := do
  let emit : Write Unit := do
    text "Arta chapter interface"; nat 3
    name s.id.book; name s.id.chapter; name s.namespaceRoot; name s.publishedSource
    match s.bookKind with
    | .ordinary => tag 0
    | .statementBook => tag 1
    seq pin (s.imports.toList.mergeSort fun a b => chapterBefore a.id b.id)
    opt (fun d => text d.hex) s.rowsDigest
    seq name (((s.scopes.toList.flatMap (·.rows.toList)).mergeSort Name.lt).eraseReps)
    seq (fun d => declaration d.toDeclarationReading s.scopes[d.scope].rows)
      (s.declarations.toList.mergeSort fun a b => Name.lt a.name b.name)
  return (← emit.run ByteArray.empty).2
end Encoding

/-! ## Frozen chapter interface -/

/-- A validated `ChapterShape` paired with its canonical v3 interface bytes and SHA-256 digest. -/
structure ChapterInterface where
  private mk ::
  shape : ChapterShape
  canonicalBytes : ByteArray
  hash : Digest

/-- Compute the canonical encoding and SHA-256 digest of a validated `ChapterShape`. -/
def ChapterInterface.extract (shape : ChapterShape) : Except AdmissionError ChapterInterface := do
  let bytes ← Encoding.interface shape
  return ⟨shape, bytes, Digest.ofBytes bytes⟩

end ArtaEngine.Modules
