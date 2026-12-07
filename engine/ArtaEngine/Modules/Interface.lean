module
public import ArtaEngine.Modules.ChapterShape

public section
/-! The canonical kernel and source fields of an interface. The byte offsets of a reading
and a theorem's checked proof are independent of its public identity. -/
namespace ArtaEngine.Modules
open Lean

namespace Encoding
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

private def levelNode (params : List Name) : Level → Write Unit
  | .zero => tag 0
  | .succ _ => tag 1
  | .max .. => tag 2
  | .imax .. => tag 3
  | .param p => do
    let some i := params.idxOf? p | throw (.refused "undefined interface universe")
    tag 4; nat i
  | .mvar _ => throw (.refused "unresolved interface universe")

private def writeLevel (params : List Name) (out : ByteArray) (u : Level) : Except AdmissionError ByteArray :=
  Prod.snd <$> (levelNode params u).run out

private def binder : BinderInfo → Write Unit
  | .default => tag 0
  | .implicit => tag 1
  | .strictImplicit => tag 2
  | .instImplicit => tag 3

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
def expr (params : List Name) (conventions : Bool) (term : Expr)
    (budget : Nat := Structural.termBudget) : Write Unit := fun out => do
  let bytes ← InterfaceTerm.fold budget term out (fun acc _ => writeNode conventions acc) (writeLevel params)
  return ((), bytes)

private def record (r : KernelExport) (parameterCount : Nat) : Write Unit := do
  let cv := r.header
  name cv.name
  nat cv.levelParams.length
  let emit := fun term => expr cv.levelParams false term
  nat parameterCount
  let header ← liftM <| InterfaceTerm.foldHeader parameterCount Structural.termBudget cv.type (← get)
    (fun acc _ keep => writeNode keep acc) (writeLevel cv.levelParams)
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

private def premise (params : List Name) (p : CitationPremise) : Write Unit := do
  key p.key
  nat p.levels.length
  let (_, bytes) ← liftM <| InterfaceTerm.foldLevels (writeLevel params) Structural.termBudget p.levels (← get)
  set bytes
  let emit := fun term => expr params false term
  match p.signature with
  | .result prop => tag 0; emit prop
  | .notion w predicate => tag 1; emit w; emit predicate

private def citation (c : CitationUse) : Write Unit := do
  nat c.levelParams.length
  seq (premise c.levelParams) c.prerequisites.toList
  premise c.levelParams ⟨c.key,c.levels,c.signature⟩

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

def chapterBefore (a b : ChapterId) : Bool :=
  if a.book == b.book then Name.lt a.chapter b.chapter else Name.lt a.book b.book

private def pin (p : ImportPin) : Write Unit := do name p.id.book; name p.id.chapter; text p.interfaceHash.hex

private def declaration (d : DeclarationReading) : Write Unit := do
  record d.record d.parameterCount
  kind d.kind
  match d.origin with
  | .written _ => tag 0
  | .generated owner _ => tag 1; name owner
  opt key d.item
  let uses ← d.dependencies.holes.toList.mapM fun c => do
    let (_, bytes) ← liftM ((citation c).run ByteArray.empty)
    pure bytes
  seq (fun (b : ByteArray) => do nat b.size; modify (· ++ b))
    (uses.mergeSort fun a b => a.data.toList < b.data.toList).eraseReps
  seq name ((d.dependencies.conjectures.toList.eraseDups).mergeSort Name.lt)

/-- The current source reader supplies declaration records and direct pins. A scope
containing a notation table needs the checked row and world records from its owner. -/
def interface (s : ChapterShape) : Except AdmissionError ByteArray := do
  if s.scopes.any (fun scope => !scope.rows.isEmpty) then throw (.unavailable "interface requires the checked row table")
  let emit : Write Unit := do
    text "Arta chapter interface"; nat 3
    name s.id.book; name s.id.chapter; name s.namespaceRoot; name s.publishedSource
    match s.bookKind with
    | .ordinary => tag 0
    | .statementBook => tag 1
    seq pin (s.imports.toList.mergeSort fun a b => chapterBefore a.id b.id)
    seq (fun d => declaration d.toDeclarationReading)
      (s.declarations.toList.mergeSort fun a b => Name.lt a.name b.name)
  return (← emit.run ByteArray.empty).2
end Encoding

structure ChapterInterface where
  private mk ::
  shape : ChapterShape
  canonicalBytes : ByteArray
  hash : Digest

def ChapterInterface.extract (shape : ChapterShape) : Except AdmissionError ChapterInterface := do
  let bytes ← Encoding.interface shape
  return ⟨shape, bytes, Digest.ofBytes bytes⟩

end ArtaEngine.Modules
