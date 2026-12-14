module
public import Lean.Declaration
public import ArtaEngine.Modules.Digest

public section
/-! Source positions, scopes and declaration readings shared by the scanner, the fixed reader
and the chapter's validating constructor. -/
namespace Arta
open Lean

inductive CiteKey where
  | item (source kind number : Name) (part : Option Name)
  | obligation (source target : Name)
  deriving BEq, Repr

def CiteKey.defined : CiteKey → Bool
  | .item source kind number part =>
    !source.isAnonymous && !kind.isAnonymous && !number.isAnonymous && part.all (!·.isAnonymous)
  | .obligation source target => !source.isAnonymous && !target.isAnonymous

class Cited (k : CiteKey) (φ : Prop) : Prop where
  proof : φ

class CitedNotion.{u} (k : CiteKey) {α : Sort u} (P : α → Prop) : Sort (max 1 u) where
  val : α
  property : P val

end Arta

namespace ArtaEngine.Modules
open Lean

structure ChapterId where
  book : Name
  chapter : Name
  deriving BEq, Hashable, Repr

structure ImportPin where
  id : ChapterId
  interfaceHash : Digest
  deriving BEq, Repr

structure SourceSnapshot where
  private mk ::
  bytes : ByteArray
  text : String
  sha256 : Digest

/-- The bytes and the digest have one origin, even if a file changes after it is read. -/
def SourceSnapshot.freeze (bytes : ByteArray) (pin : Digest) : Except String SourceSnapshot := do
  unless Digest.ofBytes bytes == pin do throw "source SHA-256 differs"
  let some text := String.fromUTF8? bytes | throw "source is not UTF-8"
  return ⟨bytes, text, pin⟩

structure Span where
  startByte : Nat
  endByte : Nat
  deriving BEq, Repr

def SourceSnapshot.boundary (s : SourceSnapshot) (i : Nat) : Bool :=
  if h : i < s.bytes.size then s.bytes[i] &&& 0xc0 != 0x80 else i == s.bytes.size

def Span.text (span : Span) (s : SourceSnapshot) : Except String String := do
  unless span.startByte < span.endByte && s.boundary span.startByte && s.boundary span.endByte do
    throw "invalid UTF-8 source span"
  let some text := String.fromUTF8? (s.bytes.extract span.startByte span.endByte)
    | throw "invalid UTF-8 source slice"
  return text

inductive Opening where
  | namespace_ (owner : Name) (hiddenNames : Array Name)
  | names (owner : Name) (onlyNames : Array Name)
  | scopedRows (owner : Name)

structure StandingBinder where
  name : Name
  type : Expr
  visibility : BinderInfo
  value : Option Expr := none

/-- The state in force from this byte position. The reader records scope changes in source order. -/
structure ChapterScope where
  fromByte : Nat
  namespaceName : Name
  opens : Array Opening := #[]
  standing : Array StandingBinder := #[]
  rows : Array Name := #[]

inductive HoleSignature where
  | result (proposition : Expr)
  | notion (witnessType predicate : Expr)

/-- The identity and signature of a prerequisite survive specialization. Its
terms may use only earlier positions of the same prerequisite telescope. -/
structure CitationPremise where
  key : Arta.CiteKey
  levels : List Level
  signature : HoleSignature

structure CitationUse where
  key : Arta.CiteKey
  levelParams : List Name
  levels : List Level
  prerequisites : Array CitationPremise
  signature : HoleSignature
  site : Span

structure Dependencies where
  holes : Array CitationUse := #[]
  conjectures : Array Name := #[]

/-- Only the original heading or a generated target at its owner's site can introduce a record. -/
inductive RecordOrigin where
  | written (span : Span)
  | generated (owner : Name) (span : Span)
  deriving BEq, Repr

def RecordOrigin.span : RecordOrigin → Span
  | .written s | .generated _ s => s

/-- The kernel part of a chapter export excludes a theorem's private proof. -/
inductive KernelExport where
  | theoremHeader (header : ConstantVal) (all : List Name)
  | definition (value : DefinitionVal)
  | inductiveType (value : InductiveVal)
  | constructor (value : ConstructorVal)
  | recursor (value : RecursorVal)

def KernelExport.header : KernelExport → ConstantVal
  | .theoremHeader h _ => h
  | .definition d => d.toConstantVal
  | .inductiveType d => d.toConstantVal
  | .constructor d => d.toConstantVal
  | .recursor d => d.toConstantVal

inductive DeclarationKind where
  | theoremHeading | conjecture | definition | instanceDecl | inductiveType | structureDecl | classDecl
  | constructor | recursor | projection | proofField | domain | discharge
  deriving BEq, Repr

structure DeclarationReading where
  record : KernelExport
  kind : DeclarationKind
  origin : RecordOrigin
  /-- The source parameters retained in the header, before the written result. -/
  parameterCount : Nat
  /-- The original ordinal is retained when a page presents a slice of the chapter. -/
  firstProofOrdinal : Nat := 1
  dependencies : Dependencies := {}
  item : Option Arta.CiteKey := none
  title : Option String := none

def DeclarationReading.name (d : DeclarationReading) : Name := d.record.header.name
def DeclarationReading.type (d : DeclarationReading) : Expr := d.record.header.type

inductive AdmissionError where
  | refused (reason : String)
  | unavailable (reason : String)
  deriving BEq, Repr

def AdmissionError.message : AdmissionError → String
  | .refused reason | .unavailable reason => reason

/-- Results of reading the commands in one source, before checking their ranges and ownership. -/
structure ChapterReadings where
  imports : Array ImportPin
  scopes : Array ChapterScope
  declarations : Array DeclarationReading

end ArtaEngine.Modules
