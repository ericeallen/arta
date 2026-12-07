module
public import ArtaEngine.Closer.RecordSite
public import ArtaEngine.Core.Source
public import ArtaEngine.Core.Term

/-! A reader proposes declarations and receives a checked extension through a sealed operation. -/

public section
namespace ArtaEngine.Core

/-- A range site has one owner, one positive preorder ordinal, and the bytes that introduced it. -/
structure GeneratedSite where
  private mk ::
  owner : Lean.Name
  named : owner ≠ .anonymous
  book : Nat
  chapter : Nat
  declaration : Nat
  ordinal : Nat
  positive : 0 < ordinal
  source : Slice

/-- The range reader assigns the positive preorder ordinal at this written occurrence. -/
def GeneratedSite.forRange (owner : Lean.Name) (named : owner ≠ .anonymous)
    (book chapter declaration ordinal : Nat) (positive : 0 < ordinal) (source : Slice) : GeneratedSite :=
  ⟨owner, named, book, chapter, declaration, ordinal, positive, source⟩

def GeneratedSite.name (site : GeneratedSite) (kind : RangeKind) : Lean.Name :=
  (GeneratedName.range site.owner kind site.ordinal).spelling

/-- The chapter reader supplies the namespace at the heading, the token that passed
the lexicon, and the slice of the original chapter that introduced it. -/
structure HeadingSite where
  private mk ::
  name : Lean.Name
  book : Nat
  chapter : Nat
  declaration : Nat
  source : Slice

def HeadingSite.fromToken (ns : Lean.Name) (id : Ident) (book chapter declaration : Nat)
    (source : Slice) : HeadingSite := ⟨id.inNamespace ns, book, chapter, declaration, source⟩

inductive HeadingKind where | theoremHeader | definition

/-- Range readers, heading readers, closer auxiliaries, projections and closer results have separate naming rights. -/
inductive ExtensionPurpose where | reading | heading | candidate | projection | closerResult

inductive MemberSite : ExtensionPurpose → Type where
  | range (site : GeneratedSite) (kind : RangeKind) : MemberSite .reading
  | heading (site : HeadingSite) (kind : HeadingKind) : MemberSite .heading
  | auxiliary (owner : AuxiliaryOwner) (ordinal : Nat) (source : CandidateSource) : MemberSite .candidate
  | closerResult (slot : Closer.RecordSite) (part : Closer.CloserResultPart) : MemberSite .closerResult
  | equation (owner : HelperInterface.Origin) (ordinal : Nat) : MemberSite .projection

def MemberSite.name {purpose : ExtensionPurpose} : MemberSite purpose → Lean.Name
  | .range site kind => site.name kind
  | .heading site _ => site.name
  | .auxiliary owner ordinal _ => (GeneratedName.auxiliary owner ordinal).spelling
  | .closerResult slot part => slot.resultName part
  | .equation owner ordinal => (GeneratedName.equation owner ordinal).spelling

inductive DeclarationForm where | domain | theoremHeader | definition | theoremBody | equation (owner : HelperInterface.Origin)

@[expose] def MemberSite.form {p : ExtensionPurpose} : MemberSite p → DeclarationForm
  | .range _ .domain => .domain
  | .range _ .index | .range _ .rangeRead => .definition
  | .heading _ .theoremHeader => .theoremHeader
  | .heading _ .definition => .definition
  | .auxiliary .. | .closerResult .. => .theoremBody
  | .equation owner _ => .equation owner

inductive GeneratedTerms (I : Frozen) (u : Nat) : DeclarationForm → Type where
  | domain (statement : Tm I u []) : GeneratedTerms I u .domain
  | theoremHeader (statement : Tm I u []) : GeneratedTerms I u .theoremHeader
  | definition (type value : Tm I u []) : GeneratedTerms I u .definition
  | theoremBody (type proof : Tm I u []) : GeneratedTerms I u .theoremBody
  /-- Only the shaper's telescope and sort are inputs. The adapter obtains the
  statement and proof from the installed definition at this book position. -/
  | equation {position : HelperInterface.Origin} (owner : Global I)
      (located : owner.header.origin == .book position.book position.chapter position.declaration)
      (holes : Array (Class u)) (sort : Level u) : GeneratedTerms I u (.equation position)

/-- Each builder sees all earlier members in this batch. It runs once, after reserving
its exact name, with an inclusion for any terms it has already read. -/
structure GeneratedDeclaration (I : Frozen) (purpose : ExtensionPurpose := .reading) where
  site : MemberSite purpose
  levels : Array Lean.Name
  build : (J : Frozen) → Inclusion I J → Work (GeneratedTerms J levels.size site.form)

/-- The adapter supplies the operation. The reader can hand on the resulting state without
seeing the kernel or constructing a new interface. -/
structure Extension (state : Type) (interface : state → Frozen) (purpose : ExtensionPurpose := .reading) where
  private mk ::
  apply : (current : state) → List (GeneratedDeclaration (interface current) purpose) →
    Work {next : state // Inclusion (interface current) (interface next)}

end ArtaEngine.Core
