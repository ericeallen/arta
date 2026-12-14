module
public import ArtaEngine.Closer.RecordSite
public import ArtaEngine.Core.Source
public import ArtaEngine.Core.Term

/-!
# Checked interface extensions

Capability types through which readers, shapers, and closer verifiers propose new declarations to
`Adapter.lean` without touching Lean's kernel directly. `ExtensionPurpose` indexes `MemberSite` and
`Extension` so the ownership audit can restrict each constructor to its owning subsystem, while
`MemberSite.form` indexes the `GeneratedTerms` GADT so every site supplies the exact terms its form
requires. `Extension.apply` threads an `Inclusion I J` across each batch so previously read terms
rebase cleanly. (`@[expose]` lets importing modules unfold `MemberSite.form` during type checking.)
-/

public section
namespace ArtaEngine.Core

/-! ## Naming sites and purposes

`GeneratedSite` and `HeadingSite` seal the provenance (book coordinates and source slice) of
reader-introduced declarations. `MemberSite` pairs a site with its `ExtensionPurpose`. -/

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

/-- Compute the generated Lean name for this range site and kind. -/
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

/-- Build a heading site from a namespace and lexicon-checked token; restricted to the parser. -/
def HeadingSite.fromToken (ns : Lean.Name) (id : Ident) (book chapter declaration : Nat)
    (source : Slice) : HeadingSite := ⟨id.inNamespace ns, book, chapter, declaration, source⟩

/-- Whether a written heading introduces a theorem statement or a definition. -/
inductive HeadingKind where | theoremHeader | definition

/-- Range readers, heading readers, closer auxiliaries, projections and closer results have separate naming rights. -/
inductive ExtensionPurpose where | reading | heading | candidate | projection | closerResult

/-- A typed naming site indexed by the `ExtensionPurpose` permitted to create it. -/
inductive MemberSite : ExtensionPurpose → Type where
  | range (site : GeneratedSite) (kind : RangeKind) : MemberSite .reading
  | heading (site : HeadingSite) (kind : HeadingKind) : MemberSite .heading
  | auxiliary (owner : AuxiliaryOwner) (ordinal : Nat) (source : CandidateSource) : MemberSite .candidate
  | closerResult (slot : Closer.RecordSite) (part : Closer.CloserResultPart) : MemberSite .closerResult
  | equation (owner : HelperInterface.Origin) (ordinal : Nat) : MemberSite .projection

/-- The global Lean name assigned to a member site. -/
def MemberSite.name {purpose : ExtensionPurpose} : MemberSite purpose → Lean.Name
  | .range site kind => site.name kind
  | .heading site _ => site.name
  | .auxiliary owner ordinal _ => (GeneratedName.auxiliary owner ordinal).spelling
  | .closerResult slot part => slot.resultName part
  | .equation owner ordinal => (GeneratedName.equation owner ordinal).spelling

/-! ## Declaration forms and extension capabilities

`DeclarationForm` classifies the shape of declaration a site produces, `GeneratedTerms` holds its
type-checked term payload, and `Extension` is the sealed batch-insertion handle given to callers. -/

/-- The declaration shape expected by the adapter for a given `MemberSite`. -/
inductive DeclarationForm where | domain | theoremHeader | definition | theoremBody | equation (owner : HelperInterface.Origin)

/-- Map each member site to the `DeclarationForm` its builder must return. -/
@[expose] def MemberSite.form {p : ExtensionPurpose} : MemberSite p → DeclarationForm
  | .range _ .domain => .domain
  | .range _ .index | .range _ .rangeRead => .definition
  | .heading _ .theoremHeader => .theoremHeader
  | .heading _ .definition => .definition
  | .auxiliary .. | .closerResult .. => .theoremBody
  | .equation owner _ => .equation owner

/-- The terms a `GeneratedDeclaration` supplies to the adapter, indexed by `DeclarationForm`. -/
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
