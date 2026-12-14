module
public import Lean.Data.NameMap

public section
/-! # Engine-generated declaration names

Define the naming scheme for engine-generated declarations. Author-facing generated components
(`_domain_i`, `_index_i`, `_rangeRead_i`, `_closer_i`, `_aux`/`_arta_aux`, and `_false`) begin with
`_` and are recognized by `isGeneratedComponent` to stay disjoint from author identifiers, whereas
defining equations use four-ordinal names under `Arta.Equation` via `HelperInterface.Origin`. -/
namespace ArtaEngine
open Lean (Name)

namespace HelperInterface

/-- The shaper assigns these ordinals before a closer is selected. -/
structure Origin where
  book : Nat
  chapter : Nat
  declaration : Nat
  deriving BEq

/-- Build the four-ordinal name `ns.<book>.<chapter>.<declaration>.<ordinal>`. -/
def Origin.atOrdinal (o : Origin) (ns : Name) (ordinal : Nat) : Name :=
  (((ns.num o.book).num o.chapter).num o.declaration).num ordinal

/-- Inverse of `Origin.atOrdinal`: decode `(origin, ordinal)` if the name is rooted at `ns`. -/
def Origin.fromName? (ns : Name) : Name → Option (Origin × Nat)
  | .num (.num (.num (.num base book) chapter) decl) i =>
    if base == ns then some (⟨book, chapter, decl⟩, i) else none
  | _ => none

end HelperInterface

/-- Which auxiliary obligation a range expression generates: carrier domain, index, or readback. -/
inductive RangeKind where | domain | index | rangeRead

/-- A reply uses the standalone namespace on the wire. The chapter assigns the
private theorem's slot before it receives that reply. -/
inductive AuxiliaryOwner where
  | standalone
  | chapter (name : Name) (slot : Nat)

/-- Base namespace for auxiliary theorems: `_arta_aux` on wire or `<chapter>._aux` in a chapter. -/
def AuxiliaryOwner.family : AuxiliaryOwner → Name
  | .standalone => `_arta_aux
  | .chapter name _ => name.str "_aux"

/-- Full prefix before the auxiliary ordinal (appending `.slot` for chapter-owned auxiliaries). -/
def AuxiliaryOwner.prefixName (owner : AuxiliaryOwner) : Name :=
  match owner with
  | .standalone => owner.family
  | .chapter _ slot => owner.family.num slot

/-- Range and closer sites start at one. A closer auxiliary's ordinal is its position in
the reply. A real equation belongs to its owner's book declaration. A contradiction
proves its slot's witness of `False` beside the slot's root. -/
inductive GeneratedName where
  | range (owner : Name) (kind : RangeKind) (ordinal : Nat)
  | closer (owner : Name) (ordinal : Nat)
  | auxiliary (owner : AuxiliaryOwner) (ordinal : Nat)
  | equation (owner : HelperInterface.Origin) (ordinal : Nat)
  | falseWitness (slot : Name)

private def equationNamespace := `Arta.Equation

/-- Render a `GeneratedName` to its concrete `Lean.Name`. -/
def GeneratedName.spelling : GeneratedName → Name
  | .range owner .domain i => owner.str s!"_domain_{i}"
  | .range owner .index i => owner.str s!"_index_{i}"
  | .range owner .rangeRead i => owner.str s!"_rangeRead_{i}"
  | .closer owner i => owner.str s!"_closer_{i}"
  | .auxiliary owner i => owner.prefixName.num i
  | .equation owner i => owner.atOrdinal equationNamespace i
  | .falseWitness slot => slot.str "_false"

/-- True when `name` has the four-ordinal shape emitted under `Arta.Equation`. -/
def GeneratedName.isEquation (name : Name) : Bool :=
  (HelperInterface.Origin.fromName? equationNamespace name).isSome

/-- The one test for a name component that only generated declarations use: the engine's
(`_aux`, `_domain_1`, `_closer_1`, `_false`, `_artaSentence`, …) and Lean's (`_private`,
`_proof_1`, …). It begins with an underscore, which no spelling the lexicon admits does, so a
written name never meets a generated one. The reader refuses an author a host name with such a
component, and the comparator refuses one in a submitted declaration inside the book. -/
def GeneratedName.isGeneratedComponent (component : String) : Bool := component.startsWith "_"

end ArtaEngine
