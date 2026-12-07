module
public import Lean.Data.NameMap

public section
namespace ArtaEngine
open Lean (Name)

namespace HelperInterface

/-- The shaper assigns these ordinals before a closer is selected. -/
structure Origin where
  book : Nat
  chapter : Nat
  declaration : Nat
  deriving BEq

def Origin.atOrdinal (o : Origin) (ns : Name) (ordinal : Nat) : Name :=
  (((ns.num o.book).num o.chapter).num o.declaration).num ordinal

def Origin.fromName? (ns : Name) : Name → Option (Origin × Nat)
  | .num (.num (.num (.num base book) chapter) decl) i =>
    if base == ns then some (⟨book, chapter, decl⟩, i) else none
  | _ => none

end HelperInterface

inductive RangeKind where | domain | index | rangeRead

/-- A reply uses the standalone namespace on the wire. The chapter assigns the
private theorem's slot before it receives that reply. -/
inductive AuxiliaryOwner where
  | standalone
  | chapter (name : Name) (slot : Nat)

def AuxiliaryOwner.family : AuxiliaryOwner → Name
  | .standalone => `_arta_aux
  | .chapter name _ => name.str "_aux"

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

def GeneratedName.spelling : GeneratedName → Name
  | .range owner .domain i => owner.str s!"_domain_{i}"
  | .range owner .index i => owner.str s!"_index_{i}"
  | .range owner .rangeRead i => owner.str s!"_rangeRead_{i}"
  | .closer owner i => owner.str s!"_closer_{i}"
  | .auxiliary owner i => owner.prefixName.num i
  | .equation owner i => owner.atOrdinal equationNamespace i
  | .falseWitness slot => slot.str "_false"

def GeneratedName.isEquation (name : Name) : Bool :=
  (HelperInterface.Origin.fromName? equationNamespace name).isSome

/-- The one test for a name component that only generated declarations use: the engine's
(`_aux`, `_domain_1`, `_closer_1`, `_false`, `_artaSentence`, …) and Lean's (`_private`,
`_proof_1`, …). It begins with an underscore, which no spelling the lexicon admits does, so a
written name never meets a generated one. The reader refuses an author a host name with such a
component, and the comparator refuses one in a submitted declaration inside the book. -/
def GeneratedName.isGeneratedComponent (component : String) : Bool := component.startsWith "_"

end ArtaEngine
