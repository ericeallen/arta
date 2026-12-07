module
public import ArtaEngine.GeneratedName

public section
namespace ArtaEngine.Closer
open Lean

/-- The chapter allocates private names in source order, before there is a witness.
A worker refers to helpers by ordinal and never supplies any of these names. -/
structure RecordSite where
  private mk ::
  root : Name
  owner : AuxiliaryOwner

def RecordSite.standalone : RecordSite := ⟨`_arta_slot, .standalone⟩

/-- The root is the generated name of the sentence's `site`-th closer, so a book
or heading name cannot be one. The chapter's `ordinal` numbers its auxiliary family. -/
def RecordSite.inChapter (chapter : Name) (ordinal : Nat) (sentence : Name) (site : Nat) :
    Except String RecordSite := do
  let owner := AuxiliaryOwner.chapter chapter ordinal
  unless !chapter.isAnonymous && chapter.isPrefixOf sentence && !owner.family.isPrefixOf sentence && site != 0 do
    throw s!"invalid closer site {site} of {sentence} in chapter {chapter}"
  return ⟨(GeneratedName.closer sentence site).spelling, owner⟩

/-- A contradiction contributes a separate witness. Both names belong to the
source slot and are fixed before any candidate arrives. -/
inductive CloserResultPart where | parent | falseWitness

def RecordSite.resultName (site : RecordSite) : CloserResultPart → Name
  | .parent => site.root
  | .falseWitness => (GeneratedName.falseWitness site.root).spelling

def RecordSite.auxiliaryPrefix (s : RecordSite) : Name := s.owner.prefixName

def RecordSite.auxiliary (s : RecordSite) (ordinal : Nat) : Name :=
  (GeneratedName.auxiliary s.owner ordinal).spelling

/-- Named references have to pass book lookup. Neither an earlier slot's private
theorems nor this slot's own targets become book constants when installed. -/
def RecordSite.privateName (s : RecordSite) (n : Name) : Bool :=
  s.owner.family.isPrefixOf n || n == s.resultName .parent || n == s.resultName .falseWitness

end ArtaEngine.Closer
