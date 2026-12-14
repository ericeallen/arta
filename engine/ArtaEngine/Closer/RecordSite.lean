module
public import ArtaEngine.GeneratedName

public section
/-! # Closer record-site naming

Pre-allocate the private declaration names for one closer invocation (main result theorem, optional
contradiction witness, and numbered auxiliary theorems) from `(chapter, ordinal, sentence, site)`
through `GeneratedName` before any worker runs, keeping naming caller-owned. -/
namespace ArtaEngine.Closer
open Lean

/-- The chapter allocates private names in source order, before there is a witness.
A worker refers to helpers by ordinal and never supplies any of these names. -/
structure RecordSite where
  private mk ::
  root : Name
  owner : AuxiliaryOwner

/-- Default site used for standalone closer checks outside a chapter (`_arta_slot`, `_arta_aux`). -/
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

/-- Name of the main theorem (`site.root`) or its paired `_false` contradiction witness. -/
def RecordSite.resultName (site : RecordSite) : CloserResultPart → Name
  | .parent => site.root
  | .falseWitness => (GeneratedName.falseWitness site.root).spelling

/-- Prefix shared by all auxiliary theorem names allocated for this site. -/
def RecordSite.auxiliaryPrefix (s : RecordSite) : Name := s.owner.prefixName

/-- Name of the `ordinal`-th auxiliary theorem emitted for this site. -/
def RecordSite.auxiliary (s : RecordSite) (ordinal : Nat) : Name :=
  (GeneratedName.auxiliary s.owner ordinal).spelling

/-- Named references have to pass book lookup. Neither an earlier slot's private
theorems nor this slot's own targets become book constants when installed. -/
def RecordSite.privateName (s : RecordSite) (n : Name) : Bool :=
  s.owner.family.isPrefixOf n || n == s.resultName .parent || n == s.resultName .falseWitness

end ArtaEngine.Closer
