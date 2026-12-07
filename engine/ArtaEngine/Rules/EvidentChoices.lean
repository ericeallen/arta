module
public import ArtaEngine.Closer.Dispatch

public section
/-! The `evidentChoices` field of a text solution (R-1 §5). The text fixes the positions
and their closer slots before the solution is opened. A vector belongs to one such position.
The order of records in a submission does not change the text’s allocation order. -/
namespace ArtaEngine.Rules.Evident
open Lean (Name)
open Core Closer
open HelperProjection (Projection)

structure Site (κ : Type) where
  key : κ
  {interface : Frozen}
  {chapter : Projection interface}
  {levels : Array Name}
  {scope : Scope}
  slot : Dispatch.Slot chapter levels scope
  record : RecordSite
  origin : BinderId

/-- A defect in the trusted list of positions gives no verdict. -/
inductive LayoutError (κ : Type) where
  | repeated (key : κ)
  | wrongTag (key : κ)
  deriving BEq

def LayoutError.outcome {κ : Type} [ToString κ] : LayoutError κ → Result Unit
  | .repeated key => .unavailable (.engine s!"duplicate fallback position in the trusted inventory: {key}")
  | .wrongTag key => .unavailable (.engine s!"fallback position does not hold an evident slot: {key}")

structure Layout (κ : Type) [BEq κ] [Hashable κ] where
  private mk ::
  sites : List (Site κ)
  private keys : Std.HashSet κ

def Layout.freeze {κ : Type} [BEq κ] [Hashable κ] (sites : List (Site κ)) :
    Except (LayoutError κ) (Layout κ) := do
  let mut keys : Std.HashSet κ := {}
  for site in sites do
    if keys.contains site.key then throw (.repeated site.key)
    unless site.slot.isEvident do throw (.wrongTag site.key)
    keys := keys.insert site.key
  return ⟨sites, keys⟩

/-- Each selection is indexed by the actual catalog at its position in the original text. -/
inductive Selections {κ : Type} : List (Site κ) → Type where
  | nil : Selections []
  | cons {site : Site κ} {rest : List (Site κ)} :
      Choices site.slot.catalog → Selections rest → Selections (site :: rest)

def Selections.records {κ : Type} {sites : List (Site κ)} :
    Selections sites → List (κ × Array Nat)
  | .nil => []
  | .cons (site := s) selected rest => (s.key, selected.ordinals) :: rest.records

def Selections.get {κ : Type} : {sites : List (Site κ)} → Selections sites →
    (i : Fin sites.length) → Choices (sites.get i).slot.catalog
  | [], .nil, i => Fin.elim0 i
  | site :: rest, .cons head tail, i =>
    Fin.cases (motive := fun j => Choices ((site :: rest).get j).slot.catalog)
      head (fun j => tail.get j) i

/-- A malformed submission gives refusal. A key occurs exactly once and must name a site
from the original text, even when another site has an identical catalog or proof. -/
inductive SubmissionError (κ : Type) where
  | repeated (key : κ)
  | unknown (key : κ)
  | missing (key : κ)
  | outsideCatalog (key : κ) (index : Nat)
  deriving BEq

def SubmissionError.outcome {κ : Type} [ToString κ] : SubmissionError κ → Result Unit
  | .repeated key => .refused ⟨s!"duplicate submitted fallback position: {key}"⟩
  | .unknown key => .refused ⟨s!"unknown submitted fallback position: {key}"⟩
  | .missing key => .refused ⟨s!"missing submitted fallback position: {key}"⟩
  | .outsideCatalog key index => .refused ⟨s!"fallback {key}: choice {index} is outside Φ"⟩

def Layout.readSubmitted {κ : Type} [BEq κ] [Hashable κ] (layout : Layout κ)
    (rows : List (κ × WireChoices)) : Except (SubmissionError κ) (Selections layout.sites) := do
  let mut pending : Std.HashMap κ WireChoices := {}
  for (key, choices) in rows do
    unless layout.keys.contains key do throw (.unknown key)
    if pending.contains key then throw (.repeated key)
    pending := pending.insert key choices
  readSites pending layout.sites
where
  readSites (pending : Std.HashMap κ WireChoices) :
      (sites : List (Site κ)) → Except (SubmissionError κ) (Selections sites)
    | [] => return .nil
    | site :: rest => do
      let some wire := pending[site.key]? | throw (.missing site.key)
      let selected ← (wire.decode site.slot.catalog).mapError (.outsideCatalog site.key)
      return .cons selected (← readSites pending rest)

/-- Judge the witness at its designated source position using that position’s frozen slot
and validated snapshot selection. The proof determines neither the position nor the vector. -/
def Selections.judgeAt {κ : Type} {sites : List (Site κ)} (selected : Selections sites)
    (i : Fin sites.length) (auxiliaries : Array Wire.Auxiliary) (leaf : Wire.TermBlock) (treeLimit : Nat) :=
  let site := sites.get i
  site.slot.check site.record site.origin (.snapshot (selected.get i) auxiliaries leaf) treeLimit

end ArtaEngine.Rules.Evident
