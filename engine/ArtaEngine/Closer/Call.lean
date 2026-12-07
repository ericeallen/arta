module
public import ArtaEngine.Rules.Signature
public import ArtaEngine.Closer.Frame

public section
set_option genSizeOf false
namespace ArtaEngine.Closer
open Core
open Rules (Citations LocalRef Profile Written)
variable {I : Frozen} {u : Nat} {s : Scope} {p : Profile I u} {ctx : Ctx I u s}

/-- A written closer premise retains its checked reading at the original tree and
telescope. Its credit comes from the occurrences in that very reading. -/
structure Bracket (p : Profile I u) (ctx : Ctx I u s) where
  private mk ::
  tree : p.reader.Tree s .raw
  reading : Written p ctx tree none
  citations : Citations p.language ctx

def Bracket.written {tree : p.reader.Tree s .raw} (read : Written p ctx tree none) :
    Work (Bracket p ctx) := do
  return ⟨tree, read, ← Citations.occurring p.language p.reader ctx read.term⟩

/-- All written brackets of one call. The helper gets the terms in source order.
The verifier uses the union of the credits, counting each fact or result once. -/
structure FixedPremises (ctx : Ctx I u s) where
  private mk ::
  terms : Array (Tm I u s)
  facts : Array Nat
  results : Array (Global I)

def FixedPremises.empty (ctx : Ctx I u s) : FixedPremises ctx := ⟨#[], #[], #[]⟩

def FixedPremises.ofBrackets (brackets : Array (Bracket p ctx)) : Work (FixedPremises ctx) := do
  let mut terms := #[]
  let mut citations : Citations p.language ctx := .empty
  for bracket in brackets do
    Work.spend
    terms := terms.push bracket.reading.term
    citations ← citations.union bracket.citations
  let (facts, results) ← citations.required
  return ⟨terms, facts, results⟩

/-- An undefined proposition in this exact telescope, numbered oldest first. -/
structure Fact (ctx : Ctx I u s) where
  private mk ::
  ordinal : Nat

private def factAt? (ctx : Ctx I u s) (ordinal : Nat) (ref : LocalRef s) : Work (Option (Fact ctx)) := do
  match ← ctx.lookup ref.pos with
  | .assumption .proposition _ => return some ⟨ordinal⟩
  | _ => return none

def Fact.atPosition (ctx : Ctx I u s) (ordinal : Nat) : Work (Fact ctx) := do
  Work.spend s.length
  unless ordinal < s.length do refuse "fact position outside the telescope"
  let ⟨id, pos⟩ ← At.lookup s (s.length - 1 - ordinal)
  let some fact ← factAt? ctx ordinal ⟨id, pos⟩ | refuse "inspection requires an undefined fact"
  return fact

/-- Eligible undefined facts in introduction order, with the latest fact excluded. -/
structure Catalog (latest : Fact ctx) where
  private mk ::
  facts : Array (Fact ctx)

def Catalog.eligible (latest : Fact ctx) (includeFact : Fact ctx → Work Bool) : Work (Catalog latest) := do
  let mut facts := #[]
  let refs ← Rules.positions s
  for h : i in [:refs.size] do
    Work.spend
    if i == latest.ordinal then continue
    if let some fact ← factAt? ctx i refs[i] then
      if ← includeFact fact then facts := facts.push fact
  return ⟨facts⟩

inductive Arguments (ctx : Ctx I u s) where
  | brackets (tag : {t : Tag // t ≠ .evident}) (premises : FixedPremises ctx)
  | evident (h : Fact ctx) (phi : Catalog h)

/-- The goal and both forms of closer call belong to the same formed context. -/
structure ScopedRequest (I : Frozen) (u : Nat) (s : Scope) where
  ctx : Ctx I u s
  goal : Tm I u s
  call : Arguments ctx
  /-- The canonical book instances elected in this exact telescope. -/
  dictionaries : Array (Tm I u s) := #[]
  /-- Accessors selected by the slot's frozen rows. A factory keeps its identity
  when passed as a whole dictionary and opens only at a field occurrence. -/
  forward : Lean.NameSet := {}
  fieldFactories : Lean.NameSet := {}

end ArtaEngine.Closer
