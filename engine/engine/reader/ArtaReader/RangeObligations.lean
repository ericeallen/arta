module
public import ArtaReader.Ranges

/-!
# Written Positions and Typed Nodes of a Range Reading

The data that every interpretation of the formula elaborator records at a written range site:
the position of a written subtree (`Position`), the kind of an `∧`/`∨` guard (`GuardKind`), the
guarded offset of a displayed leading term (`LeadingGuard`), and the typed value of each written
subtree (`TypedNode`, `WrittenNodes`). Registered mode, which is outside the trusted build, builds
its obligation inventory from them.

**Design choices:**
- **Nearest-child-first positions (`Position`).** A child shares its parent's cells and extends
  its hash, so a site costs the reader one cell whatever its depth.
- **Narrow renaming operations.** `WrittenNodes.rename` and `LeadingGuard.mapConstants` rename
  constants for registered mode's renumbering without exposing either type's constructor.
-/

public section
namespace ArtaReader.Range
open Lean

/-- The written value is read in this guard. Its offset is fixed by its position. -/
structure LeadingGuard (Γ : Binders) where
  private mk ::
  domain : Term Γ
  offset : Nat
  condition : Term Γ
  coordinate : Term (implicationBinder :: Γ)
  sourceCoordinates : List (OffsetKey Γ)

def LeadingGuard.make (c : Context Γ) (d : Term Γ) (j : Nat) (sources : List (OffsetKey Γ)) : Search (LeadingGuard Γ) := do
  unless d.isAppOfArity rangeIndexName 2 do throw "a leading equality needs a range"
  let #[lo,len] := d.getAppArgs | throw "invalid leading range"
  let position ← c.natNumeral j
  let nat ← c.constant `Nat
  let guardType ← c.call `LT.lt [.zero] #[nat, ← c.tableInstance `LT nat, position, len]
  let inner := c.underArrow guardType
  let coordinate ← inner.call (rangeIndexName.str "atOffset") []
    #[lo.weaken implicationBinder, len.weaken implicationBinder, position.weaken implicationBinder,
      Argument.term (.var 0)]
  return ⟨d, j, guardType, coordinate, sources⟩

/-- The guard with `f` applied to the constants of its terms. -/
def LeadingGuard.mapConstants (g : LeadingGuard Γ) (f : Name → Name) : LeadingGuard Γ :=
  {g with
    domain := g.domain.mapConstants f
    condition := g.condition.mapConstants f
    coordinate := g.coordinate.mapConstants f}

/-- Child indices in the expanded written slot. Prefix order numbers a selection
before its argument, even when its domain type refers to the argument's site.
The indices are kept nearest child first, so a child shares its parent's cells and
its hash extends the parent's: a site costs the reader one cell, whatever its depth.
A copied root-first path made the reader's memory quadratic in a formula's depth. -/
structure Position where
  private mk ::
  nearestFirst : List Nat
  hashCode : UInt64

instance : BEq Position := ⟨fun a b => a.hashCode == b.hashCode && a.nearestFirst == b.nearestFirst⟩
instance : Hashable Position := ⟨Position.hashCode⟩

def Position.root : Position := ⟨[], 7⟩

instance : Inhabited Position := ⟨.root⟩

/-- Left-to-right child ordinals, with the enclosing site preceding its children. -/
def Position.child (parent : Position) (field : Nat) : Position :=
  ⟨field :: parent.nearestFirst, mixHash parent.hashCode (hash field)⟩

/-- The child indices from the root. -/
def Position.toList (p : Position) : List Nat := p.nearestFirst.reverse

/-- The site at these child indices from the root. -/
def Position.ofList (indices : List Nat) : Position := indices.foldl .child .root

instance : ToString Position := ⟨fun p => toString p.toList⟩
instance : Ord Position := ⟨fun a b => compare a.toList b.toList⟩

inductive GuardKind where | conjunction | disjunction
  deriving DecidableEq

/-- Endpoint arithmetic belongs to the range reader. A closed value can be
negative even when the frozen interface has no integer type. -/
inductive NodeValue (Γ : Binders) where
  | term (value type : Term Γ)
  | closedEndpoint (value : Int)
  | openEndpoint (expression : Endpoint Γ)

/-- The value of a written subtree in the context in which it was read. -/
structure TypedNode where
  private mk ::
  scope : Binders
  context : Context scope
  value : NodeValue scope

def TypedNode.ofTerm (c : Context Γ) (term : Term Γ) : Read TypedNode := do
  return ⟨Γ, c, .term term (← c.typeOf term)⟩

def TypedNode.ofEndpoint (c : Context Γ) (e : Endpoint.Reading Γ) : TypedNode :=
  ⟨Γ, c, match e.closed with | some n => .closedEndpoint n | none => .openEndpoint e.tree⟩

structure WrittenNodes where
  private mk ::
  private rows : Std.HashMap Position TypedNode

def WrittenNodes.empty : WrittenNodes := ⟨{}⟩
def WrittenNodes.size (nodes : WrittenNodes) := nodes.rows.size
def WrittenNodes.find? (nodes : WrittenNodes) (path : Position) := nodes.rows[path]?

def WrittenNodes.insert (nodes : WrittenNodes) (path : Position) (row : TypedNode) : Read WrittenNodes := do
  if nodes.rows.contains path then throw s!"a written subtree was elaborated twice at {path}"
  return ⟨nodes.rows.insert path row⟩

def WrittenNodes.rename (nodes : WrittenNodes) (f : Name → Name) (sigs : Signatures) : WrittenNodes :=
  ⟨nodes.rows.fold (init := {}) fun rows path n =>
    let value := match n.value with
      | .term t ty => NodeValue.term (t.mapConstants f) (ty.mapConstants f)
      | .closedEndpoint z => .closedEndpoint z
      | .openEndpoint e => .openEndpoint e
    rows.insert path ⟨n.scope, n.context.mapConstants f sigs, value⟩⟩

structure TypedFormula (Γ : Binders) where
  term : Term Γ
  written : WrittenNodes

end ArtaReader.Range
