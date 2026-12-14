module
public import ArtaEngine.Core.Types
public import ArtaEngine.HelperNames

public section
/-! # Deterministic unit selection order

Compute the dependency-closed, topologically ordered slice of book units needed by a closer request
(`SelectionOrder.select`), ordered by shaper ordinals `(book, chapter, declaration, instanceIndex)`
rather than source spelling or hash iteration. `roots` sorts matching indices with
`OrderedUnit.before` (spending quadratic sort fuel), and `select` runs an explicit-worklist
postorder DFS (`Visit.enter` / `Visit.emit`) ignoring host constants absent from `byName`. -/
namespace ArtaEngine.HelperProjection
open Core
open Lean (Name NameMap)

/-- A source unit contributes one symbol, its optional equation, or a whole inductive family.
Use the shaper's ordinals to order independent dependencies, before presentation introduces casts. -/
private structure OrderedUnit where
  position : HelperInterface.Origin
  instanceIndex : Nat
  head : Name
  dependencies : Array Nat

/-- Registry of installed book units indexed by every member symbol name. -/
structure SelectionOrder where
  private mk ::
  private byName : NameMap Nat := {}
  private units : Array OrderedUnit := #[]

/-- Empty unit-selection table. -/
def SelectionOrder.empty : SelectionOrder := {}

/-- Lexicographic order on `(book, chapter, declaration, instanceIndex)`. -/
private def OrderedUnit.before (x y : OrderedUnit) : Bool :=
  let position := (compare x.position.book y.position.book).then (compare x.position.chapter y.position.chapter)
  (position.then (compare x.position.declaration y.position.declaration) |>.then
    (compare x.instanceIndex y.instanceIndex)) == .lt

/-- Map raw symbol names to deduplicated installed unit indices sorted by `OrderedUnit.before`. -/
private def SelectionOrder.roots (g : SelectionOrder) (names : Array Name) : Work (Array Nat) := do
  let mut found : Std.HashSet Nat := {}
  for name in names do
    Work.spend
    if let some i := g.byName.find? name then found := found.insert i
  let indices := found.toArray
  Work.spend (indices.size * (1 + indices.size))
  return indices.qsort fun i j =>
    match g.units[i]?, g.units[j]? with
    | some a, some b => a.before b
    | _, _ => false

/-- Register a new unit whose head symbol is `members[0] = position.symbol instanceIndex` and
record edges to any already-installed units named in `dependencies`. -/
def SelectionOrder.add (g : SelectionOrder) (position : HelperInterface.Origin) (instanceIndex : Nat)
    (members dependencies : Array Name) : Work SelectionOrder := do
  let head := position.symbol instanceIndex
  unless members[0]? == some head do Work.engineFault "the selected unit has no head"
  let edges ← g.roots dependencies
  let names ← Work.forArray members g.byName fun n table => do
    Work.spend
    if table.contains n then Work.engineFault s!"repeated declaration unit {n}"
    return .yield (table.insert n g.units.size)
  return ⟨names, g.units.push ⟨position, instanceIndex, head, edges⟩⟩

/-- Worklist steps for iterative postorder traversal in `SelectionOrder.select`. -/
private inductive Visit where | enter (index : Nat) | emit (name : Name)

/-- A postorder visit over the unformed dependencies. Host names have no book unit.
Every edge points to a previously installed unit. -/
def SelectionOrder.select (g : SelectionOrder) (names : Array Name) : Work (Array Name) := do
  let roots ← g.roots names
  let (_, result) ← Work.forWorklist (roots.toList.map Visit.enter) (({} : Std.HashSet Nat), #[]) fun step rest (seen, out) => do
    match step with
    | .emit name => return (rest, seen, out.push name)
    | .enter i =>
      if seen.contains i then return (rest, seen, out)
      let some unit := g.units[i]? | Work.engineFault "missing installed declaration unit"
      Work.spend unit.dependencies.size
      let next := unit.dependencies.foldr (fun j more => .enter j :: more) (.emit unit.head :: rest)
      return (next, seen.insert i, out)
  return result

end ArtaEngine.HelperProjection
