module
public import Lean.Data.NameMap

/-! # Closer context and interface restriction

Compute the two dependency-closed slices of an inspection closer request: the compressed local
telescope (`positions`) and the ordered subset of book interface units (`UnitIndex.order`).

**Linear-time, explicitly bounded traversals.** Both passes avoid unbounded recursion and provide
closed-form cost formulas (`localWork` and `interfaceWork`) for metering. `positions` keeps every
non-fact binder, every selected fact, and every variable referenced by `goal`, closing backward in
one pass over strictly earlier dependencies (`j < i`). `UnitIndex.order` traverses the unit graph
in at most `seeds.size + index.edges + units.size` steps, scheduling strictly earlier dependencies
(`j < i`) before emitting unit `i` and later companion units (`i < j`, such as a paired equation)
after emitting unit `i`.

**Shared by trusted slot and worker.** Both sides run the same restriction logic so the narrowed
context and interface presented to the worker match what the verifier checks on readback.

**Parts.** `Local`, `localWork`, and `positions` handle local telescope restriction; `UnitHeader`,
`interfaceWork`, `UnitIndex`, `UnitIndex.order`, `orderedUnits`, and `symbols` handle unit slicing.
-/
public section
namespace ArtaEngine.Closer.Restriction
open Lean (Name NameMap NameSet)

/-- The dependencies of a local's type and value, with its role in the selection. -/
structure Local where
  isFact : Bool
  dependencies : Array Nat
  deriving BEq, Inhabited

/-- All the symbols introduced by one declaration unit, and the names its header requires. -/
structure UnitHeader where
  names : Array Name
  dependencies : Array Name
  deriving BEq, Inhabited

/-- Entries, dependency edges, initial marks, and the construction of the embedding. -/
def localWork (entries : Array Local) (goal selected : Array Nat) : Nat :=
  entries.foldl (fun n e => n + 3 + e.dependencies.size) (1 + goal.size + selected.size)

/-- Γ position ↦ Γ″ position. Dependencies point strictly backward, so one backward pass
computes the least closed subsequence. The forward pass numbers the retained entries. -/
def positions (entries : Array Local) (goal selected : Array Nat) : Except String (Array (Option Nat)) := do
  let mut marked := entries.map (!·.isFact)
  for i in selected do
    unless entries[i]?.any (·.isFact) do throw s!"entry {i} is not a fact of Γ"
    marked := marked.set! i true
  for i in goal do
    unless i < entries.size do throw "the goal refers outside Γ"
    marked := marked.set! i true
  for step in [:entries.size] do
    let i := entries.size - 1 - step
    if marked[i]! then
      for j in entries[i]!.dependencies do
        unless j < i do throw "a telescope entry refers outside its prefix"
        marked := marked.set! j true
  let mut next := 0
  let mut pos := #[]
  for kept in marked do
    if kept then
      pos := pos.push (some next)
      next := next + 1
    else pos := pos.push none
  return pos

/-- Index all unit names, visit each dependency, and emit each reached unit once. -/
def interfaceWork (units : Array UnitHeader) (seeds : Array Name) : Nat :=
  units.foldl (fun n u => n + 2 + 2 * u.names.size + 5 * u.dependencies.size) (1 + seeds.size)

/-- Name lookup for an ordered collection of complete declaration units. The
chapter extends this index with its prefix. A wire reader builds it from its own rows. -/
structure UnitIndex where
  private mk ::
  private owners : NameMap Nat
  private count : Nat
  private edges : Nat

/-- Empty unit index with zero registered units and edges. -/
def UnitIndex.empty : UnitIndex := ⟨{}, 0, 0⟩

/-- True when `n` belongs to some unit registered in `index`. -/
def UnitIndex.contains (index : UnitIndex) (n : Name) := index.owners.contains n

/-- Register one `UnitHeader` at the next slot index, rejecting duplicate symbol names. -/
def UnitIndex.add (index : UnitIndex) (unit : UnitHeader) : Except String UnitIndex := do
  let mut owners := index.owners
  for n in unit.names do
    if owners.contains n then throw s!"duplicate interface symbol {n}"
    owners := owners.insert n index.count
  return ⟨owners, index.count + 1, index.edges + unit.dependencies.size⟩

/-- Explicit-stack worklist items for `UnitIndex.order`. -/
private inductive Visit (n : Nat) where
  | name (global : Name)
  | emit (unit : Fin n)

/-- Visit the reached entries of an indexed prefix. The same traversal runs in
the worker and the trusted slot. An installed prefix charges only the edges visited. -/
def UnitIndex.order {m : Type → Type} [Monad m] {α : Type} (index : UnitIndex)
    (units : Array α) (header : α → UnitHeader) (seeds : Array Name) (spend : Nat → m Unit) :
    ExceptT String m (Array (Fin units.size)) := do
  unless index.count == units.size do throw "interface index differs from its prefix"
  let mut seen : Std.HashSet Nat := {}
  let mut ordered := #[]
  liftM <| spend seeds.size
  let mut todo := seeds.toList.map Visit.name
  for _ in [:seeds.size + index.edges + units.size] do
    let step :: rest := todo | break
    liftM <| spend 1
    todo := rest
    match step with
    | .emit i => ordered := ordered.push i
    | .name n =>
      let some i := index.owners.find? n | continue
      if seen.contains i then continue
      if h : i < units.size then
        seen := seen.insert i
        let deps := (header units[i]).dependencies
        liftM <| spend (1 + 5 * deps.size)
        let mut earlier := []
        let mut later := []
        for dep in deps.toList.reverse do
          if let some j := index.owners.find? dep then
            if j < i then earlier := .name dep :: earlier
            else if i < j then later := .name dep :: later
        todo := earlier ++ .emit ⟨i,h⟩ :: (later ++ todo)
      else throw "unit outside its indexed prefix"
  return ordered

/-- Select the units of a received header in dependency order, preserving
the caller's order among independent seeds and the owner/equation pairing. -/
def orderedUnits (units : Array UnitHeader) (seeds : Array Name) : Except String (Array (Fin units.size)) := do
  let index ← units.foldlM (init := UnitIndex.empty) UnitIndex.add
  index.order (m := Id) units id seeds (fun _ => pure ())

/-- All names of the selected whole units. A host reference has no unit here. -/
def symbols (units : Array UnitHeader) (seeds : Array Name) : Except String NameSet := do
  let order ← orderedUnits units seeds
  return order.foldl (fun names i => units[i].names.foldl (·.insert ·) names) {}

end ArtaEngine.Closer.Restriction
