module
public import ArtaReader.Resolve

/-!
# Stated Common-Key Overlap Checks

Decides whether two declared typeclass rows (`StatedHead`) can overlap and, if so, locates an
already-stated head in the declaration table where `Canonical.elect` can check their agreement.

**Design choices:**
- **Conservative upper-bound apartness (`termMeet`, `levelMeet`).** Classifies two head keys as
  `.apart` (provably disjoint rigid constructors), `.unique` (at most one common ground instance),
  or `.openFamily`.
- **No synthetic joint contexts.** Rather than inventing a fresh unified context for two
  overlapping rows, `statedCommonKey` checks whether one row covers the other (`StatedHead.covers`)
  or, for a `.unique` overlap, whether another stated ground head covers both and determines their
  universe levels; otherwise it refuses and asks the author to state a common key explicitly.
-/
public section
namespace ArtaReader.Canonical
open Lean RowAdmission

/-- With the row parameters kept apart, rigid constructors can exclude a
common instance or force its entire input vector. An open intersection needs
one of the schemas to state the common key. -/
private inductive Intersection where
  | apart | unique | openFamily
  deriving BEq

private def Intersection.both : Intersection → Intersection → Intersection
  | .apart, _ | _, .apart => .apart
  | .openFamily, _ | _, .openFamily => .openFamily
  | .unique, .unique => .unique

private def levelMeet (a b : Level) : Intersection :=
  if !a.hasParam && !b.hasParam && !a.isEquiv b then .apart
  else if a.hasParam && b.hasParam then .openFamily else .unique

private def vectorMeet (meet : α → β → Intersection) (xs : List α) (ys : List β) : Intersection :=
  if xs.length != ys.length then .apart else
    (xs.zip ys).foldl (fun acc (x,y) => acc.both (meet x y)) .unique

private def flexible (depth : Nat) (e : Term Γ) : Bool :=
  (match e.getAppFn with | .var i => i.val ≥ depth | _ => false) || (naturalOffset? e).isSome

private def fixed (depth : Nat) : Term Γ → Bool
  | .var i => i.val < depth
  | .lit _ => true
  | .const _ us => !us.any Level.hasParam
  | .sort u => !u.hasParam
  | .app f a _ => fixed depth f && fixed depth a
  | .proj _ _ t => fixed depth t
  | .forallE _ t b _ | .lam _ t b _ => fixed depth t && fixed (depth+1) b
  | .letE _ t v b _ => fixed depth t && fixed depth v && fixed (depth+1) b

/-- This is an upper bound on the intersection. A row variable (including
a coordinate family or an invertible Nat index) can never prove apartness.
Variables under the key's own binders are rigid in both rows. -/
private def termMeet (depth : Nat) (a : Term Γ) (b : Term Δ) : Intersection :=
  if flexible depth a then if fixed depth b then .unique else .openFamily
  else if flexible depth b then if fixed depth a then .unique else .openFamily
  else match a,b with
    | .var i, .var j => if i.val == j.val then .unique else .apart
    | .lit x, .lit y => if x == y then .unique else .apart
    | .const n us, .const m vs => if n == m then vectorMeet levelMeet us vs else .apart
    | .sort u, .sort v => levelMeet u v
    | .app f x _, .app g y _ => (termMeet depth f g).both (termMeet depth x y)
    | .proj n i x, .proj m j y => if n == m && i == j then termMeet depth x y else .apart
    | .forallE _ t x bi, .forallE _ u y bj | .lam _ t x bi, .lam _ u y bj =>
      if bi == bj then (termMeet depth t u).both (termMeet (depth+1) x y) else .apart
    | .letE _ t v x d, .letE _ u w y d' =>
      if d == d' then ((termMeet depth t u).both (termMeet depth v w)).both (termMeet (depth+1) x y) else .apart
    | _,_ => .apart
termination_by structural a

/-- One declared ordinary or selection row paired with its normalized `Key` in its own formal
context. -/
structure StatedHead where
  pattern : Pattern
  source : String
  key : Key pattern.binders

private def StatedHead.covers (a b : StatedHead) : Check Bool := do
  let p := a.pattern
  let some s ← matchCheckedRowInputs p.params a.key.inputs b.key.inputs
    a.key.independentLevels b.key.independentLevels (some (p.formals,b.pattern.formals))
    (sameInput := fun _ _ => pure true)
    | return false
  -- The material match captures actual proofs. Only the structural index can
  -- establish containment, with its proof and world coordinates kept rigid.
  let patterns := a.key.indexInputs.map fun t => t.mapLevels (·.substParams (fun n => s.levels.lookup n))
  return (← matchCheckedRowInputs [] patterns b.key.indexInputs (rigidSuffix := (IndexScope []).length)).isSome

/-- Input types can force independent universes even when both written levels
are variables. At a ground witness, match the inputs before consulting the
asserted levels. A witness at one universe cannot stand for all universes. -/
private def determinedLevels (p witness : StatedHead) : Check (List (Option Level)) := do
  let some s ← matchCheckedRowInputs p.pattern.params p.key.inputs witness.key.inputs [] []
    (some (p.pattern.formals,witness.pattern.formals)) (sameInput := fun _ _ => pure true)
    | return []
  return p.key.independentLevels.map fun u => (s.level u).toOption

/-- Return the stated telescope in which election must check this pair.
An arbitrary example of an open family cannot establish agreement there. -/
def statedCommonKey (left right : StatedHead × Nat) (stated : List (StatedHead × Nat)) : Check (Option Nat) := do
  let (a,i) := left
  let (b,j) := right
  if a.key.className != b.key.className then return none
  let levels := vectorMeet levelMeet a.key.independentLevels b.key.independentLevels
  let inputs := vectorMeet (termMeet 0) a.key.indexInputs b.key.indexInputs
  if levels == .apart || inputs == .apart then return none
  if ← a.covers b then return some j
  if ← b.covers a then return some i
  if inputs == .unique then
    for (c,k) in stated do
      unless c.key.className == a.key.className && c.key.inputs.all (fixed 0) &&
          (← a.covers c) && (← b.covers c) do continue
      let us ← determinedLevels a c
      let vs ← determinedLevels b c
      if us.length == c.key.independentLevels.length && vs.length == us.length &&
          (us.zip vs).all (fun (u,v) => u.isSome || v.isSome) then return some k
  throw (.refused s!"{a.source} and {b.source} need a stated common key for {a.key.className} on {a.key.inputLocations} and {b.key.inputLocations}")

end ArtaReader.Canonical
