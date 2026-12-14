module
public import ArtaReader.Canonical

/-!
# First-Order Instance-Head Unification and Exclusion Checks

Computes whether two typeclass instance heads can overlap (have a common instance) via bounded
first-order Robinson unification over encoded head trees, and checks declared mutual-exclusion
rules across a merged world.

**Design choices:**
- **Disjoint parameter sides (`Side.left`, `Side.right`).** Tagging each head's free term and
  universe variables with its side lets one unification routine (`unify flex a b`) answer both
  two-sided overlap (`flex := fun _ => true`) and one-sided subsumption (`flex := (·.side == .left)`
  or `.right`) to classify every pair into `disjoint`, `equivalent`, `leftInstance`,
  `rightInstance`, or `meet`.
- **Scope-safe occurs check (`bind`).** `bind` rejects any substitution where the target term
  mentions the variable being eliminated or contains a dangling `bound` index (`!t.closed 0`),
  guaranteeing termination within the number of distinct flexible variables.
- **Explicit refusal on dependent families.** First-order unification cannot decide overlap when a
  binder body depends on its bound variable (`hasDependentFamily`); those cases report `noVerdict`
  rather than guessing.

**Map:**
- `Side`, `Parameter`, `Symbol`, `Tree`, `Head`: first-order encoding of normalized instance keys.
- `unify`, `Intersection`, `intersection`, `overlaps`: unification and pairwise overlap scan.
- `Exclusion`, `checkExclusions`, `AtKey`, `checkWorld`: mutual-exclusion and world re-election.
-/

public section
namespace ArtaReader.Meet
open Lean

/-- The two declaration telescopes are disjoint even when their parameter names coincide. -/
inductive Side where | left | right
  deriving BEq, Hashable, Repr

inductive Parameter where
  | term (side : Side) (index : Nat)
  | level (side : Side) (index : Nat)
  deriving BEq, Hashable, Repr

inductive Symbol where
  | name (n : Name) | universe (n : Name) | number (n : Nat) | string (s : String)
  | const | sort | app | proj | forallE (info : BinderInfo) | lam (info : BinderInfo) | sequence | endSeq
  | zero | succ | max | imax
  deriving BEq, Repr

/-- First-order head patterns after the world's synonym and proof-slot normalization.
Only the body of a binder can refer to its new de Bruijn index. -/
inductive Tree where
  | parameter (v : Parameter) | bound (index : Nat) | atom (s : Symbol)
  | pair (left right : Tree) | binder (domain body : Tree)
  deriving BEq, Repr

private def tagged (s : Symbol) (t : Tree) : Tree := .pair (.atom s) t

private def sequence (ts : List Tree) := ts.foldr (fun t rest => tagged .sequence (.pair t rest)) (.atom .endSeq)

private def levelTree (side : Side) (params : Std.HashMap Name Nat) (level : Level) : FormulaRead Tree := do
  Search.step
  match level with
  | .param n => return (params[n]?).elim (.atom (.universe n)) (fun j => .parameter (.level side j))
  | .zero => return .atom .zero
  | .succ u => return tagged .succ (← levelTree side params u)
  | .max u v => return tagged .max (.pair (← levelTree side params u) (← levelTree side params v))
  | .imax u v => return tagged .imax (.pair (← levelTree side params u) (← levelTree side params v))
  | .mvar _ => throw (.refused "undetermined universe in instance head")

/-- Normalization may collapse a large max tree to a single level. Pay for the original
occurrences before giving the level to Lean, then pay for the normalized tree as it is encoded. -/
private def normalizedLevelTree (side : Side) (params : Std.HashMap Name Nat) (u : Level) : FormulaRead Tree := do
  chargeInput u
  levelTree side params u.normalize
where
  chargeInput (level : Level) : SearchWork Unit := do
    Search.step
    match level with
    | .succ a => chargeInput a
    | .max a b | .imax a b => chargeInput a *> chargeInput b
    | .param _ | .mvar _ | .zero => pure ()

private def termTree (side : Side) (us : Std.HashMap Name Nat) (defined : Array Bool)
    (depth : Nat) (term : Term Γ) : FormulaRead Tree := do
  Search.step
  match term with
  | .var i => do
    if i.val < depth then return .bound i.val
    let index := i.val - depth
    let some isDefined := defined[index]? | throw (.noVerdict "instance head variable outside its telescope")
    if isDefined then throw (.noVerdict "instance head refers to a telescope definition")
    return .parameter (.term side index)
  | .const n levels => return tagged .const (.pair (.atom (.name n)) (sequence (← levels.mapM (normalizedLevelTree side us))))
  | .sort u => return tagged .sort (← levelTree side us u)
  | .app f a _ => return tagged .app (.pair (← termTree side us defined depth f) (← termTree side us defined depth a))
  | .proj n i t => return tagged .proj (.pair (.atom (.name n)) (.pair (.atom (.number i)) (← termTree side us defined depth t)))
  | .lit (.natVal n) => return .atom (.number n)
  | .lit (.strVal s) => return .atom (.string s)
  | .forallE _ d b bi =>
    return tagged (.forallE bi) (.binder (← termTree side us defined depth d)
      (← termTree side us defined (depth+1) b))
  | .lam _ d b bi =>
    return tagged (.lam bi) (.binder (← termTree side us defined depth d)
      (← termTree side us defined (depth+1) b))
  | .letE .. => throw (.noVerdict "instance head contains a local definition")

/-- Consume the same normalized input key that ordinary candidate search uses. -/
structure Head (Γ : Binders) where
  context : Context Γ
  key : Canonical.Key Γ
  universeParams : List Name

private def Head.buildTree (h : Head Γ) (side : Side) : FormulaRead Tree := do
  Search.step
  let mut params : Std.HashMap Name Nat := {}
  let mut index := 0
  for name in h.universeParams do
    Search.step
    params := params.insertIfNew name index
    index := index + 1
  let levels ← h.key.independentLevels.mapM (normalizedLevelTree side params)
  let defined ← h.context.definitionFlags
  let inputs ← h.key.inputs.mapM (termTree side params defined 0)
  return .pair (.atom (.name h.key.className)) (.pair (sequence levels) (sequence inputs))

private def exhaustedReason := "instance-head overlap check exhausted its allowance"

def Head.tree (h : Head Γ) (side : Side) : Canonical.Check Tree :=
  (h.buildTree side).result Search.defaultFuel exhaustedReason

private def Tree.parameters (t : Tree) (flex : Parameter → Bool) (seen : Std.HashSet Parameter) :
    SearchWork (Std.HashSet Parameter) := do
  Search.step
  match t with
  | .parameter v => return if flex v then seen.insert v else seen
  | .atom _ | .bound _ => return seen
  | .pair p q | .binder p q => q.parameters flex (← p.parameters flex seen)

private def Tree.mentions (t : Tree) (v : Parameter) : SearchWork Bool := do
  Search.step
  match t with
  | .parameter w => return w == v
  | .atom _ | .bound _ => return false
  | .pair p q | .binder p q => p.mentions v <||> q.mentions v

private def Tree.substitute (target : Tree) (v : Parameter) (value : Tree) : SearchWork Tree := do
  Search.step
  match target with
  | .parameter w => return if w == v then value else target
  | .pair p q => return .pair (← p.substitute v value) (← q.substitute v value)
  | .binder p q => return .binder (← p.substitute v value) (← q.substitute v value)
  | t => return t

private def Tree.closed (t : Tree) (depth : Nat) : SearchWork Bool := do
  Search.step
  match t with
  | .bound i => return i < depth
  | .parameter _ | .atom _ => return true
  | .pair p q => p.closed depth <&&> q.closed depth
  | .binder p q => p.closed depth <&&> q.closed (depth+1)

/-- A coordinate family can specialize to a constant family. First-order
head unification cannot decide this case until the shared matcher is linked. -/
private def Tree.hasDependentFamily (t : Tree) : SearchWork Bool := do
  Search.step
  match t with
  | .binder d b =>
    unless ← b.closed 0 do return true
    d.hasDependentFamily <||> b.hasDependentFamily
  | .pair a b => a.hasDependentFamily <||> b.hasDependentFamily
  | .atom _ | .bound _ | .parameter _ => return false

private inductive Equation where | equal | disjoint | substitute (v : Parameter) (value : Tree)

private def bind (p : Parameter) (t : Tree) : SearchWork Equation := do
  if ← t.mentions p then return .disjoint
  return if ← t.closed 0 then .substitute p t else .disjoint

private def difference (flex : Parameter → Bool) (lhs rhs : Tree) : SearchWork Equation := do
  Search.spend 2
  match lhs, rhs with
  | .parameter x, .parameter y =>
    return if x == y then .equal else if flex x then .substitute x (.parameter y)
      else if flex y then .substitute y (.parameter x) else .disjoint
  | .parameter x, t => if flex x then bind x t else return .disjoint
  | t, .parameter x => if flex x then bind x t else return .disjoint
  | .bound i, .bound j => return if i == j then .equal else .disjoint
  | .atom a, .atom b => return if a == b then .equal else .disjoint
  | .pair a b, .pair x y | .binder a b, .binder x y =>
    match ← difference flex a x with | .equal => difference flex b y | diff => return diff
  | _, _ => return .disjoint

/-- Each substitution eliminates one flexible variable. All rounds spend from the same
allowance, including each node visited again after a substitution. -/
private def unify (flex : Parameter → Bool) (p q : Tree) : FormulaRead (Option Tree) := do
  let params ← q.parameters flex (← p.parameters flex {})
  go params.size p q
where
  go (remaining : Nat) (a b : Tree) : FormulaRead (Option Tree) := do
    match ← difference flex a b with
    | .equal => return some a
    | .disjoint => return none
    | .substitute v t =>
      let n+1 := remaining | throw (.noVerdict "instance-head unification exceeded its variable count")
      go n (← a.substitute v t) (← b.substitute v t)

/-- Classification of two instance heads under first-order unification: disjoint, mutually
equivalent, one strictly more specific than the other, or overlapping at a proper `meet`. -/
inductive Intersection where
  | disjoint | equivalent | leftInstance | rightInstance | meet (mostGeneral : Tree)
  deriving BEq, Repr

private def Parameter.side : Parameter → Side | .term s _ | .level s _ => s

private def Tree.checkFamily (t : Tree) : FormulaRead Unit := do
  if ← t.hasDependentFamily then
    throw (.noVerdict "dependent coordinate-family overlap requires the shared instance matcher")

private def classify (a b : Tree) : FormulaRead Intersection := do
  let some common ← unify (fun _ => true) a b | return .disjoint
  let aMore := (← unify (fun v => v.side == .right) a b).isSome
  let bMore := (← unify (fun v => v.side == .left) a b).isSome
  return match aMore, bMore with
    | true, true => .equivalent
    | true, false => .leftInstance
    | false, true => .rightInstance
    | false, false => .meet common

/-- A meet records a possible further candidate. Election at a reached key
must still compare all candidates and all commitments in that world. -/
def intersection (left : Head Γ) (right : Head Δ) (allowance := Search.defaultFuel) :
    Canonical.Check Intersection := FormulaRead.result (fuel := allowance) (exhausted := exhaustedReason) do
  let a ← left.buildTree .left
  let b ← right.buildTree .right
  a.checkFamily
  b.checkFamily
  classify a b

structure Declaration where
  owner : Name
  binders : Binders
  head : Head binders

structure Overlap where
  left : Name
  right : Name
  kind : Intersection

private def addOverlaps (owner : Name) (left : Tree) (peers : List (Name × Tree))
    (found : List Overlap) : FormulaRead (List Overlap) := do
  let mut found := found
  for (rightOwner, right) in peers do
    Search.step
    let kind ← classify left right
    unless kind == .disjoint do found := ⟨owner, rightOwner, kind⟩ :: found
  return found

/-- Check the union in declaration-pair order under one allowance. Distinct class names are
disjoint, but every paired head still undergoes its formation and dependent-family checks. -/
def overlaps (ds : List Declaration) (allowance := Search.defaultFuel) : Canonical.Check (List Overlap) :=
  FormulaRead.result (fuel := allowance) (exhausted := exhaustedReason) do
    let first :: second :: rest := ds | return []
    let left ← first.head.buildTree .left
    -- The first pair builds both trees before checking either for a dependent family.
    let right ← second.head.buildTree .right
    left.checkFamily
    right.checkFamily
    let mut rights := [(second, right)]
    for d in rest do
      let tree ← d.head.buildTree .right
      tree.checkFamily
      rights := (d, tree) :: rights

    -- Each left head keeps a shared suffix of its class's list of right heads.
    let mut byClass : Std.HashMap Name (List (Name × Tree)) := {}
    let mut pairs := []
    for (d, tree) in rights do
      let cls := d.head.key.className
      let peers := byClass[cls]?.getD []
      unless peers.isEmpty do pairs := (d, peers) :: pairs
      byClass := byClass.insert cls ((d.owner, tree) :: peers)
    let mut found ← addOverlaps first.owner left (byClass[first.head.key.className]?.getD []) []
    for (d, peers) in pairs do
      found ← addOverlaps d.owner (← d.head.buildTree .left) peers found
    return found.reverse

/-- A declared exclusion applies to a carrier in the entire proposed world.
The lookup returns ordinary derivations. An interruption is never an absence. -/
structure Exclusion where
  owner : Name
  left : Name
  right : Name
  deriving BEq, Repr

/-- Checks that no carrier in `carriers` simultaneously derives both excluded classes of any rule
in `exclusions`. -/
def checkExclusions (exclusions : List Exclusion) (carriers : List (Term Γ))
    (derive : Name → Term Γ → Canonical.Check (List (Canonical.Source Γ))) : Canonical.Check Unit := do
  for x in exclusions do
    for carrier in carriers do
      let left ← derive x.left carrier
      let right ← derive x.right carrier
      if let a :: _ := left then
        if let b :: _ := right then
          throw (.refused s!"exclusion {x.owner} on {carrier.locator}: {x.left} from {repr a} and {x.right} from {repr b}")

/-- Re-evaluate the ordinary derivations at a reached key, including the
two parents and any declared meet that now has all of its premises. -/
structure AtKey (k : Canonical.Key Γ) where
  candidates : List (Canonical.Candidate k)
  adopted : List (Canonical.Choice k) := []
  fresh : List (Canonical.Choice k) := []
  frozen : List (Canonical.Candidate k) := []
  retained : Option (Canonical.Candidate k) := none

/-- A prospective union supplies a complete search in that union. Exclusions
also query previously unreached sides of carriers inherited from either import. -/
def checkWorld (keys : List (Canonical.Key Γ)) (carriers : List (Term Γ)) (rules : List Exclusion)
    (search : (k : Canonical.Key Γ) → Canonical.Check (AtKey k))
    (judgments : (k : Canonical.Key Γ) → Canonical.Judgments k)
    (side : Name → Term Γ → Canonical.Check (Canonical.Key Γ)) : Canonical.Check Unit := do
  checkExclusions rules carriers fun cls t => do
    let k ← side cls t
    return (← search k).candidates.map (·.source)
  for k in keys do
    let state ← search k
    discard <| Canonical.elect (judgments k) state.candidates state.adopted state.fresh state.frozen state.retained

end ArtaReader.Meet
