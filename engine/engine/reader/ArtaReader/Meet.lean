module
public import ArtaReader.Canonical

public section
namespace ArtaReader.Meet
open Lean

/-- The two declaration telescopes are disjoint even when their parameter names coincide. -/
inductive Side where | left | right
  deriving BEq, Repr

inductive Parameter where
  | term (side : Side) (index : Nat)
  | level (side : Side) (index : Nat)
  deriving BEq, Repr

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

private def levelTree (side : Side) (params : List Name) : Level → Canonical.Check Tree
  | .param n => return (params.idxOf? n).elim (.atom (.universe n)) (fun j => .parameter (.level side j))
  | .zero => return .atom .zero
  | .succ u => return tagged .succ (← levelTree side params u)
  | .max u v => return tagged .max (.pair (← levelTree side params u) (← levelTree side params v))
  | .imax u v => return tagged .imax (.pair (← levelTree side params u) (← levelTree side params v))
  | .mvar _ => throw (.refused "undetermined universe in instance head")

private def termTree (side : Side) (us : List Name) (depth : Nat) (c : Context Γ) : Term Γ → Canonical.Check Tree
  | .var i => do
    if i.val < depth then return .bound i.val
    if c.isDefined i then throw (.noVerdict "instance head refers to a telescope definition")
    return .parameter (.term side (i.val - depth))
  | .const n levels => return tagged .const (.pair (.atom (.name n)) (sequence (← levels.mapM (fun l => levelTree side us l.normalize))))
  | .sort u => return tagged .sort (← levelTree side us u)
  | .app f a _ => return tagged .app (.pair (← termTree side us depth c f) (← termTree side us depth c a))
  | .proj n i t => return tagged .proj (.pair (.atom (.name n)) (.pair (.atom (.number i)) (← termTree side us depth c t)))
  | .lit (.natVal n) => return .atom (.number n)
  | .lit (.strVal s) => return .atom (.string s)
  | .forallE binder d b bi =>
    return tagged (.forallE bi) (.binder (← termTree side us depth c d)
      (← termTree side us (depth+1) (c.underBinder binder d bi) b))
  | .lam binder d b bi =>
    return tagged (.lam bi) (.binder (← termTree side us depth c d)
      (← termTree side us (depth+1) (c.underBinder binder d bi) b))
  | .letE .. => throw (.noVerdict "instance head contains a local definition")

/-- Consume the same normalized input key that ordinary candidate search uses. -/
structure Head (Γ : Binders) where
  context : Context Γ
  key : Canonical.Key Γ
  universeParams : List Name

def Head.tree (h : Head Γ) (side : Side) : Canonical.Check Tree := do
  return .pair (.atom (.name h.key.className)) (.pair (sequence (← h.key.independentLevels.mapM (fun u => levelTree side h.universeParams u.normalize)))
    (sequence (← h.key.inputs.mapM (termTree side h.universeParams 0 h.context))))

private def Tree.parameters : Tree → List Parameter
  | .parameter v => [v]
  | .atom _ | .bound _ => []
  | .pair p q | .binder p q => p.parameters ++ q.parameters

private def Tree.substitute (target : Tree) (v : Parameter) (value : Tree) : Tree := match target with
  | .parameter w => if w == v then value else .parameter w
  | .pair p q => .pair (p.substitute v value) (q.substitute v value)
  | .binder p q => .binder (p.substitute v value) (q.substitute v value)
  | t => t

private def Tree.closed (depth : Nat) : Tree → Bool
  | .bound i => i < depth
  | .parameter _ | .atom _ => true
  | .pair p q => p.closed depth && q.closed depth
  | .binder p q => p.closed depth && q.closed (depth+1)

/-- A coordinate family can specialize to a constant family. First-order
head unification cannot decide this case until the shared matcher is linked. -/
private def Tree.hasDependentFamily : Tree → Bool
  | .binder d b => !b.closed 0 || d.hasDependentFamily || b.hasDependentFamily
  | .pair a b => a.hasDependentFamily || b.hasDependentFamily
  | .atom _ | .bound _ | .parameter _ => false

private inductive Equation where | equal | disjoint | substitute (v : Parameter) (value : Tree)

private def bind (p : Parameter) (t : Tree) : Equation :=
  if t.parameters.contains p || !t.closed 0 then .disjoint else .substitute p t

private def difference (flex : Parameter → Bool) : Tree → Tree → Equation
  | .parameter x, .parameter y =>
    if x == y then .equal else if flex x then .substitute x (.parameter y)
    else if flex y then .substitute y (.parameter x) else .disjoint
  | .parameter x, t => if flex x then bind x t else .disjoint
  | t, .parameter x => if flex x then bind x t else .disjoint
  | .bound i, .bound j => if i == j then .equal else .disjoint
  | .atom a, .atom b => if a == b then .equal else .disjoint
  | .pair a b, .pair x y | .binder a b, .binder x y =>
    match difference flex a x with | .equal => difference flex b y | diff => diff
  | _, _ => .disjoint

/-- Each nontrivial substitution eliminates one distinct flexible variable from
both trees. The occurs and scope checks prevent it from returning in its value. -/
private def unify (flex : Parameter → Bool) (p q : Tree) : Read (Option Tree) :=
  go ((p.parameters ++ q.parameters).filter flex |>.eraseDups.length) p q
where
  go (remaining : Nat) (a b : Tree) : Read (Option Tree) := do
    match difference flex a b with
    | .equal => return some a
    | .disjoint => return none
    | .substitute v t =>
      let n+1 := remaining | throw "instance-head unification exceeded its variable count"
      go n (a.substitute v t) (b.substitute v t)

inductive Intersection where
  | disjoint | equivalent | leftInstance | rightInstance | meet (mostGeneral : Tree)
  deriving BEq, Repr

private def Parameter.side : Parameter → Side | .term s _ | .level s _ => s

/-- A meet records a possible further candidate. Election at a reached key
must still compare all candidates and all commitments in that world. -/
def intersection (left : Head Γ) (right : Head Δ) : Canonical.Check Intersection := do
  let a ← left.tree .left
  let b ← right.tree .right
  if a.hasDependentFamily || b.hasDependentFamily then
    throw (.noVerdict "dependent coordinate-family overlap requires the shared instance matcher")
  let some common ← (unify (fun _ => true) a b).mapError .noVerdict | return .disjoint
  let aMore := (← (unify (fun v => v.side == .right) a b).mapError .noVerdict).isSome
  let bMore := (← (unify (fun v => v.side == .left) a b).mapError .noVerdict).isSome
  return match aMore, bMore with
    | true, true => .equivalent
    | true, false => .leftInstance
    | false, true => .rightInstance
    | false, false => .meet common

structure Declaration where
  owner : Name
  binders : Binders
  head : Head binders

structure Overlap where
  left : Name
  right : Name
  kind : Intersection

/-- Every pair in the union is inspected, including declarations from different
imports. A comparison telescope alone cannot establish joint derivability. -/
def overlaps : List Declaration → Canonical.Check (List Overlap)
  | [] => pure []
  | a :: rest => do
    let here ← rest.filterMapM fun b => do
      let kind ← intersection a.head b.head
      return if kind == .disjoint then none else some ⟨a.owner, b.owner, kind⟩
    return here ++ (← overlaps rest)

/-- A declared exclusion applies to a carrier in the entire proposed world.
The lookup returns ordinary derivations. An interruption is never an absence. -/
structure Exclusion where
  owner : Name
  left : Name
  right : Name
  deriving BEq, Repr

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
