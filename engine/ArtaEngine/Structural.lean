module
public import Lean.Environment

public section
/-! The chapter shaper traverses source terms and collects their referenced names.
Its four clients use only the operations enumerated in Core's ownership check. -/
namespace ArtaEngine.Structural
open Lean

/-- Visits occurrences in preorder, with one budget for the whole expression.
A binder extends the depth of its body only. A replacement completes that occurrence.
The pinned update operations reuse unchanged nodes for read-only folds. -/
@[expose] def transform {α : Type} (budget : Nat) (e : Expr) (start : α)
    (visit : α → Nat → Expr → α) (atom : Nat → Expr → Expr)
    (replaceNode? : Nat → Expr → Option Expr := fun _ _ => none) : Except String (Expr × α) := do
  let (mapped, _, state) ← (go 0 e).run (budget, start)
  return (mapped, state)
where
  go (depth : Nat) (term : Expr) : StateT (Nat × α) (Except String) Expr := do
    let (fuel, state) ← get
    if fuel == 0 then throw "term traversal budget exhausted"
    set (fuel - 1, visit state depth term)
    if let some replacement := replaceNode? depth term then return replacement
    match term with
    | .app f a => return term.updateApp! (← go depth f) (← go depth a)
    | .lam _ d b _ => return term.updateLambdaE! (← go depth d) (← go (depth + 1) b)
    | .forallE _ d b _ => return term.updateForallE! (← go depth d) (← go (depth + 1) b)
    | .letE _ d v b _ => return term.updateLetE! (← go depth d) (← go depth v) (← go (depth + 1) b)
    | .proj _ _ b => return term.updateProj! (← go depth b)
    | .mdata _ b => return term.updateMData! (← go depth b)
    | .const .. | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => return atom depth term

private def foldGlobals {α : Type} (budget : Nat) (e : Expr) (start : α)
    (visit : α → Name → Option (List Level) → α) : Except String α :=
  Prod.snd <$> transform budget e start (fun state _ node =>
    match node with
    | .const name levels => visit state name (some levels)
    | .proj name _ _ => visit state name none
    | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. |
      .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => state) (fun _ atom => atom)

def constants (budget : Nat) (e : Expr) : Except String NameSet :=
  foldGlobals budget e {} fun names name _ => names.insert name

/-- Default node budget for one term in the dispatcher and the table builder. -/
def termBudget : Nat := 10000000

end ArtaEngine.Structural
