import ArtaEngine.Modules.ChapterReading
import ArtaEngine.Structural

/-! # Scoped universe levels and provider matching

Convert raw `Lean.Level` terms into metavariable-free `ScopedLevel params` (indexing parameters in
`Fin params`) and solve syntactic first-order matching from provider universe parameters to
requester arguments (`matchProviderLevels`, with no algebraic simplification and no defaulting of
unused parameters). `ScopedLevel.read` uses tail-recursive `go`/`finishLevel` over an explicit
`LevelFrame` stack, charging one fuel unit per visited raw constructor while unwinding pushed
frames without extra fuel decrements. -/
namespace ArtaEngine.Modules
open Lean

/-- A closed universe level whose parameters are indices in `Fin params` (no metavariables). -/
inductive ScopedLevel (params : Nat) where
  | zero | succ (u : ScopedLevel params)
  | max (u v : ScopedLevel params) | imax (u v : ScopedLevel params)
  | var (position : Fin params)
  deriving BEq, DecidableEq, Repr

/-- Pending continuation frame for the explicit-stack traversal in `ScopedLevel.read`. -/
private inductive LevelFrame (p : Nat) where
  | unary (apply : ScopedLevel p → ScopedLevel p)
  | binary (join : ScopedLevel p → ScopedLevel p → ScopedLevel p) (right : Level)

/-- Next step of `ScopedLevel.read`: either descend into `u` or finish with a built level. -/
private inductive LevelStep (p : Nat) where
  | visit (u : Level) (parents : List (LevelFrame p))
  | done (value : ScopedLevel p)

/-- Unwind finished unary frames and pivot to the right operand of the nearest binary frame. -/
private def finishLevel {p : Nat} (value : ScopedLevel p) : List (LevelFrame p) → LevelStep p
  | [] => .done value
  | .unary f :: rest => finishLevel (f value) rest
  | .binary join right :: rest => .visit right (.unary (join value) :: rest)

/-- Charge every constructor, including both uses of a shared child. The returned
allowance can be passed to the next level in the same request. -/
def ScopedLevel.read (params : Array Name) (level : Level) (budget : Nat := Structural.termBudget) :
    Except AdmissionError (Nat × ScopedLevel params.size) := go budget (.visit level [])
where
  go : Nat → LevelStep params.size → Except AdmissionError (Nat × ScopedLevel params.size)
    | remaining, .done value => return (remaining, value)
    | 0, .visit .. => throw (.unavailable "universe traversal budget exhausted")
    | fuel + 1, .visit u parents => do
      match u with
      | .zero => go fuel (finishLevel .zero parents)
      | .succ v => go fuel (.visit v (.unary .succ :: parents))
      | .max a b => go fuel (.visit a (.binary .max b :: parents))
      | .imax a b => go fuel (.visit a (.binary .imax b :: parents))
      | .param n =>
        let some i := params.finIdxOf? n | throw (.refused s!"undeclared universe {n}")
        go fuel (finishLevel (.var i) parents)
      | .mvar _ => throw (.refused "undetermined universe at a citation")

/-- Substitute every parameter `i : Fin p` in a `ScopedLevel p` with `σ[i] : ScopedLevel r`. -/
def ScopedLevel.instantiate {p r : Nat} (σ : Vector (ScopedLevel r) p) : ScopedLevel p → ScopedLevel r
  | .zero => .zero
  | .succ u => .succ (instantiate σ u)
  | .max u v => .max (instantiate σ u) (instantiate σ v)
  | .imax u v => .imax (instantiate σ u) (instantiate σ v)
  | .var i => σ[i]

/-- Partial substitution assigning a requester level to each provider parameter found so far. -/
private abbrev PartialLevels (p r : Nat) := Vector (Option (ScopedLevel r)) p

/-- Match a provider pattern level against a concrete requester level, extending `values` or failing
on a structural clash or inconsistent re-binding of a provider variable. -/
private def constrain {p r : Nat} (values : PartialLevels p r) :
    ScopedLevel p → ScopedLevel r → Option (PartialLevels p r)
  | .var i, target => do
    if let some prior := values[i] then
      guard (prior == target)
      return values
    return values.set i (some target)
  | .zero, .zero => some values
  | .succ u, .succ v => constrain values u v
  | .max u v, .max a b | .imax u v, .imax a b => do constrain (← constrain values u a) v b
  | .zero, _ | .succ _, _ | .max .., _ | .imax .., _ => none

/-- Collect the equations of the result and the prerequisite keys before closing
the substitution. A level absent from both cannot be chosen by default. -/
def matchProviderLevels {p r : Nat} (equations : Array (ScopedLevel p × ScopedLevel r)) :
    Option (Vector (ScopedLevel r) p) := do
  let partials ← equations.foldlM (init := Vector.replicate p none) fun σ (a,b) => constrain σ a b
  partials.mapM id

end ArtaEngine.Modules
