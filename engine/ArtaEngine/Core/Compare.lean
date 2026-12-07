module
public import ArtaEngine.Core.Arena
import all ArtaEngine.Core.Arena

public section
namespace ArtaEngine.Core
variable {k : StreamKind}

private inductive Pair where
  | terms (left right : Nat)
  | levels (left right : Nat)
  deriving BEq, Hashable

private structure Sides where
  left : Arena .declarations
  right : Arena .declarations
  leftParams : Array Lean.Name
  rightParams : Array Lean.Name

private def Sides.namesEqual (sides : Sides) (l r : Nat) : Work Bool := do
  return (← sides.left.nameAt l) == (← sides.right.nameAt r)

private def position (params : Array Lean.Name) (n : Lean.Name) : Work Nat := do
  let found ← Work.forRange params.size none fun i _ => do
    Work.spend
    if params[i] == n then return .done (some i.val)
    return .yield none
  let some i := found | refuse "unbound universe parameter"
  return i

/-- A parameter cell's position in its side's telescope, refusing an unbound one; `none` for any
other cell. -/
private def parameterAt (arena : Arena .declarations) (params : Array Lean.Name) : UCell → Work (Option Nat)
  | .param n => do return some (← position params (← arena.nameAt n))
  | _ => return none

/-- A worklist of edges between arenas. The memo keys distinguish the expression and
universe tables. Binder hints are wire fields and the let dependency bit is a kernel field. -/
private partial def Sides.compare (d : Sides) (pending : List Pair) (seen : Std.HashSet Pair) :
    Work Bool := do
  Work.spend
  let key :: rest := pending | return true
  if seen.contains key then return ← d.compare rest seen
  let seen := seen.insert key
  match key with
  | .levels l r =>
    let a := (← Work.parse (get d.left.levels l)).cell
    let b := (← Work.parse (get d.right.levels r)).cell
    -- Both sides first: an unbound parameter on either is a refusal, whatever the other side is.
    let i ← parameterAt d.left d.leftParams a
    let j ← parameterAt d.right d.rightParams b
    match a, b with
    | .zero, .zero => d.compare rest seen
    | .param _, .param _ => if i == j then d.compare rest seen else return false
    | .succ x, .succ y => d.compare (.levels x y :: rest) seen
    | .max a b, .max x y | .imax a b, .imax x y => d.compare (.levels a x :: .levels b y :: rest) seen
    | _, _ => return false
  | .terms l r =>
    let a := (← Work.parse (get d.left.terms l)).cell
    let b := (← Work.parse (get d.right.terms r)).cell
    match a, b with
    | .var i, .var j => if i == j then d.compare rest seen else return false
    | .lit v, .lit w => if v == w then d.compare rest seen else return false
    | .sort x, .sort y => d.compare (.levels x y :: rest) seen
    | .const n us, .const m vs =>
      if h : us.size = vs.size then
        unless ← d.namesEqual n m do return false
        let next ← Work.forRange us.size rest fun i pending => do
          Work.spend
          return .yield (.levels us[i] vs[i.cast h] :: pending)
        d.compare next seen
      else return false
    | .app f a, .app g b => d.compare (.terms f g :: .terms a b :: rest) seen
    | .proj n i a, .proj m j b =>
      if i == j && (← d.namesEqual n m) then d.compare (.terms a b :: rest) seen else return false
    | .bind k _ _ a b, .bind j _ _ x y =>
      if k == j then d.compare (.terms a x :: .terms b y :: rest) seen else return false
    | .letE _ n a v b, .letE _ m x w y =>
      if n == m then d.compare (.terms a x :: .terms v w :: .terms b y :: rest) seen else return false
    | _, _ => return false

def Arena.sameTheoremBody (a b : Arena .declarations) (name : Lean.Name) : Work Bool := do
  Work.spend
  let some left := a.decls[name]? | refuse "missing left theorem"
  let some right := b.decls[name]? | refuse "missing right theorem"
  unless left.kind == .thm && right.kind == .thm do refuse "expected theorem bodies"
  unless left.params.size == right.params.size do return false
  let some l := left.value | refuse "missing left theorem body"
  let some r := right.value | refuse "missing right theorem body"
  Sides.compare ⟨a,b,left.params,right.params⟩ [.terms l r] {}

/-- How two records are compared. `exact`: every field, values included. `openProof`: the
reference's proof is open, so a theorem may stand for a theorem or an unsafe-free axiom of the
reference, with its value not compared. `openProofHole`: as `openProof`, and the hole may be
carried forward as the same axiom. -/
inductive RecordMode where | exact | openProof | openProofHole
  deriving BEq

/-- A regular unfolding height orders reduction. Its kind is compared, its height is not. -/
private def RecordKind.compared : RecordKind → RecordKind
  | .definition (.regular _) safety all => .definition (.regular 0) safety all
  | kind => kind

/-- Compare one record of each arena field by field under the positional bijection of their
universe parameters. Every term is compared on the arena in one worklist, memoized by pair of
cells, so a shared subterm is compared once. -/
def Arena.sameRecord (a b : Arena .declarations) (name : Lean.Name) (mode : RecordMode) : Work Bool := do
  Work.spend
  let some left := a.decls[name]? | refuse s!"missing left record {name}"
  let some right := b.decls[name]? | refuse s!"missing right record {name}"
  unless left.params.size == right.params.size do return false
  let sides : Sides := ⟨a, b, left.params, right.params⟩
  let types := [Pair.terms left.type right.type]
  match mode, left.view.kind, right.view.kind with
  | .openProof, .postulate false, .theorem all | .openProofHole, .postulate false, .theorem all =>
    if all == #[name] then sides.compare types {} else return false
  | .openProof, .theorem x, .theorem y | .openProofHole, .theorem x, .theorem y =>
    if x == y then sides.compare types {} else return false
  | .openProof, .postulate _, .postulate _ => return false
  | .openProofHole, .postulate true, .postulate _ => return false
  | _, l, r =>
    unless l.compared == r.compared do return false
    let values := match left.value, right.value with
      | some x, some y => [Pair.terms x y]
      | _, _ => []
    unless left.rules.size == right.rules.size do return false
    let rules := (left.rules.zip right.rules).toList.map fun (x, y) => Pair.terms x y
    Work.spend rules.length
    sides.compare (types ++ values ++ rules) {}

private def Arena.collect (a : Arena k) (roots : List Nat) : Work (Array Lean.Name) := do
  let (_, names) ← a.foldGlobals roots (({} : Std.HashSet Lean.Name), #[]) fun (found, names) n _ => do
    let name ← a.nameAt n
    if found.contains name then return (found, names)
    return (found.insert name, names.push name)
  return names

/-- Which terms of a record a reference query reads. -/
inductive RecordPart where | whole | signature | value

/-- The globals that a record refers to, projection owners included, distinct, in first-visit
order. Each cell is visited once per call. `whole` reads the type, the value and every recursor
rule; `value` reads the value alone. -/
def Arena.references (a : Arena k) (name : Lean.Name) (part : RecordPart := .whole) :
    Work (Array Lean.Name) := do
  Work.spend
  let some d := a.decls[name]? | refuse s!"unknown declaration {name}"
  let roots := match part with
    | .signature => [d.type]
    | .whole => d.type :: d.value.toList ++ d.rules.toList
    | .value => d.value.toList
  a.collect roots

/-- Every global named by any expression cell of the stream, used by a record or not. -/
def Arena.cellReferences (a : Arena k) : Work (Array Lean.Name) :=
  a.collect (List.range a.terms.size)

end ArtaEngine.Core
