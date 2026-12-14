module
public import ArtaEngine.Core.Arena
import all ArtaEngine.Core.Arena

/-!
# Arena-level record comparison and references

This file compares declarations and theorem bodies directly on `Arena` DAG cells without
expanding them into `Tm` trees, and collects the global references of a record or an entire
stream. The kernel comparator (`Kernel/Comparator.lean`) uses these operations to check challenge
and solution exports against one another and against the pinned foundation.

## Design decisions

**Memoized DAG worklist.** `Sides.compare` traverses two arenas with an explicit pending list and
a `HashSet` of visited `(left, right)` cell pairs (tagged `.terms` or `.levels`). Shared subterms
are checked at most once, keeping comparison proportional to the DAG rather than the expanded
tree.

**Positional universes, hint-free binders.** Universe parameters are matched by index in each
record's parameter list, so α-renaming universe names preserves equality. Binder names and
visibilities are ignored, while `let`'s `nondep` flag is compared. For definitions, `regular`
unfolding heights are normalized to `0` (`RecordKind.compared`).

**Open-proof modes.** `Arena.sameRecord` takes a `RecordMode`: `exact` requires matching kinds,
types, values and recursor rules; `openProof` lets a theorem on the right fill a safe axiom or
theorem on the left without comparing proof values; `openProofHole` additionally allows a safe
axiom to remain a safe axiom.

## The parts of this file

1. Memoized DAG comparison: `Sides.compare` and `Arena.sameTheoremBody`.
2. Declaration record matching: `RecordMode` and `Arena.sameRecord`.
3. Reference collection: `RecordPart`, `Arena.references` and `Arena.cellReferences`.
-/

public section
namespace ArtaEngine.Core
variable {k : StreamKind}

/-! ## Memoized DAG comparison

`Sides.compare` pairs expression or universe cells from two arenas and expands matching children
into a worklist, skipping any pair already recorded in `seen`. -/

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

/-- Compare the proof bodies of theorem `name` across two declaration arenas, modulo binder hints
and universe parameter renaming. Refuses if either side is missing or not a theorem. -/
def Arena.sameTheoremBody (a b : Arena .declarations) (name : Lean.Name) : Work Bool := do
  Work.spend
  let some left := a.decls[name]? | refuse "missing left theorem"
  let some right := b.decls[name]? | refuse "missing right theorem"
  unless left.kind == .thm && right.kind == .thm do refuse "expected theorem bodies"
  unless left.params.size == right.params.size do return false
  let some l := left.value | refuse "missing left theorem body"
  let some r := right.value | refuse "missing right theorem body"
  Sides.compare ⟨a,b,left.params,right.params⟩ [.terms l r] {}

/-! ## Declaration record matching

`Arena.sameRecord` compares declaration headers and roots under one of three `RecordMode` rules.
For example, in `openProof` mode, a left-hand safe axiom `P` matches a right-hand theorem `P`
when their types match and the theorem's `all` list is `#[P]`. -/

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
    -- Safe axioms in `openProofHole` fall through here and match another safe axiom of equal type.
    unless l.compared == r.compared do return false
    let values := match left.value, right.value with
      | some x, some y => [Pair.terms x y]
      | _, _ => []
    unless left.rules.size == right.rules.size do return false
    let rules := (left.rules.zip right.rules).toList.map fun (x, y) => Pair.terms x y
    Work.spend rules.length
    sides.compare (types ++ values ++ rules) {}

/-! ## Reference collection

These helpers wrap `Arena.foldGlobals` to collect distinct global names (including projection
owners) in first-visit order, visiting each expression cell at most once. -/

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

private def isLevelZero (a : Arena .declarations) (lIdx : Nat) : Work Bool := do
  Work.spend
  return (← Work.parse (get a.levels lIdx)).cell == .zero

private def isLevelOne (a : Arena .declarations) (lIdx : Nat) : Work Bool := do
  Work.spend
  let .succ z := (← Work.parse (get a.levels lIdx)).cell | return false
  isLevelZero a z

private def isPropSort (a : Arena .declarations) (tIdx : Nat) : Work Bool := do
  Work.spend
  let .sort lIdx := (← Work.parse (get a.terms tIdx)).cell | return false
  isLevelZero a lIdx

private def isConstLevelOne (a : Arena .declarations) (tIdx : Nat) (expected : Lean.Name) :
    Work Bool := do
  Work.spend
  let .const nIdx us := (← Work.parse (get a.terms tIdx)).cell | return false
  unless (← a.nameAt nIdx) == expected do return false
  let #[u] := us | return false
  isLevelOne a u

private def isConstWithOwnParams (a : Arena .declarations) (params : Array Lean.Name)
    (termIdx : Nat) (expectedConst : Lean.Name) : Work Bool := do
  Work.spend
  let .const nIdx us := (← Work.parse (get a.terms termIdx)).cell | return false
  unless (← a.nameAt nIdx) == expectedConst do return false
  if h : us.size = params.size then
    Work.forRange params.size true fun i ok => do
      if !ok then return .done false
      Work.spend
      let .param pIdx := (← Work.parse (get a.levels us[i.cast h.symm])).cell | return .done false
      if (← a.nameAt pIdx) == params[i] then return .yield true
      return .done false
  else return false

/-- Check that `agreeName` in `extended` is a singleton theorem of the exact hole-free form
`theorem agreeName.{us} : @Eq.{1} Prop T refName.{us} := @Eq.refl.{1} Prop T`,
where `T` matches `headName`'s type in `challenge` under positional universe parameters,
and `agreeName`, `headName`, and `refName` share the same universe parameter arity. -/
def Arena.isAgreementRecord (challenge extended : Arena .declarations)
    (agreeName refName headName : Lean.Name) : Work Bool := do
  Work.spend
  let some agree := extended.decls[agreeName]? | return false
  let some ref := extended.decls[refName]? | return false
  let some head := challenge.decls[headName]? | return false
  unless agree.view.kind == .theorem #[agreeName] do return false
  unless agree.params.size == head.params.size && ref.params.size == head.params.size do
    return false
  let some valIdx := agree.value | return false
  let .app fn1 rTerm := (← Work.parse (get extended.terms agree.type)).cell | return false
  let .app fn2 tLhs := (← Work.parse (get extended.terms fn1)).cell | return false
  let .app eqHead propTy := (← Work.parse (get extended.terms fn2)).cell | return false
  unless ← isConstLevelOne extended eqHead `Eq do return false
  unless ← isPropSort extended propTy do return false
  unless ← isConstWithOwnParams extended agree.params rTerm refName do return false
  let .app vfn1 tVal := (← Work.parse (get extended.terms valIdx)).cell | return false
  let .app reflHead propVal := (← Work.parse (get extended.terms vfn1)).cell | return false
  unless ← isConstLevelOne extended reflHead `Eq.refl do return false
  unless ← isPropSort extended propVal do return false
  let sides : Sides := ⟨challenge, extended, head.params, agree.params⟩
  sides.compare [.terms head.type tLhs, .terms head.type tVal] {}

end ArtaEngine.Core
