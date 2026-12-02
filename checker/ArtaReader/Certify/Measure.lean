import Lean
import ArtaReader.Certify.Extract

/-!
# Measuring the checker's tree walks on the extraction's leaves

`arta extract --measure FILE`: for each ArtaReader proof's
skeleton, each leaf, the justification term the checker asks `uses` of, measured three ways:
- its size as a tree, the objects it has as extracted, and the objects once hash-consed
  (`ShareCommon.shareCommon'`);
- the time of the semantics' fast paths (`ArtaSemantics.Shared`) on the hash-consed leaf: its
  distinct references, `uses` of a reference it makes and of one it does not, and `==` against a
  copy hash-consed apart, which shares no object with it;
- for a leaf of at most `referenceBound` nodes as a tree, the time of the reference definitions,
  `Term.refs` and `reach` over it, which walk the tree.

Nothing here decides anything: it reports what the fast paths cost, and checks that each agrees
with its reference definition where that one is run.
-/

namespace Arta.Certify.Measure

open Lean hiding Term
open ArtaSemantics

/-- The size of `t` as a tree and the number of distinct objects in it, each object visited once.
Each case gives its value with `pure`, never `return`, which would leave `go` before the value is
remembered and walk the tree. -/
unsafe def sizes (t : Term) : Nat × Nat :=
  let rec go (t : Term) : StateM (Std.HashMap USize Nat) Nat := do
    let p := ptrAddrUnsafe t
    if let some n := (← get)[p]? then return n
    let n ← match t with
      | .app f a => pure ((← go f) + (← go a) + 1)
      | .lam _ x b | .pi _ x b => pure ((← go x) + (← go b) + 1)
      | .letE _ x v b => pure ((← go x) + (← go v) + (← go b) + 1)
      | .proj _ _ e => pure ((← go e) + 1)
      | _ => pure 1
    modify (·.insert p n)
    return n
  let (n, seen) := (go t).run {}
  (n, seen.size)

/-- `t` rebuilt object by object, with its sharing: equal to `t`, and sharing no object with it. -/
unsafe def copyShared (t : Term) : Term :=
  let rec go (t : Term) : StateM (Std.HashMap USize Term) Term := do
    let p := ptrAddrUnsafe t
    if let some c := (← get)[p]? then return c
    let c ← match t with
      | .app f a => pure (.app (← go f) (← go a))
      | .lam n x b => pure (.lam n (← go x) (← go b))
      | .pi n x b => pure (.pi n (← go x) (← go b))
      | .letE n x v b => pure (.letE n (← go x) (← go v) (← go b))
      | .proj s i e => pure (.proj s i (← go e))
      | .ref r => pure (.ref r)
      | .bvar i => pure (.bvar (i + 0))
      | .natLit n => pure (.natLit (n + 0))
      | .strLit s => pure (.strLit (s ++ ""))
      | .sort => pure .sort
    modify (·.insert p c)
    return c
  ((go t).run {}).1

/-- A leaf of at most this many nodes as a tree is also walked by the reference definitions. -/
def referenceBound : Nat := 2000000

/-- One leaf's measurement. -/
structure Leaf where
  tree : Nat
  objects : Nat
  shared : Nat
  /-- Milliseconds: hash-consing; the distinct references; two `uses`; `==` across copies. -/
  shareMs : Nat
  refsMs : Nat
  usesMs : Nat
  beqMs : Nat
  /-- Milliseconds of the reference definitions, if run. -/
  referenceMs? : Option Nat
  /-- Whether the fast paths agreed with the references, if run, and `==` with the copy held. -/
  agrees : Bool

/-- Run `k`, and how long it took, in milliseconds. -/
def timed {α : Type} (k : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure k
  return (a, ((← IO.monoNanosNow) - t0) / 1000000)

/-- Measure one leaf. -/
unsafe def measureLeaf (t : Term) : IO Leaf := do
  let (tree, objects) := sizes t
  let (s, shareMs) ← timed fun _ => ShareCommon.shareCommon' t
  let (_, shared) := sizes s
  let (refs, refsMs) ← timed fun _ => s.refsDistinct
  let absent : Ref := .const `Arta.Certify.Measure.absent
  let present : Ref := refs.headD absent
  let (used, usesMs) ← timed fun _ => (uses [] s present, uses [] s absent)
  let c := copyShared s
  let (same, beqMs) ← timed fun _ => s == c && decide (s = c)
  let mut agrees := same && (refs.isEmpty || used.1) && !used.2
  let mut referenceMs? := none
  if tree ≤ referenceBound then
    let ((reference, used'), ms) ← timed fun _ =>
      (t.refs.eraseDups, ((reach [] 0 t.refs).contains present, (reach [] 0 t.refs).contains absent))
    referenceMs? := some ms
    agrees := agrees && reference == refs && used' == used
  return { tree, objects, shared, shareMs, refsMs, usesMs, beqMs, referenceMs?, agrees }

/-- The leaves an extraction read, in the order it read them. -/
def leavesOf (reads : Array Read) : Array Term :=
  reads.filterMap fun r => match r.node.skeleton with
    | .leaf t => some t
    | _ => none

/-- Measure each leaf of the extraction of `value`, a proof of `type`; none if it does not extract. -/
unsafe def measure (type value : Expr) : MetaM (Option (Array Leaf)) := do
  let (_, _, reads, _) ← try extract type value catch _ => return none
  some <$> (leavesOf reads).mapM fun t => (measureLeaf t : IO Leaf)

/-- One theorem's line: its leaves' totals and the largest leaf's figures. -/
def report (name : Name) (leaves : Array Leaf) : String :=
  let sum (f : Leaf → Nat) := leaves.foldl (· + f ·) 0
  let largest := leaves.foldl (fun (a : Option Leaf) l =>
    match a with | some b => if l.tree > b.tree then some l else some b | none => some l) none
  let big := match largest with
    | some l => s!"largest leaf {l.tree} as a tree, {l.objects} objects, {l.shared} shared; \
        share {l.shareMs} ms, refs {l.refsMs} ms, uses {l.usesMs} ms, == {l.beqMs} ms, \
        reference {(l.referenceMs?.map toString).getD "not run"} ms"
    | none => "no leaf"
  s!"  {name}: {leaves.size} leaves, {sum (·.tree)} nodes as trees, {sum (·.objects)} objects, \
    {sum (·.shared)} shared; fast paths {sum (·.refsMs) + sum (·.usesMs) + sum (·.beqMs)} ms, \
    sharing {sum (·.shareMs)} ms, references {sum (·.referenceMs?.getD 0)} ms over \
    {(leaves.filter (·.referenceMs?.isSome)).size} leaves; \
    {if leaves.all (·.agrees) then "all agree" else "DISAGREE"}; {big}"

end Arta.Certify.Measure
