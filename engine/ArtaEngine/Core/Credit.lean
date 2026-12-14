module
public import ArtaEngine.Core.Term

/-!
# Citation credit evaluator

This file checks whether a closer witness actually uses every local fact and global constant the
author cited (`Tm.missingCredit`). It evaluates the witness in a semantic domain (normalization by
evaluation) that tracks a bitmask of required citations as terms reduce.

## Design decisions

**Abstract normalization by evaluation (NbE).** Rather than normalizing syntax with repeated
substitutions, `eval` maps each `Tm` into a `Value`, either a delayed `.closure` or a `.neutral`
application storing its arguments in reverse order and a `Nat` bitmask of required citations seen
so far. Evaluating a specialized auxiliary once and storing its `Value` lets every call share the
evaluated result.

**Two credit regimes (`CreditMode`).** Fixed brackets (`.brackets`) evaluate β, in-term ζ (`.letE`
nodes inside terms), and auxiliary calls only, leaving definitions, projections, recursors, and
claim-context `let` bindings (opened by `openContext`) opaque. Evident inspection (`.evident h ks`)
enables contraction (`δ`, constructor projection, `ι`-recursor reduction, and unfolding of
claim-context `let` bindings): every cited local must occur free in `leaf`, every cited global must
survive contraction, and the inspected hypothesis `h` must still survive in a fresh pass that marks
only `h`.

**Type-former arguments carry no credit.** `applyValue` consults `g.header.formers[arity]` and
zeroes out credit from arguments at type-forming positions, so mentioning a fact only inside a
type index does not credit it.

**Metering notes.** `Tm.missingCredit` computes `s.length` and constructs its bitmask tables
before or outside node-by-node fuel charges, and `Nat` bitmask operations (`1 <<< j`, `|||`) pay
a flat step regardless of the number of required citations.

## The parts of this file

1. Public inputs: `CreditMode` and `CreditAux`.
2. Semantic domain and evaluator: `Value`, `Env`, `eval`, `applyValue`, `readBits` and
   `openContext`.
3. Top-level entry point: `Tm.missingCredit`.

## Lean notation used here

- `mutual … end` declares mutually recursive types or functions that refer to each other.
-/
public section
namespace ArtaEngine.Core
open Lean (Name NameMap)

/-- Whether to check fixed bracket citations (no δ/ι/projection contraction) or an `evident`
inspection of local `fact` alongside `chosen` locals (with contraction enabled). -/
inductive CreditMode where
  | brackets (facts : Array Nat)
  | evident (fact : Nat) (chosen : Array Nat)

/-- One reachable auxiliary at an actual universe vector, in dependency order. -/
structure CreditAux (I : Frozen) (u : Nat) where
  ordinal : Nat
  levels : Array (Level u)
  value : Tm I u []

/-! ## Semantic domain and evaluator

`eval` and `applyValue` reduce a term to a `Value` carrying the bitwise OR of required citation
bits. For example, evaluating `(fun x => f x) h` binds `x` to `h`'s neutral value in the closure's
`Env`, so `h`'s bit survives in `f h` unless `x` is discarded or passed to a type-former slot. -/

namespace Credit
variable {I : Frozen} {u : Nat}

private inductive Head (I : Frozen) (u : Nat) where
  | global (g : Global I) (levels : Vector (Level u) g.header.arity)
  | stuck

mutual
  private inductive Value (I : Frozen) (u : Nat) where
    | neutral (head : Head I u) (revArgs : List (Value I u)) (arity bits : Nat)
    | closure {s : Scope} {id : BinderId} (env : Env I u s) (body : Tm I u (id :: s))
  private inductive Env (I : Frozen) (u : Nat) : Scope → Type where
    | nil : Env I u []
    | cons {s : Scope} {id : BinderId} (v : Value I u) (rest : Env I u s) : Env I u (id :: s)
end

private def opaqueValue (bits := 0) : Value I u := .neutral .stuck [] 0 bits

private def lookup {x : BinderId} : {s : Scope} → Env I u s → At x s → Work (Value I u)
  | _, .cons v _, .here => do Work.spend; return v
  | _, .cons _ tail, .there i => do Work.spend; lookup tail i

private structure Traversal (I : Frozen) (u : Nat) where
  contract : Bool
  reductions : Reduction I u []
  globals : NameMap Nat

private structure BindingValue (I : Frozen) (u : Nat) where
  aux : CreditAux I u
  value : Value I u

private def auxiliary (values : Array (BindingValue I u)) (ordinal : Nat)
    (levels : Array (Level u)) : Work (Value I u) := do
  for b in values do
    Work.spend
    if ordinal != b.aux.ordinal || levels.size != b.aux.levels.size then continue
    let mut same := true
    for (l, r) in levels.zip b.aux.levels do
      unless ← l.same r do same := false; break
    if same then return b.value
  Work.engineFault s!"auxiliary {ordinal} has no earlier specialization at these levels"

mutual
  private partial def eval (tr : Traversal I u) (values : Array (BindingValue I u))
      {s : Scope} (env : Env I u s) (term : Tm I u s) : Work (Value I u) := do
    match ← term.view with
    | .var i => lookup env i
    | .sort _ | .lit _ | .bind .pi .. => return opaqueValue
    | .bind .lam _ _ _ body => return .closure env body
    | .letE _ _ _ _ value body => eval tr values (.cons (← eval tr values env value) env) body
    | .const g us =>
      if let .auxiliary j := g.header.kind then return ← auxiliary values j us.toArray
      let bits := (tr.globals.find? g.header.name).getD 0
      -- Do not unfold a required global (`bits != 0`), so its citation bit stays visible.
      if tr.contract && bits == 0 then
        if let some body ← Work.ofEngine (tr.reductions.definition g us) then return ← eval tr values .nil body
      return .neutral (.global g us) [] 0 bits
    | .app f a => applyValue tr values (← eval tr values env f) (eval tr values env a)
    | .proj g field base =>
      let v ← eval tr values env base
      if tr.contract then
        if let .neutral (.global ctor _) args arity _ := v then
          if let some c := ctor.header.constructor then
            if c.owner == g.header.name && arity == c.parameters + c.fields && field.val < c.fields then
              -- `args` is newest-first, so field `field.val` is at `c.fields - 1 - field.val`.
              let offset := c.fields - 1 - field.val
              Work.spend (offset + 1)
              if let some x := args[offset]? then return x
      return opaqueValue (← readBits tr values v)

  private partial def applyValue (tr : Traversal I u) (values : Array (BindingValue I u))
      (f : Value I u) (argument : Work (Value I u)) : Work (Value I u) := do
    Work.spend
    match f with
    | .closure env body => eval tr values (.cons (← argument) env) body
    | .neutral head args arity bits =>
      let former := match head with
        | .global g _ => g.header.formers[arity]?.getD false
        | .stuck => false
      -- Fixed brackets neither project fields nor contract recursors. A former's
      -- argument contributes no credit and cannot be consulted by a later application.
      let a ← if former && !tr.contract then pure opaqueValue else argument
      if tr.contract then
        if let .global recursor us := head then
          if let some r := recursor.header.recursor then
            let before := r.params + r.motives + r.minors
            if arity == before + r.indices then
              if let .neutral (.global ctor _) fields count _ := a then
                Work.spend r.rules.size
                if let some j := r.rules.findIdx? (·.1 == ctor.header.name) then
                  if let some (_, n) := r.rules[j]? then
                    if count == r.params + n then
                      if let some rhs ← Work.ofEngine (tr.reductions.rule recursor us j) then
                        let v ← eval tr values .nil rhs
                        Work.spend (arity + count)
                        let xs := args.reverse.take before ++ fields.reverse.drop r.params
                        return ← xs.foldlM (fun f x => applyValue tr values f (pure x)) v
      let argBits ← if former then pure 0 else readBits tr values a
      return .neutral head (a :: args) (arity + 1) (bits ||| argBits)

  private partial def readBits (tr : Traversal I u) (values : Array (BindingValue I u))
      (v : Value I u) : Work Nat := do
    Work.spend
    match v with
    | .neutral _ _ _ bits => return bits
    | .closure env body => readBits tr values (← eval tr values (.cons opaqueValue env) body)
end

/-! ## Top-level credit check

`openContext` builds the initial `Env` from the claim's outer binders (unfolding local `let`s only
when `tr.contract` is true), and `Tm.missingCredit` runs the required pass or passes. -/

/-- The presented telescope and the independently decoded leaf use the same positions.
Rebuilding just the environment spine preserves its shared values. -/
private def forScope : {p : Scope} → Env I u p → (s : Scope) → Work (Env I u s)
  | _, .nil, [] => do Work.spend; return .nil
  | _, .cons v tail, _ :: rest => do Work.spend; return .cons v (← forScope tail rest)
  | _, _, _ => Work.engineFault "credit telescope and leaf have different lengths"

/-- Read the trusted claim's first n binders. Each local definition contributes its value
under inspection and its local bit for fixed brackets. -/
private def openContext {s : Scope} (tr : Traversal I u) (values : Array (BindingValue I u))
    (bits : Array Nat) (leaf : Tm I u s) : Nat → Nat → {p : Scope} →
    Env I u p → Tm I u p → Work Nat
  | 0, _, _, env, _ => do readBits tr values (← eval tr values (← forScope env s) leaf)
  | n+1, i, _, env, t => do
    let localValue := opaqueValue (bits[i]?.getD 0)
    match ← t.view with
    | .bind .pi _ _ _ body => openContext tr values bits leaf n (i+1) (.cons localValue env) body
    | .letE _ _ _ _ v body =>
      let v ← if tr.contract then eval tr values env v else pure localValue
      openContext tr values bits leaf n (i+1) (.cons v env) body
    | _ => Work.engineFault "the presented claim is missing a context binder"

private def normalized {s : Scope} (tr : Traversal I u) (aux : Array (CreditAux I u))
    (locals : Array Nat) (claim : Tm I u []) (leaf : Tm I u s) : Work Nat := do
  let mut values := #[]
  for a in aux do
    let v ← eval tr values .nil a.value
    values := values.push ⟨a, v⟩
  openContext tr values locals leaf locals.size 0 .nil claim

end Credit

/-- Return the missing occurrences. Local positions are in introduction order. For inspection
K must occur free in the leaf, and h must still occur after normalization. The h-only pass
evaluates the auxiliaries afresh because their cached bits belong to a particular assignment. -/
def Tm.missingCredit {I : Frozen} {u : Nat} {s : Scope} (claim : Tm I u []) (leaf : Tm I u s)
    (mode : CreditMode) (globals : Array (Global I)) (aux : Array (CreditAux I u))
    (defs : Reduction I u []) : Work (Array (Nat ⊕ Name)) := do
  let n := s.length
  let (facts, inspect) := match mode with
    | .brackets ks => (ks, none)
    | .evident h ks => (#[h] ++ ks, some h)
  Work.spend (n + facts.size + globals.size + 1)
  let fixed := if inspect.isSome then #[] else facts
  let mut positions := Array.replicate n 0
  for (i, j) in facts.zipIdx do
    unless i < n do Work.engineFault "required fact outside the context"
    if inspect.isNone then positions := positions.modify i (· ||| (1 <<< j))
  let mut names : NameMap Nat := {}
  for (g, j) in globals.zipIdx do
    let name := g.header.name
    names := names.insert name ((names.find? name).getD 0 ||| (1 <<< (fixed.size + j)))
  let required : Array (Nat ⊕ Name) := fixed.map Sum.inl ++ globals.map (fun g => .inr g.header.name)
  let mut missing := #[]
  unless required.isEmpty do
    let used ← Credit.normalized ⟨inspect.isSome, defs, names⟩ aux positions claim leaf
    missing := required.zipIdx.filterMap fun (r, j) => if used.testBit j then none else some r
  if let some h := inspect then
    let raw := (← leaf.references).locals
    Work.spend raw.size
    let used : Std.HashSet Nat := .ofList raw.toList
    -- Convert introduction-order index `i` to de Bruijn offset `n - 1 - i`.
    for i in facts do
      unless used.contains (n - 1 - i) do missing := missing.push (.inl i)
    let normalized ← Credit.normalized ⟨true, defs, {}⟩ aux (positions.set! h 1) claim leaf
    -- Avoid reporting `h` twice when it was already absent from `leaf.references`.
    if !normalized.testBit 0 && used.contains (n - 1 - h) then missing := missing.push (.inl h)
  return missing

end ArtaEngine.Core
