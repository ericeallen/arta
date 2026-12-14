import ArtaReader.World
import Lean.Environment

/-! Property tests of the reader's charged erasure and its one charged comparison of erasures (census
C; invariants I1, I2, I4 and I5). Over seeded generated pairs of scoped terms, in contexts of 0 to 3
free variables:

- I1: each reading agrees with the native comparison of the two erasures. `sameErasure` is
  `Expr.equal` on the erasures at 0; `sameInterface` is the comparison Term.lean made before census C,
  copied below, and also `Term`'s live `==`; `erasureLt` is `Expr.lt` on the wire erasures, and two
  terms neither of which is less are `==` there.
- I2: a comparison spends at most min(|a|, |b|) + 1 steps and exactly |a| on terms it finds equal,
  where |t| counts term and level nodes.
- I4: an erasure, at 0, at the context's length and with some written operands replaced, is the
  erasure before census C, copied below, and spends exactly one step per node it visits: every node
  but those below a written application that the replacement maps.
- I5: the equality readings at 0 agree with the native comparisons of the wire erasures, so a call site
  that compared `toWireExpr`s may compare the terms.
- I6: `sameType` is the old `sameInterface` with each pair of levels, at a sort and in a constant's
  levels, decided by Lean's kernel (`Kernel.isDefEq` on the two sorts), directly or after `betaTypes`,
  on pairs without level metavariables, which no request or export carries.
- I7: `levelEquiv` is the kernel's decision, on generated level pairs half of which are respelled by
  an identity, and on a fixed table of witnesses, one at least for each rule of the transcription that
  can change a verdict.
- I8: on pairs that `sameInterface` finds equal, `sameType` spends exactly what it spends.
- I9: every universe recovered for a Type argument reconstructs the typed sort in the kernel.

The pairs are equal ones, rebuilt separately so that they share no node; pairs that differ by one
mutation of a field (a constructor, a binder's name, information, visibility or role, `letE`'s
nondependence, a projection's name or index, a literal, a level at any position, a variable's index, a
written operand's identity); and unrelated pairs. Levels are built with sharing, and names include
`Name.anonymous`, numeral roots and `Level.mvar`, so every constructor a toolchain could change is
read. Run with `lean --run` (smoke.py does). -/

open Lean ArtaReader

namespace ErasureCompare

/-- Term.lean's `sameInterface` before census C, verbatim. -/
def oldSameInterface : Expr → Expr → Bool
  | .forallE _ a b i, .forallE _ c d j | .lam _ a b i, .lam _ c d j =>
    i == j && oldSameInterface a c && oldSameInterface b d
  | .letE _ t v b n, .letE _ u w c m =>
    n == m && oldSameInterface t u && oldSameInterface v w && oldSameInterface b c
  | .app f a, .app g b => oldSameInterface f g && oldSameInterface a b
  | .proj n i a, .proj m j b => n == m && i == j && oldSameInterface a b
  | a, b => a.equal b

def levelSize : Level → Nat
  | .succ u => 1 + levelSize u
  | .max u v | .imax u v => 1 + levelSize u + levelSize v
  | _ => 1

/-- Term and level nodes: what a comparison of `t` with an equal term visits. -/
def size : Term Γ → Nat
  | .var _ | .lit _ => 1
  | .const _ us => 1 + (us.map levelSize).sum
  | .sort u => 1 + levelSize u
  | .app f a _ => 1 + size f + size a
  | .forallE _ t e _ | .lam _ t e _ => 1 + size t + size e
  | .letE _ t v e _ => 1 + size t + size v + size e
  | .proj _ _ e => 1 + size e

/-- Scoped.lean's `eraseWith` before census C, verbatim but for its name: the erasure the charged one
must agree with. -/
def _root_.ArtaReader.Term.oldEraseWith (n : Nat) (replace : Option (Written Nat → Option Expr)) : Term Γ → Expr
  | .var i =>
    match replace.bind (· (.ref i.rev.val)) with
    | some value => value
    | none => if i.rev.val < n then .fvar ⟨.num .anonymous i.rev.val⟩ else .bvar i.val
  | .const name us => .const name us
  | .sort u => .sort u
  | .lit v => .lit v
  | .app f a s =>
    match replace.bind (fun lookup => s.bind (lookup ∘ Written.scopedKey)) with
    | some param => param
    | none => .app (f.oldEraseWith n replace) (a.oldEraseWith n replace)
  | .forallE b t e bi => .forallE b.name (t.oldEraseWith n replace) (e.oldEraseWith n replace) bi
  | .lam b t e bi => .lam b.name (t.oldEraseWith n replace) (e.oldEraseWith n replace) bi
  | .letE b t v e d => .letE b.name (t.oldEraseWith n replace) (v.oldEraseWith n replace) (e.oldEraseWith n replace) d
  | .proj name i e => .proj name i (e.oldEraseWith n replace)

/-- The term nodes an erasure visits: all of them, except below a replaced written application. -/
def visited (replace : Option (Written Nat → Option Expr)) : Term Γ → Nat
  | .var _ | .const .. | .sort _ | .lit _ => 1
  | .app f a s =>
    if (replace.bind fun lookup => s.bind (lookup ∘ Written.scopedKey)).isSome then 1
    else 1 + visited replace f + visited replace a
  | .forallE _ t e _ | .lam _ t e _ => 1 + visited replace t + visited replace e
  | .letE _ t v e _ => 1 + visited replace t + visited replace v + visited replace e
  | .proj _ _ e => 1 + visited replace e

/-- A replacement of some written operands, as registered mode's captures use one: the oldest
variable, the atom `a` and the numeral 1, each by a constant. -/
def replacement : Written Nat → Option Expr
  | .ref 0 => some (.const `R₀ [])
  | .atom `a => some (.const `A' [])
  | .numeral 1 => some (.const `One' [])
  | _ => none

/-! ## The generator: a linear congruential stream, so every run draws the same pairs. -/

structure Gen where
  state : UInt64

def Gen.next (g : Gen) : Nat × Gen :=
  let s := g.state * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

abbrev G := StateM Gen

def pick (n : Nat) : G Nat := modifyGet fun g => let (x, g') := g.next; (x % n, g')

def names : Array Name := #[`a, `b, `a.z, `z, `a.b.c, .num `x 1, .str `x "a", .num `x 10,
  .num (.num `x 1) 2, `Nat, `Int, .anonymous, .num .anonymous 0, .num .anonymous 3, .str .anonymous "β"]

def binderInfos : Array BinderInfo := #[.default, .implicit, .strictImplicit, .instImplicit]

def roles : Array BinderRole := #[.data, .proofLocal, .fact]

def name : G Name := return names[← pick names.size]!

/-- A level of depth at most `d`; a `max` or `imax` sometimes shares its two parts. -/
partial def level (d : Nat) : G Level := do
  match ← pick (if d == 0 then 3 else 7) with
  | 0 => return .zero
  | 1 => return .param (← name)
  | 2 => return .mvar ⟨← name⟩
  | 3 => return .succ (← level (d - 1))
  | 4 => let l ← level (d - 1); return .max l l
  | 5 => return .max (← level (d - 1)) (← level (d - 1))
  | _ => return .imax (← level (d - 1)) (← level (d - 1))

def binder : G Binder := do
  return {name := ← name, visible := (← pick 2) == 0, role := roles[← pick 3]!}

def written (Γ : Binders) : G (Option (Written (Var Γ))) := do
  match ← pick 4 with
  | 0 => return none
  | 1 => return some (.atom (← name))
  | 2 => return some (.numeral (← pick 3))
  | _ =>
    let i ← pick (Γ.length + 1)
    if h : i < Γ.length then return some (.ref ⟨i, h⟩) else return some (.bound i)

partial def term (Γ : Binders) (d : Nat) : G (Term Γ) := do
  match ← pick (if d == 0 then 4 else 9) with
  | 0 =>
    let i ← pick (Γ.length + 1)
    if h : i < Γ.length then return .var ⟨i, h⟩ else return .sort (← level 2)
  | 1 => return .sort (← level 2)
  | 2 =>
    let n ← name
    return .const n (← (List.range (← pick 3)).mapM fun _ => level 2)
  | 3 =>
    if (← pick 2) == 0 then return .lit (.natVal (← pick 12))
    return .lit (.strVal #["a", "ab", "b", "", "β"][← pick 5]!)
  | 4 => return .app (← term Γ (d - 1)) (← term Γ (d - 1)) (← written Γ)
  | 5 =>
    let b ← binder
    return .lam b (← term Γ (d - 1)) (← term (b :: Γ) (d - 1)) binderInfos[← pick 4]!
  | 6 =>
    let b ← binder
    return .forallE b (← term Γ (d - 1)) (← term (b :: Γ) (d - 1)) binderInfos[← pick 4]!
  | 7 =>
    let b ← binder
    return .letE b (← term Γ (d - 1)) (← term Γ (d - 1)) (← term (b :: Γ) (d - 1)) ((← pick 2) == 0)
  | _ => return .proj (← name) (← pick 3) (← term Γ (d - 1))

/-- The same body under a binder of another name, visibility or role. -/
def rebind (b' : Binder) (body : Term (b :: Γ)) : Term (b' :: Γ) :=
  Term.rename (Γ := b :: Γ) (Δ := b' :: Γ) (fun p => ⟨p.val, p.isLt⟩) body

/-- `e` with one field changed, or one subterm replaced by a fresh one. -/
partial def mutate (Γ : Binders) (e : Term Γ) : G (Term Γ) := do
  if (← pick 6) == 0 then return ← term Γ 1
  match e with
  | .var i =>
    let j ← pick (Γ.length + 1)
    if h : j < Γ.length then return .var ⟨j, h⟩ else return .var i
  | .app f x w => match ← pick 3 with
    | 0 => return .app (← mutate Γ f) x w
    | 1 => return .app f (← mutate Γ x) w
    | _ => return .app f x (← written Γ)
  | .lam b t body bi => match ← pick 4 with
    | 0 => let b' ← binder; return .lam b' t (rebind b' body) bi
    | 1 => return .lam b t body binderInfos[← pick 4]!
    | 2 => return .lam b (← mutate Γ t) body bi
    | _ => return .lam b t (← mutate (b :: Γ) body) bi
  | .forallE b t body bi => match ← pick 4 with
    | 0 => let b' ← binder; return .forallE b' t (rebind b' body) bi
    | 1 => return .forallE b t body binderInfos[← pick 4]!
    | 2 => return .forallE b (← mutate Γ t) body bi
    | _ => return .forallE b t (← mutate (b :: Γ) body) bi
  | .letE b t v body d => match ← pick 5 with
    | 0 => return .letE b t v body (!d)
    | 1 => return .letE b (← mutate Γ t) v body d
    | 2 => return .letE b t (← mutate Γ v) body d
    | 3 => let b' ← binder; return .letE b' t v (rebind b' body) d
    | _ => return .letE b t v (← mutate (b :: Γ) body) d
  | .proj n i x => match ← pick 3 with
    | 0 => return .proj (← name) i x
    | 1 => return .proj n (← pick 3) x
    | _ => return .proj n i (← mutate Γ x)
  | .const n us =>
    if (← pick 2) == 0 then return .const (← name) us
    match us with
    | [] => return .const n [← level 2]
    | u :: rest => if (← pick 2) == 0 then return .const n ((← level 2) :: rest) else return .const n (u :: (← level 2) :: rest)
  | .sort _ => return .sort (← level 3)
  | .lit _ => term Γ 0

/-! ## Levels as the kernel compares them -/

/-- Whether Lean's kernel identifies `Sort a` with `Sort b`, or `none` when it gives no verdict
(interrupted, or out of time or memory). No check may read `none` as either answer. -/
def kernelLevels (env : Environment) (a b : Level) : Option Bool :=
  (Kernel.isDefEq env {} (.sort a) (.sort b)).toOption

/-- `x`, then `y` only if `x` is `some true`: `&&` for verdicts that may be missing, deciding at the first
pair that differs as `&&` does. -/
def andThen (x : Option Bool) (y : Unit → Option Bool) : Option Bool :=
  match x with
  | some true => y ()
  | decided => decided

/-- The old `sameInterface`, with levels compared by `levels`; `none` when `levels` gives no verdict on a
pair the comparison reaches. -/
def oldSameTypeWith (levels : Level → Level → Option Bool) : Expr → Expr → Option Bool
  | .forallE _ a b i, .forallE _ c d j | .lam _ a b i, .lam _ c d j =>
    andThen (some (i == j)) fun _ => andThen (oldSameTypeWith levels a c) fun _ => oldSameTypeWith levels b d
  | .letE _ t v b n, .letE _ u w c m =>
    andThen (some (n == m)) fun _ => andThen (oldSameTypeWith levels t u) fun _ =>
      andThen (oldSameTypeWith levels v w) fun _ => oldSameTypeWith levels b c
  | .app f a, .app g b => andThen (oldSameTypeWith levels f g) fun _ => oldSameTypeWith levels a b
  | .proj n i a, .proj m j b => andThen (some (n == m && i == j)) fun _ => oldSameTypeWith levels a b
  | .sort u, .sort v => levels u v
  | .const n us, .const m vs =>
    (us.zip vs).foldl (fun all (u, v) => andThen all fun _ => levels u v) (some (n == m && us.length == vs.length))
  | a, b => some (a.equal b)

/-- A level without metavariables, of depth at most `d`. -/
partial def kernelLevel (d : Nat) : G Level := do
  match ← pick (if d == 0 then 3 else 8) with
  | 0 => return .zero
  | 1 | 2 => return .param (← name)
  | 3 => return .succ (← kernelLevel (d - 1))
  | 4 => let l ← kernelLevel (d - 1); return .max l l
  | 5 | 6 => return .max (← kernelLevel (d - 1)) (← kernelLevel (d - 1))
  | _ => return .imax (← kernelLevel (d - 1)) (← kernelLevel (d - 1))

/-- `l` respelled by one identity of levels. The kernel's normal form sees some of these identities
and not others. -/
def respell (l : Level) : G Level := do
  match ← pick 6, l with
  | 1, .max a b => return .max b a
  | 2, .imax a (.succ b) => return .max a (.succ b)
  | 3, .succ (.max a b) => return .max (.succ a) (.succ b)
  | 4, a => return .max .zero a
  | 5, a => return .imax a a
  | _, a => return .max a a

/-- A pair of levels: unrelated; the second an identity's respelling of the first, or of an unrelated
level; or two spellings of one level in the shapes of examples 5 (`imax a (b+1)`, `max a (b+1)`) and 6
(`succ (imax a a)`, `max (succ (imax a a)) a`), on which Lean's `isEquiv` and the kernel part. -/
def levelPair : G (Level × Level) := do
  let a ← kernelLevel 4
  let b ← kernelLevel 4
  match ← pick 5 with
  | 0 => return (a, b)
  | 1 => return (a, ← respell a)
  | 2 => return (a, ← respell b)
  | 3 => return (.imax a (.succ b), .max a (.succ b))
  | _ => return (.succ (.imax a a), .max (.succ (.imax a a)) a)

/-- `e` with each level, at a sort and in a constant's levels, respelled by `respell`. -/
def respellLevels : Term Γ → G (Term Γ)
  | .sort l => return .sort (← respell l)
  | .const n us => return .const n (← us.mapM respell)
  | .app f x w => return .app (← respellLevels f) (← respellLevels x) w
  | .lam b t e bi => return .lam b (← respellLevels t) (← respellLevels e) bi
  | .forallE b t e bi => return .forallE b (← respellLevels t) (← respellLevels e) bi
  | .letE b t v e d => return .letE b (← respellLevels t) (← respellLevels v) (← respellLevels e) d
  | .proj n i x => return .proj n i (← respellLevels x)
  | e@(.var _) | e@(.lit _) => return e

private def lu : Level := .param `u
private def lv : Level := .param `v
private def lw : Level := .param `w
private def lvw : Level := .max lv lw

/-- Witnesses of the transcription's rules, with the kernel's verdicts. Each is the pair on which a
mutation of the named rule decides differently from the kernel (V030-SAMETYPE-LEVELS
evidence/MirrorMutants.lean and mutants-final.log). Four mutations cannot change a verdict, so no pair
can witness them: `mk_max`'s `l1 == l2` (its same-base rule returns the same level), `mk_max`'s zero on
the right (unreachable in `normalize`: subsumption drops a zero argument when another remains, and
`mk_imax` returns first when its right part is zero), the order `push_max_args` flattens in (sorted
next), and `is_equivalent`'s first disjunct (equal levels have equal normal forms; its part is cost, which
I8 pins). -/
def witnesses : List (String × Level × Level × Bool) := [
  ("two numerals: the deeper", .imax (Level.ofNat 1) (Level.ofNat 2), Level.ofNat 2, true),
  ("mk_max: zero on the left", .imax .zero (.succ lu), .succ lu, true),
  ("mk_max: the right holds the left", .imax lu (.max lu (.succ lv)), .max lu (.succ lv), true),
  ("mk_max: the left holds the right", .imax (.max lu (.succ lv)) (.succ lv), .max lu (.succ lv), true),
  ("mk_max: one base, more successors", .imax lu (.succ lu), .succ lu, true),
  ("mk_imax: a right part never zero", .imax lu (.succ lv), .max lu (.succ lv), true),
  ("an unsorted maximum (example 5)", .imax lv (.succ lu), .max lv (.succ lu), false),
  ("names root first", .imax lv (.succ (.succ (.param (.num `x 1)))), .max lv (.succ (.succ (.param (.num `x 1)))), true),
  ("mk_imax: zero on the right", .imax lu .zero, .zero, true),
  ("mk_imax: zero on the left", .imax .zero lu, lu, true),
  ("mk_imax: one on the left", .imax (Level.ofNat 1) lu, lu, true),
  ("mk_imax: equal parts", .imax lu lu, lu, true),
  ("a numeral subsumed", .max (Level.ofNat 1) (.succ lu), .succ lu, true),
  ("equal bases merged", .max lu (.max lv (.succ lu)), .max lv (.succ lu), true),
  ("kinds ordered", .imax lu (Level.ofNat 1), .max lu (Level.ofNat 1), false),
  ("imax parts left first", .imax (.imax lu lv) (.succ (.imax lv lu)), .max (.imax lu lv) (.succ (.imax lv lu)), true),
  ("offsets ordered", .max .zero (Level.ofNat 1), Level.ofNat 1, true),
  ("right nesting", .imax (.max lu lv) (.succ lw), .max (.max lu lv) (.succ lw), false),
  ("example 6", .succ (.imax lvw lvw), .max (.succ (.imax lvw lvw)) lvw, true),
  ("max u u against u", .max lu lu, lu, true),
  ("u against v", lu, lv, false),
  ("b before a.z", .imax (.param `b) (.succ (.param `a.z)), .max (.param `b) (.succ (.param `a.z)), false),
  ("a.z before b", .imax (.param `a.z) (.succ (.param `b)), .max (.param `a.z) (.succ (.param `b)), true)]

/-! ## The checks -/

/-- A comparison's answer at the default allowance and the steps it spent, or `none` if it ran out.
`sameErasure` is a `Search`, the other readings are `SearchWork`s, which lift. -/
def measured (w : Search Bool) : Option (Bool × Nat) :=
  match w.run.run Search.defaultFuel with
  | some (.ok same, left) => some (same, Search.defaultFuel - left)
  | _ => none

def answer (m : Option (Bool × Nat)) : Option Bool := m.map (·.1)

/-- I4 at `t`: each erasure is the old one's, and spends one step per node it visits. -/
def erasureChecks (t : Term Γ) : List (String × Bool) :=
  [("at 0", 0, none), ("at the context's length", Γ.length, none),
   ("with written operands replaced", Γ.length, some replacement)].map fun (label, n, replace) =>
    (s!"I4 erasure {label}", match (t.eraseWith n replace).run Search.defaultFuel with
      | some (x, left) => x.equal (t.oldEraseWith n replace) && Search.defaultFuel - left == visited replace t
      | none => false)

/-- The range rules' original unmetered relation, used only as a differential oracle. -/
def oldSameOperand : Term Γ → Term Γ → Bool
  | .app _ _ (some x), .app _ _ (some y) => x == y
  | .app f x none, .app g y none => oldSameOperand f g && oldSameOperand x y
  | a, b => a.sameSyntax b

/-- For interface-equal terms, application positions correspond in preorder. Keep a slot
even at an unwritten application so a key moved to another node changes the list. -/
def applicationKeys : Term Γ → List (Option (Written Nat))
  | .app f x w => w.map Written.scopedKey :: (applicationKeys f ++ applicationKeys x)
  | .lam _ t e _ | .forallE _ t e _ => applicationKeys t ++ applicationKeys e
  | .letE _ t v e _ => applicationKeys t ++ applicationKeys v ++ applicationKeys e
  | .proj _ _ e => applicationKeys e
  | .var _ | .const .. | .lit _ | .sort _ => []

/-- Each invariant's name and whether `a` and `b` keep it. -/
def checks (env : Environment) (a b : Term Γ) : List (String × Bool) :=
  [("operand comparison preserves written identity",
     (a.sameOperand b).run' Search.defaultFuel == some (oldSameOperand a b)),
   ("derivation identity preserves every scoped key and binder",
     (a.identicalWork b).run' Search.defaultFuel == some (a.identical b)),
   ("carrier offers merge exactly on interface and scoped keys",
     let merge := a == b && applicationKeys a == applicationKeys b
     ((offerCarriers #[a] #[b]).run' Search.defaultFuel).map Array.size == some (if merge then 1 else 2))] ++
  erasureChecks a ++ erasureChecks b ++
  match a.toWireExpr.evaluate, b.toWireExpr.evaluate, (a.erase 0).evaluate, (b.erase 0).evaluate with
  | .ok wa, .ok wb, .ok a0, .ok b0 =>
    let bound := min (size a) (size b) + 1
    let costs (m : Option (Bool × Nat)) := match m with
      | some (same, spent) => spent ≤ bound && (!same || spent == size a)
      | none => false
    let exact := measured (a.sameErasure b)
    let interface := measured (a.sameInterface b)
    let lt := measured (a.erasureLt b)
    let gt := measured (b.erasureLt a)
    [("I1 exact is Expr.equal at 0", answer exact == some (a0.equal b0)),
     ("I1 interface is the old sameInterface at 0", answer interface == some (oldSameInterface a0 b0)),
     ("I1 interface is Term's ==", answer interface == some (a == b)),
     ("I1 order is Expr.lt", answer lt == some (wa.lt wb) && answer gt == some (wb.lt wa)),
     ("I1 order's equivalence is Expr ==", (answer lt == some false && answer gt == some false) == (wa == wb)),
     ("I5 exact at 0 is Expr.equal of the wire erasures", answer exact == some (wa.equal wb)),
     ("I5 interface at 0 is the old sameInterface of the wire erasures", answer interface == some (oldSameInterface wa wb)),
     ("I2 exact cost", costs exact),
     ("I2 interface cost", costs interface),
     ("I2 order cost", match lt, gt with
       | some (_, x), some (_, y) => x ≤ bound && y ≤ bound && (!(wa == wb) || x == size a && y == size b)
       | _, _ => false)] ++
    (if a0.hasLevelMVar || b0.hasLevelMVar then [] else
      match (a.betaTypes.erase 0).evaluate, (b.betaTypes.erase 0).evaluate with
      | .ok ab, .ok bb =>
        let reference := oldSameTypeWith (kernelLevels env)
        let expected := match reference a0 b0 with
          | some false => reference ab bb
          | direct => direct
        [("I6 sameType is the old sameInterface with the kernel's levels",
          expected.isSome && answer (measured (liftM (a.sameType b))) == expected)]
      | _, _ => [("the β-contracted erasures complete on the default allowance", false)]) ++
    (if answer interface == some true then
      [("I8 sameType spends what sameInterface spends on interface-equal pairs",
        measured (liftM (a.sameType b)) == interface)]
    else [])
  | _, _, _, _ => [("the erasures complete on the default allowance", false)]

/-- A context of 0 to 3 free variables and a pair of terms in it: equal and separately built, one
mutation apart, or unrelated. -/
def pair : G (Σ Γ : Binders, Term Γ × Term Γ) := do
  let Γ ← (List.range (← pick 4)).mapM fun _ => binder
  let start ← get
  let a ← term Γ 4
  let b ← match ← pick 3 with
    | 0 => do set start; term Γ 4
    | 1 => mutate Γ a
    | _ => term Γ 4
  return ⟨Γ, a, b⟩

/-- A term and the same term with its levels respelled (`respellLevels`): the pairs on which `sameType`
and `sameInterface` part. -/
def respelledPair : G (Σ Γ : Binders, Term Γ × Term Γ) := do
  let Γ ← (List.range (← pick 4)).mapM fun _ => binder
  let a ← term Γ 4
  return ⟨Γ, a, ← respellLevels a⟩

/-! ## Examples kept from the plan and from earlier failures -/

def u : Binder := {name := `u}
def v : Binder := {name := `v}
def w : Binder := {name := `w}
def A : Term Γ := .const `A []
def P (x : Term Γ) : Term Γ := .app (.const `P []) x

/-- `a` precedes `b` in the order, and `b` does not precede `a`. -/
def precedes (a b : Term Γ) : Bool :=
  answer (measured (a.erasureLt b)) == some true && answer (measured (b.erasureLt a)) == some false

/-- Named examples: each label and whether it holds. -/
def examples : List (String × Bool) :=
  let forallX : Term [] := .forallE {name := `x} A (P (.var 0)) .default
  let forallY : Term [] := .forallE {name := `y} A (P (.var 0)) .default
  let letWith (nondep : Bool) (body : Term [v]) : Term [] := .letE v A A body nondep
  let lamWith (bi : BinderInfo) : Term [] := .lam v A (P (.var 0)) bi
  let maxUU : Term [] := .sort (.max (.param `u) (.param `u))
  let sortU : Term [] := .sort (.param `u)
  [-- Worked example 1: binder names are read only by the exact reading.
   ("∀ x : A, P x and ∀ y : A, P y share an interface, in 5 steps", measured (forallX.sameInterface forallY) == some (true, 5)),
   ("∀ x : A, P x and ∀ y : A, P y differ exactly", measured (forallX.sameErasure forallY) == some (false, 1)),
   -- Worked example 3: the nondependent letE is the greater, whatever its body.
   ("a dependent letE precedes a nondependent one", measured ((letWith false (P (.var 0))).erasureLt (letWith true A)) == some (true, 1)),
   ("a nondependent letE follows a dependent one", measured ((letWith true A).erasureLt (letWith false (P (.var 0)))) == some (false, 1)),
   -- Worked example 7: binder information decides the interface at the root; the order ignores it.
   ("binder information decides the interface at the root", measured ((lamWith .default).sameInterface (lamWith .implicit)) == some (false, 1)),
   ("binder information is outside the order", measured ((lamWith .default).erasureLt (lamWith .implicit)) == some (false, size (lamWith .default))),
   -- Sort (max u u) against Sort u: structurally unequal, the same type as the kernel reads them.
   ("Sort (max u u) and Sort u differ exactly", answer (measured (maxUU.sameErasure sortU)) == some false),
   ("Sort (max u u) and Sort u differ in interface", answer (measured (maxUU.sameInterface sortU)) == some false),
   ("Sort (max u u) and Sort u are the same type", answer (measured (liftM (maxUU.sameType sortU))) == some true),
   ("Sort u precedes Sort (max u u)", precedes sortU maxUU),
   -- A free variable follows every bound one, as an fvar follows a bvar.
   ("a bound variable precedes a free one", precedes (Term.lam w A (.var 0) .default : Term [v]) (.lam w A (.var 1) .default)),
   -- Shrunk from the one generated pair, of 20,000, that caught ordering bound variables by level: two
   -- bound variables are ordered by index, as Expr.lt orders bvars, with or without free variables.
   ("the inner of two bound variables precedes the outer",
     precedes (Term.lam v A (.lam w A (.var 0) .default) .default : Term []) (.lam v A (.lam w A (.var 1) .default) .default)),
   ("the inner of two bound variables precedes the outer, below a free variable",
     precedes (Term.lam v A (.lam w A (.var 0) .default) .default : Term [u]) (.lam v A (.lam w A (.var 1) .default) .default)),
   -- A term deeper than InputLimits.termDepth gives no answer, even with allowance left.
   ("a comparison deeper than termDepth gives no answer",
     let deep : Term [] := (List.range 1100).foldl (fun t _ => .app (.const `f []) t) A
     measured (deep.sameErasure deep) == none)]

end ErasureCompare

open ErasureCompare in
def main : IO UInt32 := do
  let env ← mkEmptyEnvironment
  let mut g : Gen := ⟨20261211⟩
  let mut failures : Std.HashMap String Nat := {}
  let mut equal := 0
  let rounds := 20000
  for _ in [:rounds] do
    let (⟨_, a, b⟩, g') := pair.run g
    g := g'
    let (a0, b0) := ((a.erase 0).evaluate, (b.erase 0).evaluate)
    if let (.ok x, .ok y) := (a0, b0) then
      if x.equal y then equal := equal + 1
    for (label, ok) in checks env a b do
      unless ok do
        if failures.getD label 0 < 2 then IO.eprintln s!"{label} fails: a = {a0.toOption}, b = {b0.toOption}"
        failures := failures.insert label (failures.getD label 0 + 1)
  for (label, ok) in examples do
    unless ok do
      IO.eprintln s!"{label}: fails"
      failures := failures.insert label 1
  -- The same checks where the readings part: a term against itself with its levels respelled.
  let mut checked := 0
  let mut throughLevels := 0
  for _ in [:rounds] do
    let (⟨_, a, b⟩, g') := respelledPair.run g
    g := g'
    let results := checks env a b
    if results.any (·.1.startsWith "I6") then
      checked := checked + 1
      if answer (measured (liftM (a.sameType b))) == some true && answer (measured (a.sameInterface b)) == some false then
        throughLevels := throughLevels + 1
    for (label, ok) in results do
      unless ok do
        if failures.getD label 0 < 2 then
          IO.eprintln s!"{label} fails on a respelled pair: a = {(a.erase 0).evaluate.toOption}, b = {(b.erase 0).evaluate.toOption}"
        failures := failures.insert label (failures.getD label 0 + 1)
  let mut separated := 0
  let mut identified := 0
  for _ in [:rounds] do
    let ((a, b), g') := levelPair.run g
    g := g'
    for l in [a, b] do
      let valid := match (Term.typeUniverse? l).run' Search.defaultFuel with
        | some (some p) => kernelLevels env l (.succ p) == some true
        | some none => !(l matches .succ _)
        | none => false
      unless valid do
        if failures.getD "I9" 0 < 2 then IO.eprintln s!"I9 fails to recover a compatible universe for {l}"
        failures := failures.insert "I9" (failures.getD "I9" 0 + 1)
    match kernelLevels env a b with
    | none =>
      if failures.getD "I7 kernel verdict" 0 < 2 then IO.eprintln s!"I7: the kernel gives no verdict on {a} against {b}"
      failures := failures.insert "I7 kernel verdict" (failures.getD "I7 kernel verdict" 0 + 1)
    | some kernel =>
      if kernel && !(a == b) then identified := identified + 1
      if a.isEquiv b != kernel then separated := separated + 1
      unless (Term.levelEquiv a b).run' Search.defaultFuel == some kernel do
        if failures.getD "I7" 0 < 2 then IO.eprintln s!"I7 fails: {a} against {b}: the kernel says {kernel}"
        failures := failures.insert "I7" (failures.getD "I7" 0 + 1)
  for (label, a, b, verdict) in witnesses do
    unless kernelLevels env a b == some verdict && (Term.levelEquiv a b).run' Search.defaultFuel == some verdict do
      IO.eprintln s!"I7 witness {label}: {a} against {b} fails"
      failures := failures.insert s!"I7 witness {label}" 1
  unless failures.isEmpty do
    IO.eprintln s!"failures: {failures.toList}"
    return 1
  IO.println s!"On {rounds} generated pairs ({equal} exactly equal), each erasure is the old one at one step a node visited, and the erasure comparisons agree with the natives there and on {examples.length} examples, within their step bounds."
  IO.println s!"On {rounds} pairs of a term and the term with its levels respelled the same holds, and on the {checked} without level metavariables ({throughLevels} the same type only through their levels) sameType is the old sameInterface with the kernel's levels."
  IO.println s!"On {rounds} generated level pairs ({identified} the kernel identifies though they are not Level.beq, {separated} on which Lean's isEquiv differs from the kernel) and {witnesses.length} rule witnesses, levelEquiv is the kernel's decision."
  IO.println s!"Every recovered Type universe on {2 * rounds} levels reconstructs its sort in the kernel."
  return 0
