import ArtaEngine.InputLimits
import ArtaReader.Scoped

/-! `Term.sameErasure` against `Expr.equal` on the two erasures. `smoke.py` runs it.

On seeded pairs of closed terms (equal pairs, built separately; pairs that differ in one node, in a
field `Expr.equal` sees or in one it ignores, a written operand's identity or a binder's other fields;
and unrelated pairs), with levels generated as DAGs, built separately on the two sides, and every pair
within `InputLimits.termDepth` counting a term and its levels together: the walk gives `Expr.equal`'s
answer, spends at most min(|a|, |b|) + 1 steps, where |t| counts term and level nodes, and exactly |a| on
equal terms. Fixed examples pin each field the review named, and two shared levels of 2^23 - 1 nodes
get no verdict within an allowance of 10,000 steps. -/
open Lean ArtaReader

/-- A generator's random source, and how many nodes, terms and levels alike, it has built. -/
private structure GenState where
  random : StdGen
  built : Nat := 0

private abbrev Gen := StateM GenState

private def below (n : Nat) : Gen Nat := do
  let s ← get
  let (k, random) := randNat s.random 0 (n - 1)
  set {s with random}
  return k

private def pick [Inhabited α] (xs : Array α) : Gen α := return xs[← below xs.size]!

/-- The one change a pair's second term carries: change `kind` of the node built `position`-th. The change
draws nothing from the random source, so the two sides build every other node alike. -/
private structure Mutation where
  position : Nat
  kind : Nat

/-- Count a built node, and return it changed if the mutation names it. -/
private def built (mutation : Option Mutation) (node : α) (change : Nat → α) : Gen α := do
  let s ← get
  set {s with built := s.built + 1}
  return match mutation with
    | some m => if m.position == s.built then change m.kind else node
    | none => node

private def mutateLevel : Level → Nat → Level
  | .zero, k => if k % 2 == 0 then .succ .zero else .param `u
  | .succ u, k => if k % 2 == 0 then u else .max u u
  | .max u v, k => if k % 2 == 0 then .imax u v else .max v .zero
  | .imax u v, k => if k % 2 == 0 then .max u v else .succ v
  | .param p, k => if k % 2 == 0 then .param (if p == `u then `v else `u) else .mvar ⟨p⟩
  | .mvar m, _ => .param m.name

private def levelNode (mutation : Option Mutation) (u : Level) : Gen Level := built mutation u (mutateLevel u)

/-- A level at most `fuel` constructors deep, whose shared children are one object. -/
private def level (mutation : Option Mutation) : Nat → Gen Level
  | 0 => do levelNode mutation (← pick #[Level.zero, .param `u, .param `v])
  | fuel + 1 => do
    match ← below 6 with
    | 0 => levelNode mutation (.succ (← level mutation fuel))
    | 1 => levelNode mutation (.max (← level mutation fuel) (← level mutation fuel))
    | 2 => levelNode mutation (.imax (← level mutation fuel) (← level mutation fuel))
    | 3 => do let u ← level mutation fuel; levelNode mutation (.max u u)
    | _ => level mutation 0

/-- The same body under another binder: a binder's fields are no part of a variable's index. -/
private def rebind (b' : Binder) (e : Term (b :: Γ)) : Term (b' :: Γ) :=
  Term.rename (fun (i : Var (b :: Γ)) => (⟨i.val, i.isLt⟩ : Var (b' :: Γ))) e

private def otherName (n : Name) : Name := if n == `x then `y else `x

private def mutateTerm : Term Γ → Nat → Term Γ
  | .var i, k => if k % 2 == 0 then .var ⟨(i.val + 1) % Γ.length, Nat.mod_lt _ i.pos⟩ else .sort .zero
  | .const n us, k => match k % 4 with
    | 0 => .const (otherName n) us
    | 1 => .const n (.zero :: us)
    | 2 => .const n us.dropLast
    | _ => .lit (.natVal 0)
  | .sort u, k => if k % 2 == 0 then .sort (.succ u) else .const `Nat []
  | .lit (.natVal n), k => if k % 2 == 0 then .lit (.natVal (n + 1)) else .lit (.strVal "")
  | .lit (.strVal s), k => if k % 2 == 0 then .lit (.strVal (s ++ "x")) else .lit (.natVal 0)
  | .app f x w, k => match k % 3 with
    | 0 => .app f x (if w.isSome then none else some (.atom `w))
    | 1 => .app x f w
    | _ => .proj `Prod 0 (.app f x w)
  | .forallE b t e bi, k => match k % 4 with
    | 0 => let b' := {b with name := otherName b.name}; .forallE b' t (rebind b' e) bi
    | 1 => .forallE b t e (if bi == .default then .implicit else .default)
    | 2 => .lam b t e bi
    | _ => let b' := {b with visible := !b.visible, role := .fact, rangeFamily := !b.rangeFamily}
      .forallE b' t (rebind b' e) bi
  | .lam b t e bi, k => match k % 4 with
    | 0 => let b' := {b with name := otherName b.name}; .lam b' t (rebind b' e) bi
    | 1 => .lam b t e (if bi == .default then .instImplicit else .default)
    | 2 => .forallE b t e bi
    | _ => let b' := {b with visible := !b.visible, role := .proofLocal}; .lam b' t (rebind b' e) bi
  | .letE b t v e d, k => match k % 3 with
    | 0 => let b' := {b with name := otherName b.name}; .letE b' t v (rebind b' e) d
    | 1 => .letE b t v e !d
    | _ => .forallE b t e .default
  | .proj n i x, k => match k % 3 with
    | 0 => .proj n (i + 1) x
    | 1 => .proj (otherName n) i x
    | _ => x

private def termNode (mutation : Option Mutation) (t : Term Γ) : Gen (Term Γ) := built mutation t (mutateTerm t)

private def binder : Gen Binder := do
  let name ← pick #[`x, `y, .anonymous]
  let visible := (← below 2) == 0
  let role ← pick #[.data, .proofLocal, .fact]
  let rangeFamily := (← below 4) == 0
  return {name, visible, role, rangeFamily}

/-- A term closed under `Γ`, at most `fuel` constructors deep above its leaves. -/
private def term (mutation : Option Mutation) (Γ : Binders) : Nat → Gen (Term Γ)
  | 0 => leaf Γ
  | fuel + 1 => do
    match ← below 8 with
    | 0 => do
      let w ← pick #[none, some (Written.atom `w), some (.numeral 1)]
      termNode mutation (.app (← term mutation Γ fuel) (← term mutation Γ fuel) w)
    | 1 => do let x ← term mutation Γ fuel; termNode mutation (.app x x)
    | 2 => do
      let b ← binder
      termNode mutation (.forallE b (← term mutation Γ fuel) (← term mutation (b :: Γ) fuel) (← pick #[.default, .implicit]))
    | 3 => do
      let b ← binder
      termNode mutation (.lam b (← term mutation Γ fuel) (← term mutation (b :: Γ) fuel) (← pick #[.default, .instImplicit]))
    | 4 => do
      let b ← binder
      termNode mutation (.letE b (← term mutation Γ fuel) (← term mutation Γ fuel) (← term mutation (b :: Γ) fuel)
        ((← below 2) == 0))
    | 5 => termNode mutation (.proj (← pick #[`Prod, `PProd]) (← below 3) (← term mutation Γ fuel))
    | _ => leaf Γ
where
  leaf (Γ : Binders) : Gen (Term Γ) := do
    match ← below (if Γ.isEmpty then 4 else 6) with
    | 0 => termNode mutation (.sort (← level mutation 3))
    | 1 => termNode mutation (.const (← pick #[`Nat, `C, `List.map]) [← level mutation 2, ← level mutation 1])
    | 2 => termNode mutation (.lit (.natVal (← below 3)))
    | 3 => termNode mutation (.lit (.strVal (← pick #["", "a"])))
    | k =>
      if h : 0 < Γ.length then termNode mutation (.var ⟨k % Γ.length, Nat.mod_lt _ h⟩)
      else termNode mutation (.sort .zero)

/-- The pair's side built from `seed`, with the nodes built. -/
private def side (seed : Nat) (mutation : Option Mutation) : Term [] × Nat :=
  let run : Gen (Term []) := do term mutation [] (4 + (← below 9))
  let (t, s) := Id.run (run.run {random := mkStdGen seed})
  (t, s.built)

private def levelSize : Level → Nat
  | .succ u => 1 + levelSize u
  | .max u v | .imax u v => 1 + levelSize u + levelSize v
  | _ => 1

/-- Term and level nodes, a shared child counted at each edge. -/
private def size : Term Γ → Nat
  | .var _ | .lit _ => 1
  | .const _ us => 1 + (us.map levelSize).sum
  | .sort u => 1 + levelSize u
  | .app f x _ => 1 + size f + size x
  | .forallE _ t e _ | .lam _ t e _ => 1 + size t + size e
  | .letE _ t v e _ => 1 + size t + size v + size e
  | .proj _ _ x => 1 + size x

/-- The walk's answer and steps on one pair, checked against `Expr.equal` and the step bounds. -/
private def judge (what : String) (a b : Term []) : Except String Bool := do
  -- Each erasure is work on an allowance: the oracle runs it on the default one, explicitly, and
  -- running out fails the test; it is never an answer.
  let erased (t : Term []) := ((t.erase 0).evaluate Search.defaultFuel).mapError fun why =>
    s!"{what}: the oracle's erasure failed within the default allowance: {why}"
  let oracle := (← erased a).equal (← erased b)
  let fuel := 1 + size a + size b
  let some (.ok same, left) := (Term.sameErasure a b).run.run fuel
    | throw s!"{what}: the walk failed within {fuel} steps"
  let spent := fuel - left
  unless same == oracle do throw s!"{what}: the walk answered {same}, Expr.equal {oracle}"
  unless spent ≤ min (size a) (size b) + 1 do
    throw s!"{what}: spent {spent} steps on terms of {size a} and {size b} nodes"
  if oracle && spent != size a then throw s!"{what}: spent {spent} steps on equal terms of {size a} nodes"
  return same

private def examples : List (String × Term [] × Term [] × Bool) := [
  ("a constant's name", .const `C [.zero], .const `D [.zero], false),
  ("a constant's level-list length", .const `C [.zero], .const `C [.zero, .zero], false),
  ("a projection's type name", .proj `Prod 0 (.sort .zero), .proj `PProd 0 (.sort .zero), false),
  ("a level parameter's name", .sort (.param `u), .sort (.param `v), false),
  ("a level metavariable", .sort (.param `u), .sort (.mvar ⟨`u⟩), false),
  ("a letE's nondep", .letE {name := `x} (.sort .zero) (.sort .zero) (.var ⟨0, by decide⟩) true,
    .letE {name := `x} (.sort .zero) (.sort .zero) (.var ⟨0, by decide⟩) false, false),
  ("a written operand's identity", .app (.sort .zero) (.sort .zero) (some (.atom `w)),
    .app (.sort .zero) (.sort .zero) none, true),
  ("a binder's other fields", .lam {name := `x} (.sort .zero) (.var ⟨0, by decide⟩) .default,
    .lam {name := `x, visible := false, role := .fact, rangeFamily := true} (.sort .zero) (.var ⟨0, by decide⟩) .default, true)]

/-- `param u` under `cells` doubling `max` cells: a level of 2^(cells + 1) - 1 nodes. -/
private def doubling (cells : Nat) : Level :=
  (List.range cells).foldl (init := .param `u) fun u _ => .max u u

/-- The longest path visits the binder, its domain sort, every successor, and level zero. -/
private def compareDeepDomain (successors : Nat) : Except Search.Failure Bool :=
  let level := (List.range successors).foldl (init := Level.zero) fun u _ => .succ u
  let term : Term [] := .forallE {name := `x} (.sort level) (.sort .zero) .default
  Search.evaluate (Term.sameErasure term term)

#guard compareDeepDomain (ArtaEngine.InputLimits.termDepth - 3) matches .ok true
#guard compareDeepDomain (ArtaEngine.InputLimits.termDepth - 2) matches .error .exhausted

def main : IO Unit := do
  for (what, a, b, expected) in examples do
    unless (← IO.ofExcept (judge what a b)) == expected do throw (IO.userError s!"{what}: expected {expected}")
  IO.println s!"{examples.length} fixed pairs agree with Expr.equal, each field as expected."
  -- Two shared levels of 22 cells, 2^23 - 1 nodes each, get no verdict within 10,000 steps; at 5
  -- cells, 63 level nodes and the sort's, the walk reads them in exactly 64 steps.
  unless Search.evaluate (Term.sameErasure (Γ := []) (Δ := []) (.sort (doubling 22)) (.sort (doubling 22))) 10000
      matches .error .exhausted do
    throw (IO.userError "two shared levels of 2^23 - 1 nodes were compared within 10,000 steps")
  unless (Term.sameErasure (Γ := []) (Δ := []) (.sort (doubling 5)) (.sort (doubling 5))).run.run 64
      matches some (.ok true, 0) do
    throw (IO.userError "two levels of 63 nodes were not compared in exactly 64 steps")
  unless Search.evaluate (Term.sameErasure (Γ := []) (Δ := []) (.sort (doubling 5)) (.sort (doubling 5))) 63
      matches .error .exhausted do
    throw (IO.userError "two levels of 63 nodes were compared in fewer than 64 steps")
  IO.println "Shared levels are compared one node pair at a time: 2^23 - 1 nodes get no verdict within 10,000 steps."
  let mut driver := mkStdGen 425
  let mut counts : Array Nat := #[0, 0, 0]
  let mut differing := 0
  let mut nodes := 0
  let mut largest := 0
  for i in [:900] do
    let seed := 425 + i
    let (a, built) := side seed none
    let (kind, next) := randNat driver 0 2
    driver := next
    let mut b := (side (seed + 100000) none).1
    if kind == 0 then b := (side seed none).1
    else if kind == 1 then
      let (position, next) := randNat driver 0 (built - 1)
      let (change, next) := randNat next 0 11
      driver := next
      b := (side seed (some ⟨position, change⟩)).1
    counts := counts.modify kind (· + 1)
    nodes := nodes + size a + size b
    largest := max largest (max (size a) (size b))
    unless (← IO.ofExcept (judge s!"pair {i} (seed {seed}, kind {kind})" a b)) do differing := differing + 1
  IO.println s!"{counts[0]!} equal, {counts[1]!} mutated and {counts[2]!} unrelated generated pairs, of {nodes} term \
    and level nodes and at most {largest} in a term, agree with Expr.equal ({differing} differ), within the step bounds."
