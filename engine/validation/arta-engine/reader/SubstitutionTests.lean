import ArtaReader.Scoped

/-! # Substitution weakens its argument once

`Term.instantiate` gives each binder one copy of the argument, weakened when a read below first needs
it and shared by every read under the binder. Run with `lean --run`:

* nothing changes: the live `Term.substM` is e39094792's, copied verbatim as `substM₀`
  (`substM_unchanged`), and the live `Term.instantiate` is e39094792's, built on that copy
  (`instantiate_unchanged`), on every input;
* the worked examples run the compiled code: `instantiate` and `betaTypes` agree with e39094792's
  definitions, written annotations and binders included, on every binder form, on an open argument
  and on reads of an outer variable;
* the curves: `wide n` applies a body with n reads of `x` under one binder to an n-node argument;
  `outer n`, a body with n reads of an outer variable `z` under one binder; `nested d`, a body with
  one read of `z` under d binders. Weakening once per binder, and crossing a binder by `match`,
  `betaTypes` does about twice the work at twice the size. Weakening per read does about four times
  the work on the first two, and the eager `Fin.cases` lookup about 2^d on the third. The control
  checks two doublings after warm-up using `IO.getNumHeartbeats` allocation counts;
* the cost of the shared walk: the live `substM` allocates at most a tenth more than `substM₀`
  for a variable and for a larger value substituted under a binder. -/

open Lean ArtaReader

namespace SubstitutionTests

/-- e39094792's `underSubstM`, verbatim. -/
private def underSubstM₀ [Monad m] (σ : Var Γ → m (Term Δ)) (b : Binder) :
    Var (b :: Γ) → m (Term (b :: Δ)) :=
  Fin.cases (pure (.var 0)) (fun i => (·.weaken b) <$> σ i)

/-- e39094792's `substM`, verbatim. -/
private def substM₀ [Monad m] (ops : Term.SubstOps m) (σ : Var Γ → m (Term Δ)) : Term Γ → m (Term Δ)
  | .var i => σ i
  | .const n us => return .const n (← us.mapM ops.level)
  | .sort u => return .sort (← ops.level u)
  | .lit v => return .lit v
  | .app f a written => do
    let source ← written.mapM fun s =>
      (s.substM (m := OptionT m) fun i => OptionT.mk ((·.written?) <$> σ i)).run
    return ops.apply (← substM₀ ops σ f) (← substM₀ ops σ a) source.join
  | .forallE b t e bi => return .forallE b (← substM₀ ops σ t) (← substM₀ ops (underSubstM₀ σ b) e) bi
  | .lam b t e bi => return .lam b (← substM₀ ops σ t) (← substM₀ ops (underSubstM₀ σ b) e) bi
  | .letE b t v e d =>
    return .letE b (← substM₀ ops σ t) (← substM₀ ops σ v) (← substM₀ ops (underSubstM₀ σ b) e) d
  | .proj n i e => return .proj n i (← substM₀ ops σ e)

/-- The live binder lookup uses `Var.split`. It agrees with the original `Fin.cases` pointwise. -/
private theorem underSubstM₀_eq_split [Monad m] (σ : Var Γ → m (Term Δ)) (b : Binder) :
    underSubstM₀ σ b = Var.split (b := b) (pure (.var 0)) (fun j => (·.weaken b) <$> σ j) := by
  funext ⟨i, h⟩
  cases i <;> rfl

/-- The refactor changed no substitution. -/
theorem substM_unchanged [Monad m] (ops : Term.SubstOps m) (σ : Var Γ → m (Term Δ)) (t : Term Γ) :
    t.substM ops σ = substM₀ ops σ t := by
  induction t generalizing Δ with
  | var i => rfl
  | const n us => rfl
  | sort u => rfl
  | lit v => rfl
  | app f a w ihf iha => rw [substM₀, ← ihf, ← iha]; rfl
  | forallE b t e bi iht ihe => rw [substM₀, ← iht, ← ihe, underSubstM₀_eq_split]; rfl
  | lam b t e bi iht ihe => rw [substM₀, ← iht, ← ihe, underSubstM₀_eq_split]; rfl
  | letE b t v e d iht ihv ihe => rw [substM₀, ← iht, ← ihv, ← ihe, underSubstM₀_eq_split]; rfl
  | proj n i e ih => rw [substM₀, ← ih]; rfl

/-- e39094792's `instantiate`, verbatim but for its `subst`, which is `substM₀` in `Id`. -/
private def instantiate₀ (body : Term (b :: Γ)) (arg : Term Γ) : Term Γ :=
  substM₀ (m := Id) {} (fun i : Var (b :: Γ) => Fin.cases (motive := fun _ => Term Γ) arg Term.var i) body

/-- Weakening once changed no contraction. -/
theorem instantiate_unchanged (body : Term (b :: Γ)) (arg : Term Γ) :
    body.instantiate arg = instantiate₀ body arg := by
  rw [Term.instantiate_eq_subst]
  exact substM_unchanged (m := Id) {} _ body

private def bx : Binder := {name := `x}
private def byy : Binder := {name := `y}
private def bz : Binder := {name := `z}

/-- `s (s (… z))`, n applications. -/
private def chain : Nat → Term Γ
  | 0 => .const `z []
  | n + 1 => .app (.const `s []) (chain n)

/-- n reads of `x` under `y`; every other application carries a written annotation naming `x`. -/
private def manyReads : Nat → Term [byy, bx]
  | 0 => .const `c []
  | n + 1 => .app (manyReads n) (.var 1) (if n % 2 == 0 then some (.app (.ref 1) (.ref 0)) else none)

/-- `∀ y : A, c x … x`, n reads of `x`. -/
private def wideBody (n : Nat) : Term [bx] := .forallE byy (.const `A []) (manyReads n) .default

/-- `(fun x => ∀ y : A, c x … x) (s (… z))`, n reads and an n-node argument. -/
private def wide (n : Nat) : Term [] := .app (.lam bx (.const `T []) (wideBody n) .default) (chain n)

/-- n reads of the outer variable `z` under `y`, and none of `x`. -/
private def outerReads : Nat → Term [byy, bx, bz]
  | 0 => .const `c []
  | n + 1 => .app (outerReads n) (.var 2)

/-- `∀ y : A, c z … z`, n reads of `z`. -/
private def outerBody (n : Nat) : Term [bx, bz] := .forallE byy (.const `A []) (outerReads n) .default

/-- `∀ z : T, (fun x => ∀ y : A, c z … z) (s (… z))`, n reads of `z` and an n-node argument. -/
private def outer (n : Nat) : Term [] :=
  .forallE bz (.const `T []) (.app (.lam bx (.const `T []) (outerBody n) .default) (chain n)) .default

/-- d binders over one read of the variable `i` of the outer scope. -/
private def nestedRead : (d : Nat) → {Γ : Binders} → Var Γ → Term Γ
  | 0, _, i => .var i
  | d + 1, _, i => .forallE byy (.const `A []) (nestedRead d (Γ := byy :: _) i.succ) .default

-- Keep the fixed cost of normalizing the unused argument small beside the d binder crossings.
private def nestedArg : Term [bz] := chain 5

/-- One read of the outer variable `z` under d binders. -/
private def nested (d : Nat) : Term [] :=
  .forallE bz (.const `T [])
    (.app (.lam bx (.const `T []) (nestedRead d (1 : Var [bx, bz])) .default) nestedArg) .default

/-- t₀ = z, t_{k+1} = (fun x => ∀ y : A, c x x) t_k. -/
private def deep : Nat → Term []
  | 0 => .const `z []
  | k + 1 =>
    let body : Term [bx] := .forallE byy (.const `A []) (.app (.app (.const `c []) (.var 1)) (.var 1)) .default
    .app (.lam bx (.const `T []) body .default) (deep k)

/-- An open argument, reading all three outer binders, one of them in a written annotation. -/
private def openArg : Term [byy, byy, bx] := .app (.app (.var 0) (.var 1) (some (.ref 1))) (.var 2)

/-- Reads of `x` at depth 0 (the `lam`'s domain) and under `letE` and `forallE`, and reads of the outer
binders under `lam` and `proj`, with a written annotation naming an outer binder. -/
private def everyBinder : Term [bx, byy, byy, bx] :=
  .letE byy (.var 1) (.lam byy (.var 0) (.proj `P 0 (.app (.var 2) (.var 4) (some (.ref 2)))) .default)
    (.forallE byy (.sort .zero) (.app (.var 2) (.var 0) (some (.app (.ref 2) (.ref 0)))) .default) false

-- Examples 1 and 4: n reads under one binder, half of them under written annotations naming `x`.
#guard ((wideBody 9).instantiate (chain 9)).identical (instantiate₀ (wideBody 9) (chain 9))
#guard ((manyReads 9).instantiate (.var 0 : Term [bx])).identical (instantiate₀ (manyReads 9) (.var 0 : Term [bx]))
-- Example 2: no read of `x`.
#guard ((Term.forallE byy (.sort .zero) (.const `c []) .default : Term [bx]).instantiate (chain 5 : Term [])).identical
  (instantiate₀ (Term.forallE byy (.sort .zero) (.const `c []) .default : Term [bx]) (chain 5 : Term []))
-- Example 3: t_k, as `betaTypes` contracts it.
#guard ((deep 6).betaTypes).identical (.forallE byy (.const `A [])
  (.app (.app (.const `c []) ((deep 5).betaTypes.weaken byy)) ((deep 5).betaTypes.weaken byy)) .default)
-- Example 5: every binder form, an open argument, and reads of outer variables.
#guard (everyBinder.instantiate openArg).identical (instantiate₀ everyBinder openArg)
#guard ((outerBody 9).instantiate (chain 9)).identical (instantiate₀ (outerBody 9) (chain 9))
-- Example 6.
#guard ((Term.var 0 : Term [bx, byy]).instantiate (chain 3 : Term [byy])).identical (chain 3 : Term [byy])
#guard ((Term.var 1 : Term [bx, byy]).instantiate (chain 3 : Term [byy])).identical (Term.var 0 : Term [byy])
-- `betaTypes` on all three families, small.
#guard ((wide 7).betaTypes).identical (instantiate₀ (wideBody 7) (chain 7))
#guard ((outer 7).betaTypes).identical (Term.forallE bz (.const `T []) (instantiate₀ (outerBody 7) (chain 7)) .default)
#guard ((nested 6).betaTypes).identical
  (Term.forallE bz (.const `T []) (instantiate₀ (nestedRead 6 (1 : Var [bx, bz])) nestedArg) .default)

/-- The allocations of `work` alone. Lean evaluates the strict `Term` argument before entering
this non-inlined function. No input builder runs between the heartbeat reads. -/
@[noinline] private def allocations (what : String) (input : Term Γ) (work : Term Γ → Term Γ) : IO Nat := do
  let before ← IO.getNumHeartbeats
  let ok := work input matches .forallE ..
  let after ← IO.getNumHeartbeats
  unless ok do throw (IO.userError s!"{what}: unexpected result")
  return after - before

/-- Check two doublings and their increments. Subtracting adjacent counts cancels fixed costs:
the second increment is twice the first for affine growth and four times for a pure quadratic.
These samples cannot prove linearity or detect work that allocates nothing. -/
private def linear (family : String) (t : Nat → Term []) (n : Nat) : IO Bool := do
  let sample := fun size => allocations family (t size) Term.betaTypes
  discard <| sample n
  let small ← sample n
  let mid ← sample (2 * n)
  let large ← sample (4 * n)
  IO.println s!"betaTypes on {family}: {small} allocations at {n}, {mid} at {2 * n}, {large} at {4 * n}"
  unless n ≤ small && 2 * n ≤ mid && 4 * n ≤ large do
    IO.eprintln s!"The {family} family allocated less than its size: the measurement missed the work."
    return false
  let grows := fun a b : Nat => a < b && b < 3 * a
  unless grows small mid && grows mid large && large - mid < 3 * (mid - small) do
    IO.eprintln s!"Unexpected allocation growth on {family}."
    return false
  return true

/-- Compare the shared walk with the original on the same body. A variable-only substitution
keeps the traversal cost visible when weakening a larger argument would dominate it. -/
private def substMCost (kind : String) (σ : Var [bx] → Id (Term [bx])) (n : Nat) : IO Bool := do
  let body := wideBody n
  let runLive := allocations "substM" body (Term.substM {} σ)
  let runCopy := allocations "substM₀" body (substM₀ {} σ)
  discard runLive
  discard runCopy
  let live ← runLive
  let copy ← runCopy
  IO.println s!"substM on {n} reads under a binder: {live} allocations, substM₀ {copy} ({kind})"
  unless n ≤ live && n ≤ copy do
    IO.eprintln s!"The {kind} substitution allocated less than its size: the measurement missed the work."
    return false
  unless 10 * live ≤ 11 * copy do
    IO.eprintln s!"The shared walk costs substM more than a tenth over substM₀ ({kind})."
    return false
  return true

end SubstitutionTests

open SubstitutionTests in
def main : IO UInt32 := do
  let wideLinear ← linear "wide" wide 250
  let outerLinear ← linear "outer" outer 250
  let nestedLinear ← linear "nested" nested 4
  let value : Term [bx] := chain 20
  let valueCost ← substMCost "value" (fun _ => value) 2000
  let variableCost ← substMCost "variable" Term.var 2000
  if wideLinear && outerLinear && nestedLinear && valueCost && variableCost then
    IO.println "Allocation checks passed for the argument weakened once per binder and the shared walk."
    return 0
  IO.eprintln "Substitution allocation checks failed. Check for arguments weakened per read or extra traversal costs."
  return 1
