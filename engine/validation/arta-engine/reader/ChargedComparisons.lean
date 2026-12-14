import ArtaReader.World
import ArtaReader.Canonical

/-! Controls for the charged comparisons of erasures

Each comparison that decides by reading two erased terms spends one step of the request's
allowance per node pair it compares, level nodes included, and ends in exhaustion when the allowance
runs out before the comparison does.

The fixtures are shared trees: s₀ is a constant without levels and s_{k+1} = s_k s_k, one shared node
per level, so s_k is a tree of 2^(k+1) − 1 nodes made of k + 1 distinct ones; ℓ₀ is a universe parameter
and ℓ_{k+1} = max ℓ_k ℓ_k. The primed copies are built by a separate function, so that the two sides
share no node; the comparisons read no pointers, so sharing could not change their count anyway. Each
control names the path before its target, everything that runs before the comparison it exercises. -/

open Lean ArtaReader

private def s : Nat → Term Γ
  | 0 => .const `c []
  | k + 1 => let t := s k; .app t t

private def s' : Nat → Term Γ
  | 0 => .const `c []
  | k + 1 => let t := s' k; .app t t

private def ℓ : Nat → Level
  | 0 => .param `u
  | k + 1 => let l := ℓ k; .max l l

private def ℓ' : Nat → Level
  | 0 => .param `u
  | k + 1 => let l := ℓ' k; .max l l

/-- What `w` returns at the default allowance, and the steps it spent there. -/
private def spending (w : SearchWork α) : Option (α × Nat) :=
  (w.run Search.defaultFuel).map fun (a, left) => (a, Search.defaultFuel - left)

private def within (low high : Nat) : Option (α × Nat) → Bool
  | some (_, spent) => low ≤ spent && spent ≤ high
  | none => false

/-! (World.lean, `localInstance`). Γ = [i], where `i` is an active instance of `K s₁₆`. Path: `lookup
i`, which weakens `K s₁₆` without charge, and the class and arity tests. Target: the interface
comparison of the weakened s₁₆ with s₁₆′, 2^17 − 1 node pairs. -/

private def instanceContext : Except String (Context [{name := `i}]) :=
  (Context.empty {}).underGuard {name := `i} (.app (.const `K []) (s 16))

private def localInstanceAt (fuel : Nat) : Canonical.Check (Option (Term [{name := `i}])) :=
  match instanceContext with
  | .error why => .error (.refused why)
  | .ok c => FormulaRead.result (do return (← c.localInstance `K #[s' 16]).map Dictionary.term) fuel

#guard localInstanceAt (2 ^ 15) matches .error (.noVerdict "notation search budget exhausted")
#guard localInstanceAt Search.defaultFuel matches .ok (some (.var ⟨0, _⟩))
#guard match instanceContext with
  | .ok c => within (2 ^ 17 - 1) (2 ^ 17 + 16) (spending (c.localInstance `K #[s' 16]).run)
  | .error _ => false

/-! (World.lean, `rangeRepresentative`). a := R x z and b := R y z, with R the range index, x := λ (v
: D) ↦ s₁₆ written default, y := λ (v : D) ↦ s₁₆′ written implicit, and z := 0. They differ only in
binder information, which the interface reading compares at the root and the order reading ignores.
Path: `a == b` stops at x against y after 4 steps, and `x == y` after 1. Target: `minExpr`'s order on x
and y, 2^17 + 1 node pairs; the erasures are equivalent, so `minExpr` keeps y, today's answer. -/

private def v : Binder := {name := `v}
private def x : Term [] := .lam v (.const `D []) (s 16) .default
private def y : Term [] := .lam v (.const `D []) (s' 16) .implicit
private def rangeOf (bound : Term []) : Term [] := .app (.app (.const rangeIndexName []) bound) (.lit (.natVal 0))

#guard ((Context.empty {}).rangeRepresentative (rangeOf x) (rangeOf y)).run' (2 ^ 15) |>.isNone
#guard match spending ((Context.empty {}).rangeRepresentative (rangeOf x) (rangeOf y)) with
  | some (r, spent) => r.identical (rangeOf y) && 2 ^ 17 - 1 ≤ spent && spent ≤ 2 ^ 17 + 16
  | none => false

/-! (Scoped.lean, `sameType`), both of its equalities, each the target of one case. -/

-- First: no path; the first equality reads 2^17 − 1 node pairs.
#guard ((s 16 : Term []).sameType (s' 16)).run' (2 ^ 15) |>.isNone

-- Second: a := (λ (v : Sort 0) ↦ v) s₁₆ against s₁₆′. Path: the first equality stops after 2 steps (a
-- λ against an application), and `betaTypes` contracts the redex to a rebuilt s₁₆ without charge.
-- Target: the second equality, 2^17 − 1 node pairs.
private def redex : Term [] := .app (.lam v (.sort .zero) (.var 0) .default) (s 16)

#guard (redex.sameType (s' 16)).run' (2 ^ 15) |>.isNone
#guard match spending (redex.sameType (s' 16)) with
  | some (same, spent) => same && 2 ^ 17 - 1 ≤ spent && spent ≤ 2 ^ 17 + 16
  | none => false

/-! B's example 9, through `sameType`: `Sort ℓ₂₂` against `Sort ℓ₂₂′`. Path: the term pair. Target: the
level walk. ℓ₅ has 63 nodes, so the comparison at ℓ₅ spends 64 steps, the term pair's and the 63 level
pairs'. -/

#guard ((Term.sort (ℓ 22) : Term []).sameType (.sort (ℓ' 22))).run' 10000 |>.isNone
#guard spending ((Term.sort (ℓ 5) : Term []).sameType (.sort (ℓ' 5))) == some (true, 64)
