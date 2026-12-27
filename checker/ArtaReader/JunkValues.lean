import Lean
import ArtaReader.Budget
import ArtaReader.Prerequisites

/-!
# Operations that are total with a junk value

Lean makes partial operations total: `x / 0 = 0`, `2 - 3 = 0` in `ℕ`, `Real.log 0 = 0`,
`∑' n, f n = 0` when `f` is not summable. A statement or a definition that uses one where its side
condition can fail may hold, or be satisfied, only by the junk value: WP6's "`c_F` is the reduced
denominator of `λ²h₀/L`" (`λ²h₀/L = a_F/c_F`) admitted `c_F = 0` at `h₀ = 0`, since `1/0 = 0`
.

This module is the registry the junk-value check (`ArtaReader/Statements.lean`) reads: each operation,
the side condition under which its value is the one a text means, and the junk value it takes
otherwise. It names Mathlib's constants without importing Mathlib, as ArtaReader does not; an operation
whose constant is not in the environment is never found, and a condition that cannot be stated
there is reported as such.

It also holds the **conventions**: a junk value a source
relies on deliberately, as another book's `x / 0 = 0`, is not an opt-out but a registered convention. Only the
Almanac's chunks register one (`register_junk_convention`, `ArtaReader/Statements.lean`), with
its operation, its degenerate case, and its defining equation as a checked fact. A result that relies
on one cites it by name in its statement, `Then, under total real division, q.`
(`Arta.Preamble.conventionConclusion`), or, where no clause fits, by the attribute
`@[junk_convention "total real division"]`; the junk-value check still reads it, and each finding
must be one a cited convention covers.
-/

namespace Arta.Junk

open Lean Meta

/-- Where an operation occurs, which says what its junk value can do there: satisfy a hypothesis
or a definition with a degenerate witness, or make a conclusion hold by the junk value alone. -/
inductive Side where
  | hypothesis
  | definition
  | conclusion
  deriving BEq, Repr, Inhabited

/-- The side in the opposite position, as the antecedent of an implication is to its conclusion.
A definition's antecedents are still the definition's. -/
def Side.flip : Side → Side
  | .hypothesis => .conclusion
  | .conclusion => .hypothesis
  | .definition => .definition

/-- An operation whose Lean definition is total with a junk value. -/
structure Operation where
  /-- The constant at the head of an occurrence. -/
  head : Name
  /-- What a reader calls it. -/
  label : String
  /-- What Lean's definition gives where the side condition fails. -/
  junk : String
  /-- How many explicit arguments the conditions read, `x0`, `x1`, … in order; an occurrence with
  fewer is read applied to fresh variables, as `deriv f` is `deriv f x` for every `x`. -/
  arity : Nat
  /-- The side condition: alternatives, any one of which suffices, each the propositions it needs,
  written as Lean terms over the explicit arguments `x0`, `x1`, … and their types `t0`, `t1`, …. -/
  conditions : List (List String)
  /-- Whether an occurrence with these explicit arguments is one the junk value can reach:
  subtraction is truncated in `ℕ`, not in `ℤ`. -/
  applies : Array Expr → MetaM Bool := fun _ => pure true

/-- The type of `e` in weak head normal form at reducible transparency, its annotations removed.
Carrier tests share this reduction: a reducible denotation of ℝ is real for both operation
detection and convention matching. Reducible transparency preserves the registry's distinct
`Matrix`, `NNReal` and `ENNReal` heads instead of unfolding their representations. -/
def typeOf (e : Expr) : MetaM Expr := do
  return (← whnfR (← instantiateMVars (← inferType e))).cleanupAnnotations

/-- Whether `e`'s type is one of the constants `types`. -/
def typeIn (types : List Name) (e : Expr) : MetaM Bool := do
  let ty ← typeOf e
  return types.any ty.isConstOf

/-- Whether the class `cls` has an instance at `α`; false if `cls` is not in the environment. Where the search
stops at a limit there is no answer, and it passes over no instance for its size. -/
def hasInstance (cls : Name) (α : Expr) : MetaM Bool := do
  unless (← getEnv).contains cls do return false
  try
    return (← synthInstance? (← mkAppM cls #[α]) anyInstanceSize.least).isSome
  catch error => Unanswered.rethrow error; return false

/-- Whether `e`'s type has a zero, so that `x / 0` and `x⁻¹` at `0` mean something to it. -/
def hasZero (e : Expr) : MetaM Bool := do
  hasInstance ``Zero (← typeOf e)

/-- Whether the elements of the set `s : Set α` lie in a complete lattice, where `sSup` and `sInf`
are defined everywhere: `ENNReal`, `Set β`, the subgroups of a group. -/
def setInCompleteLattice (s : Expr) : MetaM Bool := do
  let ty ← typeOf s
  let some α := ty.app1? `Set | return false
  hasInstance `CompleteLattice α

/-- Whether the values of `f : ι → α` lie in a complete lattice. -/
def valuesInCompleteLattice (f : Expr) : MetaM Bool := do
  let ty ← whnf (← typeOf f)
  let .forallE _ _ α _ := ty | return false
  if α.hasLooseBVars then return false
  hasInstance `CompleteLattice α

/-- Whether `e`'s type is a matrix type, whose inverse has its own condition. -/
def isMatrix (e : Expr) : MetaM Bool := do
  return (← typeOf e).getAppFn.isConstOf `Matrix

/-- Whether `e` and `x` are both real numbers. -/
def bothReal (xs : Array Expr) : MetaM Bool := do
  return (← typeIn [`Real] xs[0]!) && (← typeIn [`Real] xs[1]!)

/-- Whether `e` and `x` are both complex numbers. -/
def bothComplex (xs : Array Expr) : MetaM Bool := do
  return (← typeIn [`Complex] xs[0]!) && (← typeIn [`Complex] xs[1]!)

/-- Whether `x ^ n` is an integer power in a type with zero, as `zpow` in a field. -/
def integerPowerWithZero (xs : Array Expr) : MetaM Bool := do
  return (← typeIn [``Int] xs[1]!) && (← hasZero xs[0]!)

/-- The registry. A side condition is the one under which the operation's value is the one a text
means; where an operation has several, as `x ^ y` in `ℝ`, any one suffices. -/
def registry : List Operation := [
  { head := ``HDiv.hDiv, label := "division", junk := "x / 0 = 0", arity := 2,
    conditions := [["x1 ≠ 0"]],
    applies := fun xs => return (← hasZero xs[1]!) && !(← isMatrix xs[1]!) },
  { head := ``HMod.hMod, label := "remainder", junk := "x % 0 = x", arity := 2,
    conditions := [["x1 ≠ 0"]], applies := fun xs => typeIn [``Nat, ``Int] xs[1]! },
  { head := ``Inv.inv, label := "inverse", junk := "0⁻¹ = 0", arity := 1,
    conditions := [["x0 ≠ 0"]],
    applies := fun xs => return (← hasZero xs[0]!) && !(← isMatrix xs[0]!) },
  { head := ``Inv.inv, label := "matrix inverse", junk := "M⁻¹ = 0 when det M is not a unit",
    arity := 1, conditions := [["IsUnit (Matrix.det x0)"]], applies := fun xs => isMatrix xs[0]! },
  { head := ``HSub.hSub, label := "truncated subtraction", junk := "a - b = 0 when a < b",
    arity := 2, conditions := [["x1 ≤ x0"]],
    applies := fun xs => typeIn [``Nat, `NNReal, `ENNReal] xs[0]! },
  { head := ``Nat.sub, label := "truncated subtraction", junk := "a - b = 0 when a < b",
    arity := 2, conditions := [["x1 ≤ x0"]] },
  { head := ``Nat.pred, label := "Nat.pred", junk := "Nat.pred 0 = 0", arity := 1,
    conditions := [["x0 ≠ 0"]] },
  { head := ``Int.toNat, label := "Int.toNat", junk := "Int.toNat z = 0 for z < 0", arity := 1,
    conditions := [["0 ≤ x0"]] },
  { head := `Real.log, label := "Real.log", junk := "log 0 = 0, and log x = log |x| for x < 0",
    arity := 1, conditions := [["0 < x0"]] },
  { head := `Real.logb, label := "Real.logb",
    junk := "logb b x = log x / log b, 0 when b ∈ {0, 1, -1}", arity := 2,
    conditions := [["0 < x0", "x0 ≠ 1", "0 < x1"]] },
  { head := `Complex.log, label := "Complex.log", junk := "log 0 = 0", arity := 1,
    conditions := [["x0 ≠ 0"]] },
  { head := `Complex.arg, label := "Complex.arg", junk := "arg 0 = 0", arity := 1,
    conditions := [["x0 ≠ 0"]] },
  { head := `Real.sqrt, label := "Real.sqrt", junk := "√x = 0 for x < 0", arity := 1,
    conditions := [["0 ≤ x0"]] },
  { head := ``HPow.hPow, label := "real power",
    junk := "0 ^ y = 0 for y < 0, and x ^ y for x < 0 is Re(exp(y log x))", arity := 2,
    conditions := [["0 < x0"], ["0 ≤ x0", "0 ≤ x1"]], applies := bothReal },
  { head := `Real.rpow, label := "real power",
    junk := "0 ^ y = 0 for y < 0, and x ^ y for x < 0 is Re(exp(y log x))", arity := 2,
    conditions := [["0 < x0"], ["0 ≤ x0", "0 ≤ x1"]] },
  { head := ``HPow.hPow, label := "complex power", junk := "0 ^ y = 0 for every y ≠ 0", arity := 2,
    conditions := [["x0 ≠ 0"], ["0 < Complex.re x1"], ["x1 = 0"]], applies := bothComplex },
  { head := ``HPow.hPow, label := "integer power", junk := "0 ^ n = 0 for n < 0", arity := 2,
    conditions := [["x0 ≠ 0"], ["0 ≤ x1"]], applies := integerPowerWithZero },
  { head := `SupSet.sSup, label := "sSup",
    junk := "sSup of an empty or unbounded set is junk (0 in ℝ and ℕ)", arity := 1,
    conditions := [["Set.Nonempty x0", "BddAbove x0"]],
    applies := fun xs => return !(← setInCompleteLattice xs[0]!) },
  { head := `InfSet.sInf, label := "sInf",
    junk := "sInf of an empty or unbounded set is junk (0 in ℝ and ℕ)", arity := 1,
    conditions := [["Set.Nonempty x0", "BddBelow x0"]],
    applies := fun xs => return !(← setInCompleteLattice xs[0]!) },
  { head := `iSup, label := "iSup",
    junk := "⨆ over an empty index or an unbounded family is junk (0 in ℝ)", arity := 1,
    conditions := [["Set.Nonempty (Set.range x0)", "BddAbove (Set.range x0)"]],
    applies := fun xs => return !(← valuesInCompleteLattice xs[0]!) },
  { head := `iInf, label := "iInf",
    junk := "⨅ over an empty index or an unbounded family is junk (0 in ℝ)", arity := 1,
    conditions := [["Set.Nonempty (Set.range x0)", "BddBelow (Set.range x0)"]],
    applies := fun xs => return !(← valuesInCompleteLattice xs[0]!) },
  { head := `tsum, label := "tsum", junk := "∑' of a non-summable family is 0", arity := 1,
    conditions := [["Summable x0"]] },
  { head := `MeasureTheory.integral, label := "integral",
    junk := "the integral of a non-integrable function is 0", arity := 2,
    conditions := [["MeasureTheory.Integrable x1 x0"]] },
  { head := `intervalIntegral, label := "interval integral",
    junk := "the integral of a non-integrable function is 0", arity := 4,
    conditions := [["IntervalIntegrable x0 x3 x1 x2"]] },
  { head := `deriv, label := "deriv", junk := "the derivative where f is not differentiable is 0",
    arity := 2, conditions := [["DifferentiableAt t1 x0 x1"]] },
  { head := `derivWithin, label := "derivWithin",
    junk := "the derivative where f is not differentiable is 0", arity := 3,
    conditions := [["DifferentiableWithinAt t2 x0 x1 x2"]] },
  { head := `fderiv, label := "fderiv", junk := "the derivative where f is not differentiable is 0",
    arity := 3, conditions := [["DifferentiableAt x0 x1 x2"]] },
  { head := `fderivWithin, label := "fderivWithin",
    junk := "the derivative where f is not differentiable is 0", arity := 4,
    conditions := [["DifferentiableWithinAt x0 x1 x2 x3"]] },
  { head := `Filter.limUnder, label := "limUnder",
    junk := "an arbitrary point when there is no limit", arity := 2,
    conditions := [["∃ a, Filter.Tendsto x1 x0 (nhds a)"]] },
  { head := `Filter.lim, label := "lim", junk := "an arbitrary point when there is no limit",
    arity := 1, conditions := [["∃ a, x0 ≤ nhds a"]] },
  { head := `Nat.card, label := "Nat.card", junk := "Nat.card of an infinite type is 0", arity := 1,
    conditions := [["Finite x0"]] },
  { head := `Set.ncard, label := "Set.ncard", junk := "ncard of an infinite set is 0", arity := 1,
    conditions := [["Set.Finite x0"]] },
  { head := `Subgroup.index, label := "Subgroup.index", junk := "an infinite index is 0",
    arity := 1, conditions := [["Subgroup.FiniteIndex x0"]] },
  { head := `AddSubgroup.index, label := "AddSubgroup.index", junk := "an infinite index is 0",
    arity := 1, conditions := [["AddSubgroup.FiniteIndex x0"]] },
  { head := `Polynomial.degree, label := "Polynomial.degree", junk := "degree 0 = ⊥", arity := 1,
    conditions := [["x0 ≠ 0"]] },
  { head := `Polynomial.natDegree, label := "Polynomial.natDegree", junk := "natDegree 0 = 0",
    arity := 1, conditions := [["x0 ≠ 0"]] },
  { head := `orderOf, label := "orderOf", junk := "orderOf of an element of infinite order is 0",
    arity := 1, conditions := [["IsOfFinOrder x0"]] },
  { head := `addOrderOf, label := "addOrderOf",
    junk := "addOrderOf of an element of infinite order is 0", arity := 1,
    conditions := [["IsOfFinAddOrder x0"]] },
  { head := `padicValNat, label := "padicValNat",
    junk := "padicValNat p 0 = 0, and padicValNat 1 n = 0", arity := 2,
    conditions := [["x0 ≠ 1", "x1 ≠ 0"]] },
  { head := `padicValInt, label := "padicValInt",
    junk := "padicValInt p 0 = 0, and padicValInt 1 z = 0", arity := 2,
    conditions := [["x0 ≠ 1", "x1 ≠ 0"]] },
  { head := `padicValRat, label := "padicValRat",
    junk := "padicValRat p 0 = 0, and padicValRat 1 q = 0", arity := 2,
    conditions := [["x0 ≠ 1", "x1 ≠ 0"]] },
  { head := `Nat.factorization, label := "Nat.factorization", junk := "factorization 0 = 0",
    arity := 1, conditions := [["x0 ≠ 0"]] },
  { head := `Nat.log, label := "Nat.log", junk := "Nat.log b n = 0 for b ≤ 1 or n = 0",
    arity := 2, conditions := [["1 < x0", "x1 ≠ 0"]] },
  { head := `Real.arcsin, label := "Real.arcsin", junk := "arcsin is clamped outside [-1, 1]",
    arity := 1, conditions := [["-1 ≤ x0", "x0 ≤ 1"]] },
  { head := `Real.arccos, label := "Real.arccos", junk := "arccos is clamped outside [-1, 1]",
    arity := 1, conditions := [["-1 ≤ x0", "x0 ≤ 1"]] }
]

/-- The choice operators. They have no junk value of their own: a chosen witness satisfies its
predicate, so the predicate is what a degenerate witness can satisfy, and the check reads it as a
hypothesis. -/
def choiceOperators : List Name := [``Classical.choose, ``Exists.choose]

/-- Lemmas that derive a side condition from a fact of another form, tried by `apply` with the
facts in scope for what they need: `x ≠ 0` from `0 < x`, `DifferentiableAt 𝕜 f x` from
`Differentiable 𝕜 f`. Those not in the environment are skipped. A book adds its own with
`@[junk_condition]`. -/
def derivationLemmas : List Name := [
  `LT.lt.ne', `LT.lt.ne, `LT.lt.le, `ne_of_gt, `Nat.pos_of_ne_zero,
  `Nat.Prime.ne_zero, `Nat.Prime.pos, `Nat.Prime.one_lt, `Nat.Prime.ne_one, `Nat.Prime.two_le,
  `Prime.ne_zero, `Irreducible.ne_zero,
  `Differentiable.differentiableAt, `HasDerivAt.differentiableAt, `HasFDerivAt.differentiableAt,
  `DifferentiableAt.differentiableWithinAt, `Differentiable.differentiableOn,
  `ENNReal.summable, `MeasureTheory.Integrable.integrableOn, `Set.nonempty_of_mem,
  `Set.Finite.bddAbove, `Set.Finite.bddBelow, `OrderBot.bddBelow, `OrderTop.bddAbove,
  `Set.toFinite, `Set.finite_range, `isOfFinOrder_of_finite, `Subgroup.finiteIndex_of_finite]

/-- Linear arithmetic after exposing list lengths, in both the condition and its premises.
`omega` alone treats `(x :: t).length`, `(a ++ b).length` and their summands as unrelated atoms.
Where there is no length to expose, `simp only` fails for want of progress, and `omega` runs on
the condition as it is (`1 ≤ n` from `n ≠ 0`); without the `try`, it never ran there. -/
def arithmeticClosingTactic : String :=
  "((try simp only [List.length_cons, List.length_append] at *) <;> omega)"

/-- The closing tactics tried, in order, after the facts in scope, each within the check's budget
(`arta.junkValueHeartbeats`): the cheap ones (`cheapClosingTactics`) before the derivation
lemmas, the others after. Those the environment cannot parse are skipped. Before them all, the
check tries `exact_mod_cast h` for each fact `h` of the condition's relation, which closes
`↑cF ≠ 0` from `cF ≠ 0` (`Junk.castCandidates`). -/
def closingTactics : List String := [
  "infer_instance", "exact Fact.out", "exact ⟨_, ‹_›⟩", arithmeticClosingTactic,
  "positivity", "norm_num",
  -- A bound from a weaker or stronger one in an ordered field, `0 < v` from `1 ≤ v`.
  "linarith",
  -- A condition that follows from the facts in scope by rewriting, `↑‖w‖ ^ 2 ≠ 0` from `w ≠ 0`.
  "simp [*]"]

/-- The closing tactics for a condition with a coercion, tried last and only there: the condition
without its casts, `(i : ℝ) ≠ 0` read as `i ≠ 0`, from a bound, `1 ≤ i` or `0 < y`. -/
def castClosingTactics : List String := [
  "(norm_cast; first | omega | positivity | exact LT.lt.ne' ‹_› | exact LT.lt.ne ‹_› | \
    exact LT.lt.le ‹_›)"]

/-- The lemmas that unfold a summand's or an integrand's range, `i ∈ Finset.Icc 1 n` to
`1 ≤ i ∧ i ≤ n`, so that its bounds are facts in scope. -/
def membershipLemmas : List Name := [
  `Finset.mem_Icc, `Finset.mem_Ico, `Finset.mem_Ioc, `Finset.mem_Ioo, `Finset.mem_range,
  `Finset.mem_filter, `Set.mem_Icc, `Set.mem_Ico, `Set.mem_Ioc, `Set.mem_Ioo, `Set.mem_Ioi,
  `Set.mem_Ici, `Set.mem_Iio, `Set.mem_Iic, `Set.mem_setOf_eq, `Set.uIcc]

/-- The closing tactics that fail fast, tried before the derivation lemmas. -/
def cheapClosingTactics : List String := [
  "infer_instance", "exact Fact.out", "exact ⟨_, ‹_›⟩", arithmeticClosingTactic]

/-! ## Conventions -/

/-- A junk value a source relies on deliberately, registered by a chunk of the Almanac:
its name, as a statement cites it; the operation it is a junk value of, an `Operation`'s label; the
type the operation's first explicit argument has, by its head constant after reducible reduction,
if it is for one type only;
the degenerate case, a proposition over the explicit arguments `x0`, `x1`, … as a side condition is;
the theorem stating its defining equation; and the module that registered it. -/
structure Convention where
  name : String
  operation : String
  carrier? : Option Name
  case : String
  equation : Name
  module : Name
  deriving Inhabited, Repr

/-- The registered conventions, by name, imported and this module's. -/
initialize conventionExt : SimplePersistentEnvExtension Convention (Std.HashMap String Convention) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map c => map.insert c.name c
    addImportedFn := fun modules => modules.foldl (init := {}) fun map entries =>
      entries.foldl (fun map c => map.insert c.name c) map
  }

/-- The conventions registered by a chunk of the Almanac, by name: a registration made
anywhere else is never honoured, whatever wrote it. -/
def conventions (env : Environment) : Std.HashMap String Convention :=
  (conventionExt.getState env).filter fun _ c =>
    Prerequisites.verifiedLibraryKindOf env c.module == some .chunk

initialize Prerequisites.registerProvenanceCheck `ArtaReader.JunkValues fun env _ => Id.run do
  let mut errors : Array Prerequisites.ProvenanceError := #[]
  for (m, idx) in env.header.moduleNames.zipIdx do
    for c in conventionExt.getModuleEntries env (show ModuleIdx from idx) do
      if c.module != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity c.module none
          message := s!"module `{Prerequisites.moduleText m}` registers junk convention \
            \"{c.name}\" claiming owning module `{Prerequisites.moduleText c.module}` \
            (renamed or symlinked `.olean`)"
        }
  return errors

/-- The convention registered as `name`, if one is. -/
def findConvention? (env : Environment) (name : String) : Option Convention :=
  (conventions env)[name]?

/-- The names of the registered conventions, sorted, for a message. -/
def conventionNames (env : Environment) : List String :=
  (conventions env).toList.map (·.1) |>.toArray.qsort (· < ·) |>.toList

/-- The conventions each declaration cites, by name, in the order cited. -/
initialize citedConventionsExt :
    SimplePersistentEnvExtension (Name × String) (NameMap (Array String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map (decl, c) =>
      map.insert decl (((map.find? decl).getD #[]).push c)
    addImportedFn := fun modules => modules.foldl (init := {}) fun map entries =>
      entries.foldl (fun map (decl, c) => map.insert decl (((map.find? decl).getD #[]).push c)) map
  }

/-- The conventions the declaration `decl` cites, by name. -/
def citedConventions (env : Environment) (decl : Name) : Array String :=
  ((citedConventionsExt.getState env).find? decl).getD #[]

/-- `@[junk_convention "name"]`: the declaration relies on the registered convention `name`. A
statement cites one in its words instead, `Then, under total real division, q.`, which adds this
attribute; the attribute is written by hand only where no clause fits, as on a definition. -/
syntax (name := junkConventionAttr) "junk_convention " str : attr

/-- The convention name written in a `@[junk_convention "..."]` attribute node. -/
def junkConventionAttrName? (stx : Syntax) : Option String :=
  if stx.isOfKind ``junkConventionAttr && stx.getNumArgs ≥ 2 then stx[1].isStrLit? else none

/-- What to say of a convention name that is not registered. -/
def unknownConvention (env : Environment) (name : String) : MessageData :=
  let known := conventionNames env
  m!"no convention is registered as \"{name}\": the Almanac registers \
    {if known.isEmpty then "none here" else ", ".intercalate (known.map fun n => s!"\"{n}\"")}"

initialize registerBuiltinAttribute {
  name := `junkConventionAttr
  descr := "the declaration relies on the registered junk-value convention named"
  add := fun decl stx kind => do
    unless kind == .global do
      throwError "a cited convention is part of the declaration's statement: cite it without \
        `scoped` or `local`"
    let some name := junkConventionAttrName? stx | throwError "write `@[junk_convention \"name\"]`"
    let env ← getEnv
    unless (findConvention? env name).isSome do throwError (unknownConvention env name)
    if (citedConventions env decl).contains name then
      throwError "`{decl}` cites the convention \"{name}\" twice"
    modifyEnv (citedConventionsExt.addEntry · (decl, name))
}

end Arta.Junk
