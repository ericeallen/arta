import ArtaCore.Input.Grammar
import ArtaCore.Input.Producer

/-!
Library-owned closer implementations and theories, fixed before reading a pilot.
Namespace policies below select the pinned tactic libraries' theorem declarations,
not constants observed in a generated proof. Mathematical facts belong in brackets.
Search is untrusted; J-Closer independently checks its output in the declared theory.
-/
namespace ArtaCore.Input
open Lean Meta Elab Term Command

private def theoremNames (env : Environment) (prefixes : Array Name) : Array Name :=
  (env.constants.fold (init := #[]) fun names name info =>
    match info with
    | .thmInfo _ => if prefixes.any (·.isPrefixOf name) then names.push name else names
    | _ => names).toList.mergeSort Name.quickLt |>.toArray

/-- Omega's pinned arithmetic implementation modules, excluding Mathlib's
unrelated results in the broad Nat and Int namespaces. -/
private def omegaTheorems (env : Environment) : Array Name :=
  (env.constants.fold (init := #[]) fun names name info => Id.run do
    let .thmInfo _ := info | return names
    let some idx := env.getModuleIdxFor? name | return names
    let source := env.header.moduleNames[idx.toNat]!
    if (`Init.Omega).isPrefixOf source || #[
      `Init.Data.Int.Lemmas, `Init.Data.Int.Order, `Init.Data.Nat.Order,
      `Init.Data.Order.Lemmas, `Init.Data.Int.DivMod.Basic, `Init.Data.Nat.Dvd,
      `Init.Data.Int.Pow, `Init.Data.Fin.Basic, `Init.Data.Nat.Basic,
      `Init.Data.Nat.Lemmas, `Init.Data.Int.Basic, `Init.PropLemmas,
      `Init.Prelude, `Init.Core].contains source then
      return names.push name
    return names).toList.mergeSort Name.quickLt |>.toArray

/-- Canonical scalar structure aliases belong to the imported numeric library,
including the aliases a tactic may choose instead of a projected structure. -/
private def scalarStructures (env : Environment) (classes : Array Name) : Array Name :=
  (env.constants.fold (init := #[]) fun names name info =>
    if #[`Nat, `Int, `Rat, `Real].any (·.isPrefixOf name) &&
        info.type.getAppFn.constName?.any classes.contains then names.push name else names
  ).toList.mergeSort Name.quickLt |>.toArray

private def scalarLawClasses : Array Name := #[
  ``IsOrderedAddMonoid, ``IsOrderedRing, ``IsStrictOrderedRing,
  ``StarOrderedRing, ``ExistsAddOfLE]

private def scalarDataClasses : Array Name := #[
  ``AddMonoid, ``AddCommMonoid, ``AddGroup, ``AddCommGroup,
  ``Monoid, ``CommMonoid, ``CommRing, ``CommSemiring, ``Semiring,
  ``Field, ``DivisionRing, ``LinearOrder, ``PartialOrder, ``Preorder]

private def orderLawResults (env : Environment) : TermElabM (Array Name) := do
  let names := env.constants.fold (init := #[]) fun ns name _ =>
    if #[`StarOrderedRing, `IsOrderedRing, `IsStrictOrderedRing,
        `IsOrderedAddMonoid].any (·.isPrefixOf name) then ns.push name else ns
  let names ← names.filterM fun name => do isProp (← getConstInfo name).type
  return names.toList.mergeSort Name.quickLt |>.toArray

/-- Theory declarations are a policy over library namespaces, never a proof footprint. -/
private def libraryPolicy (env : Environment) : TermElabM (Array Closer) := do
  let laws ← orderLawResults env
  let numeric := theoremNames env #[`Mathlib.Meta.NormNum] ++ #[``Nat.cast_zero, ``Nat.cast_one]
  let ring := theoremNames env #[`Mathlib.Tactic.Ring] ++ numeric
  -- External theorem heads emitted by the pinned Linarith frontend,
  -- preprocessors and verifier (not their opaque proof-body dependencies).
  let linear := theoremNames env #[`Mathlib.Tactic.Linarith] ++ ring ++ #[
    ``le_of_not_gt, ``lt_of_not_ge, ``le_of_lt,
    ``lt_or_gt_of_ne, ``neg_eq_zero, ``sub_eq_zero_of_eq, ``Int.add_one_le_iff,
    ``neg_neg_of_pos, ``Iff.mpr] ++ scalarStructures env scalarLawClasses ++ laws
  return #[
    { name := `rw, theory := #[] },
    { name := `«simp only», theory := #[`eq_self, `of_eq_true, `congrFun', ``congr] },
    { name := `ring, theory := ring },
    { name := `linarith, theory := linear },
    { name := `nlinarith, theory := linear ++ #[``sq_nonneg, ``mul_self_nonneg,
      ``mul_pos_of_neg_of_neg, ``mul_nonneg_of_nonpos_of_nonpos] },
    { name := `omega, theory := omegaTheorems env },
    { name := `norm_num, theory := numeric },
    { name := `trans, theory := #[] },
    { name := `absurd, theory := #[] }]

/- Materialize the library policy while this module is compiled. Importing
an author's declarations can never extend a closer's theory. -/
run_cmd do
  let env ← getEnv
  let closers ← liftTermElabM (libraryPolicy env)
  let mut entries : Array Term := #[]
  for closer in closers do
    let mut theory ← `(term| (#[] : Array Name))
    -- Small non-inlined data constants avoid the compiler recursively inlining
    -- thousands of Name constructors into one enormous literal expression.
    for start in [:closer.theory.size:32] do
      let id := mkIdent (closer.name.appendAfter s!"Theory{start}")
      let names : Array Term := (closer.theory.extract start (start + 32)).map quote
      elabCommand (← `(@[noinline] private def $id : Array Name := #[$names,*]))
      theory ← `(term| $theory ++ $id)
    entries := entries.push (← `(term| ({ name := $(quote closer.name), theory := $theory } : Closer)))
  elabCommand (← `(def $(mkIdent `generalClosers) : Array Closer := #[$entries,*]))

/-- Extra raw-term vocabulary and logical relation helpers, declared once by the library. -/
private def baseInterfaceSeeds : Array Name := #[
  ``Nat.succ_le_of_lt, ``propext, ``MulZeroClass.mul_zero, ``MulZeroClass.zero_mul,
  ``AddZeroClass.add_zero, ``AddZeroClass.zero_add, ``sub_self, ``Trans.trans,
  ``instTransEq, ``instTransEq_1, ``instTransGE, ``le_trans, ``le_of_eq,
  ``Nat.instCommSemiring, ``Int.instCommSemiring, ``Int.instCommRing,
  ``Rat.commSemiring, ``Rat.commRing, ``Rat.instField, ``Real.instCommSemiring]

run_cmd do
  let names : Array Term := (baseInterfaceSeeds ++ scalarStructures (← getEnv) scalarDataClasses).map quote
  elabCommand (← `(def $(mkIdent `generalInterfaceSeeds) : Array Name := #[$names,*]))

private def evaluate (stx : Term) (goal : Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| elabTermAndSynthesize stx (some goal)
  let e ← instantiateMVars e
  if e.hasSorry then throwError "closer returned sorry"
  if e.hasMVar then throwError "closer left unresolved metavariables"
  return e

/-- `rw [rules]`: rewrite the goal then close by reflexivity. With a final
bracketed proof, also try rewriting that proof and closing by exact. No tactic
syntax is accepted in brackets. Reversed rules are ordinary `Eq.symm` terms. -/
private def rewriteClose (terms : Array Term) (goal : Expr) : TermElabM Expr := do
  let rules := terms.map fun t => Unhygienic.run `(Lean.Parser.Tactic.rwRule| $t:term)
  if terms.isEmpty then throwError "rw needs a rewrite rule or a bracketed proof"
  let proof := terms.back!
  let initial := rules.pop
  evaluate (← `(by first
    | (rw [$rules,*]; done)
    | (rw [$initial,*]; exact $proof)
    | (have finish := $proof
       rw [$initial,*] at finish
       exact finish))) goal

/-- One implementation per tactic; the only varying input is its bracketed terms. -/
def produceGeneral (original : Environment) (name : Name) (ctx : Telescope)
    (premises : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
    let terms ← premises.mapM fun e => do
      if let .fvar id := e then
        let some d := ctx.find? id | throwError "unknown closer local"
        if d.isLet then return mkIdent d.userName
      exprToSyntax e
    let simpTerms ← terms.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let e ← match name with
      | `rw => rewriteClose terms goal
      | `«simp only» => evaluate (← `(by solve | simp only [$simpTerms,*])) goal
      | `ring =>
        unless terms.isEmpty do throwError "ring does not take facts"
        evaluate (← `(by solve | ring)) goal
      | `linarith => evaluate (← `(by solve | linarith only [$terms,*])) goal
      | `nlinarith => evaluate (← `(by solve | nlinarith only [$terms,*])) goal
      | `omega => evaluate (← `(by solve | omega)) goal
      | `norm_num => evaluate (← `(by solve | norm_num only [$simpTerms,*])) goal
      | `absurd =>
        unless premises.size == 2 do throwError "absurd needs two bracketed proofs"
        mkAppOptM ``absurd #[none, some goal, some premises[0]!, some premises[1]!]
      | `trans =>
        unless premises.size ≥ 2 do throwError "trans needs at least two bracketed proofs"
        premises[1:].toArray.foldlM (fun left right => mkAppM ``Trans.trans #[left, right]) premises[0]!
      | _ => throwError "undeclared general producer {name}"
    match inlineNewDeclarations original (← getEnv) (← instantiateMVars e) with
    | .ok out => pure out
    | .error error => throwError "{error}"
end ArtaCore.Input
