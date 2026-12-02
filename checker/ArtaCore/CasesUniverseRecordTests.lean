import ArtaCore.ControlFuzzer

/-! A Cases universe instance may be determined only by a branch's written
formula. The printed rule admits the independently kernel-checked instance. -/
set_option autoImplicit false
namespace ArtaCore.CasesUniverseRecordTests
open Lean Meta Elab Term Command

theorem branchElim.{u} (C : Prop) (minor : ∀ _ : PUnit.{u}, C) : C :=
  minor PUnit.unit

elab "#cases_branch_universe_control" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``branchElim, ``False, ``False.elim, ``True,
    ``True.intro, ``Eq, ``Rule.note]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := (rootRawKinds.insert `«term_=_»),
    eliminators := #[{
      name := ``branchElim, cases := #[(`one, 1)],
      hasMajor := false, positions := #[0, 1] }] }
  let two := Level.succ (.succ .zero)
  let domain := Lean.mkConst ``PUnit [two]
  let (withFalse, hFalse) ← (addVariable {} `hFalse (Lean.mkConst ``False)).run' {}
  let (telescope, a) ← (addVariable withFalse `a domain).run' {}
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let fixedMinor ← withLCtx telescope #[] <| withLocalDeclD `x domain fun x => do
    let equation ← mkEq x a
    let impossible := mkApp2 (Lean.mkConst ``False.elim [.zero]) equation hFalse
    let continuation := Expr.lam `h equation evidence .default
    let body := mkApp4 (Lean.mkConst ``Rule.note) equation truth impossible continuation
    mkLambdaFVars #[x] body
  let fixedInstance := mkApp2 (Lean.mkConst ``branchElim [two]) truth fixedMinor
  let _ ← (typed ambient signature telescope fixedInstance truth).run {}
  logInfo "CASES_BRANCH_UNIVERSE_FIXED_INSTANCE_KERNEL_ACCEPTED: level two, including the branch equation"
  let proof : Proof := .cases #[] ``branchElim #[] none #[
    (`one, #[`x], .have true {} `h "x = a" (.term "False.elim hFalse")
      (.show {} "True" (.term "True.intro")))]
  let context : Context := {
    interface, signature, telescope, leaves := #[], recordDerivation := true,
    constantInstances := #[{path := #[], name := ``branchElim, levels := [two]}] }
  let context ← (produceContext context (fun c => checkProof c proof truth)).run' {}
  let (checked, _) ← (checkProof context proof truth).run {}
  let _ ← (typed ambient signature telescope checked.term truth).run {}
  let locals := telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let acceptedType := telescope.mkForall locals truth false
  let acceptedValue := telescope.mkLambda locals fixedInstance false
  let _ ← (checkControlArtifact context proof truth acceptedType acceptedValue).run {}
  logInfo "CASES_BRANCH_UNIVERSE_ARTIFACT_ACCEPTED: recorded instance reconstructs the independently checked term"
  let saved ← Term.saveState
  let wrong := {context with constantInstances := #[{path := #[], name := ``branchElim, levels := [.zero]}]}
  let rejected ← try
    let _ ← (checkProof wrong proof truth).run {}
    pure false
  catch _ => pure true
  saved.restore
  unless rejected do throwError "wrong recorded universe instance was accepted"
  logInfo "CASES_BRANCH_UNIVERSE_WRONG_INSTANCE_REFUSED: every branch is checked at the recorded levels"
  logInfo "CASES_BRANCH_UNIVERSE_ACCEPTED: a branch-only formula retains its valid universe instance"

#cases_branch_universe_control
end ArtaCore.CasesUniverseRecordTests
