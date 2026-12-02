import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.ExtraUniverseTests
open Lean Meta Elab Term Command

-- This legal declaration deliberately keeps the universes jointly constrained;
-- Lean's style linter normally asks them to occur separately.
set_option linter.checkUnivs false in
theorem maxOnly.{u,v} (_X : Type (max u v)) (h : False) : True := False.elim h
theorem goalOrder.{u} (_f : PUnit.{u} → True) : Nonempty PUnit.{u} := ⟨PUnit.unit⟩
theorem polyCases.{u} (_f : PUnit.{u} → Nat) (C : Prop) (h : C) : C := h

theorem targetCases.{u,v}
    (C : (X : Type (max u v)) → (A : Type u) → (B : Type v) → Prop)
    (minor : ∀ X A B, C X A B) (X : Type (max u v)) (A : Type u) (B : Type v) :
    C X A B := minor X A B

elab "#extra_universe_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``maxOnly, ``goalOrder, ``polyCases, ``targetCases, ``Nat, ``True, ``False, ``Nonempty, ``PUnit]
  let signature ← match closure ambient roots with
    | .ok value => pure value
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds, closers := #[{ name := `evidence, theory := #[] }] }
  let (telescope, _) ← (addVariable {} `hFalse (Lean.mkConst ``False)).run' {}
  let context : Context := { interface, signature, telescope, leaves := #[] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let one := Level.succ .zero
  let two := Level.succ one
  let goal := mkApp (Lean.mkConst ``Nonempty [two]) (Lean.mkConst ``PUnit [two])
  let fixedMax := mkApp2 (Lean.mkConst ``maxOnly [one, .zero]) (.sort one) (.fvar (telescope.findFromUserName? `hFalse).get!.fvarId)
  let fixedFunction := Expr.lam `x (Lean.mkConst ``PUnit [two]) evidence .default
  let fixedCloser := mkApp (Lean.mkConst ``goalOrder [two]) fixedFunction
  let fixedCases := mkApp3 (Lean.mkConst ``polyCases [one])
    (.lam `x (Lean.mkConst ``PUnit [one]) (Lean.mkConst ``Nat.zero) .default) truth evidence
  let constantMotive := Expr.lam `X (.sort two)
    (.lam `A (.sort two) (.lam `B (.sort one) truth .default) .default) .default
  let constantMinor := Expr.lam `X (.sort two)
    (.lam `A (.sort two) (.lam `B (.sort one) evidence .default) .default) .default
  let fixedTargets := mkAppN (Lean.mkConst ``targetCases [one, .zero])
    #[constantMotive, constantMinor, .sort one, .sort one, Lean.mkConst ``Nat]
  for (name, term, target) in #[ ("maxOnly", fixedMax, truth),
      ("closer goal", fixedCloser, goal), ("Cases parameter", fixedCases, truth),
      ("Cases target universes", fixedTargets, truth)] do
    let _ ← (typed ambient signature telescope term target).run {}
    logInfo m!"EXTRA_FIXED_INSTANCE_KERNEL_ACCEPTED: {name}"
  let controls : Array (String × CheckM Unit) := #[
    ("maxOnly underdetermined max", do
      let c := { context with
        leaves := #[{ path := #[1], term := .bvar 0 }],
        constantInstances := #[{ path := #[], name := ``maxOnly, levels := [one, .zero] }] }
      let _ ← checkProducedJustification c (.app (.label ``maxOnly)
        #[.term "Type 0", .closer `evidence #["hFalse"]]) truth),
    ("closer universe fixed by goal", do
      let witness := fixedCloser
      let c := { context with
        leaves := #[{ path := #[], term := witness }] }
      let _ ← checkProducedJustification c (.closer `evidence #[]) goal),
    ("Cases targets defer max until later target types", do
      let (withX, _) ← addVariable telescope `X (.sort two)
      let (withA, _) ← addVariable withX `A (.sort two)
      let (withB, _) ← addVariable withA `B (.sort one)
      let c := { context with
        telescope := withB,
        constantInstances := #[{ path := #[], name := ``targetCases, levels := [one, .zero] }], interface := { interface with eliminators := #[{
        name := ``targetCases, cases := #[(`one, 3)], hasMajor := false, positions := #[0, 1, 2, 3, 4] }] } }
      let _ ← checkProducedControlProof c (.cases #[`X, `A, `B] ``targetCases #[] none
        #[(`one, #[`X, `A, `B], .show {} "True" (.term "True.intro"))]) truth),
    ("Cases parameter deferred universe", do
      let c := { context with
        constantInstances := #[{ path := #[], name := ``polyCases, levels := [one] }],
        interface := { interface with eliminators := #[{
        name := ``polyCases, cases := #[(`one, 0)], hasMajor := false, positions := #[0, 1, 2] }] } }
      let _ ← checkProducedControlProof c (.cases #[] ``polyCases #[.text "fun _ => Nat.zero"] none
        #[(`one, #[], .show {} "True" (.term "True.intro"))]) truth) ]
  let mut failed := false
  for (name, action) in controls do
    let saved ← Term.saveState
    let failure ← try
      let _ ← action.run {}
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none => logInfo m!"EXTRA_CONTROL_PASSED: {name}"
    | some message =>
      failed := true
      logError m!"EXTRA_CONTROL_REFUSED: {name}: {message}"
  if failed then throwError "extra universe controls failed"

#extra_universe_controls
end ArtaCore.ExtraUniverseTests
