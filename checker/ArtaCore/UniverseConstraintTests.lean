import ArtaCore.Checker

set_option autoImplicit false
namespace ArtaCore.UniverseConstraintTests
open Lean Meta Elab Term Command

/-- Reading the first argument leaves a maximum constraint; reading the second
fixes `c`, while the solution for `u` still combines two rigid parameters. -/
theorem maxShift.{u,c} (_X : Sort (max c (u + 1))) (_C : Sort c) (_h : True) : True :=
  True.intro

elab "#universe_constraint_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← match closure ambient {``True, ``maxShift} with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds, closers := #[{ name := `evidence, theory := #[] }] }
  let mut failed := false
  -- The second case interleaves a rigid zero-offset arm with the positive
  -- arms in normalized order, so their combined predecessor is no subterm.
  for (name, secondParameter) in #[("adjacent", `b), ("interleaved", `z)] do
    let a := Level.param `a
    let b := Level.param secondParameter
    let c := Level.param `c
    let actualLevel := Level.max c (.max (.succ a) (.succ b))
    let ((context, x, carrier), _) ← (do
      let (telescope, carrier) ← addVariable {} `C (.sort c)
      let (telescope, x) ← addVariable telescope `X (.sort actualLevel)
      let context : Context := {
        interface, signature, telescope,
        leaves := #[{ path := #[2], term := Lean.mkConst ``True.intro }],
        constantInstances := #[{ path := #[], name := ``maxShift, levels := [.max a b, c] }] }
      pure (context, x, carrier)
      : CheckM (Context × Expr × Expr)).run {}
    let goal := Lean.mkConst ``True
    -- Establish the premise directly, independently of universe reconstruction.
    -- max c (max a b + 1) is definitionally equal to
    -- max c (max (a + 1) (b + 1)).
    let fixed := mkAppN (Lean.mkConst ``maxShift [.max a b, c])
      #[x, carrier, Lean.mkConst ``True.intro]
    let _ ← (typed ambient signature context.telescope fixed goal).run {}
    logInfo m!"shifted maximum/{name}: fixed universe instance kernel accepted"
    let saved ← Term.saveState
    let outcome ← try
      let _ ← (checkProducedJustification context (.app (.label ``maxShift)
        #[.term "X", .term "C", .closer `evidence #[]]) goal).run {}
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match outcome with
    | none => logInfo m!"shifted maximum/{name}: checker accepted"
    | some message =>
      failed := true
      logError m!"shifted maximum/{name}: {message}"
  if failed then throwError "universe constraint completeness controls failed"

#universe_constraint_controls
end ArtaCore.UniverseConstraintTests
