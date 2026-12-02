import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.UniverseSolverControls
open Lean Meta Elab Term Command

set_option linter.checkUnivs false in
theorem twoMax.{u,m,n} (_X : Sort (max m u)) (_Y : Sort (max n u))
    (_M : Sort m) (_N : Sort n) (_h : True) : True := True.intro

elab "#overlapping_universe_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← match closure ambient {``True, ``twoMax} with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds, closers := #[{ name := `evidence, theory := #[] }] }
  let a := Level.param `a
  let m := Level.param `m
  let n := Level.param `n
  let z := Level.param `z
  let common := mkLevelMax a z
  let ((context, arguments), _) ← (do
    let (telescope, x) ← addVariable {} `X (.sort (mkLevelMax m common))
    let (telescope, y) ← addVariable telescope `Y (.sort (mkLevelMax n common))
    let (telescope, mm) ← addVariable telescope `M (.sort m)
    let (telescope, nn) ← addVariable telescope `N (.sort n)
    let context : Context := {
      interface, signature, telescope,
      leaves := #[{ path := #[4], term := Lean.mkConst ``True.intro }],
      constantInstances := #[{ path := #[], name := ``twoMax, levels := [common, m, n] }] }
    pure (context, #[x, y, mm, nn, Lean.mkConst ``True.intro])
    : CheckM (Context × Array Expr)).run {}
  let goal := Lean.mkConst ``True
  let fixed := mkAppN (Lean.mkConst ``twoMax [common, m, n]) arguments
  let _ ← (typed ambient signature context.telescope fixed goal).run {}
  logInfo "N3.2 fixed instance: kernel accepted"
  let controls : Array (String × CheckM Unit) := #[
    ("J-App", do
      let _ ← checkProducedJustification context (.app (.label ``twoMax)
        #[.term "X", .term "Y", .term "M", .term "N", .closer `evidence #[]]) goal),
    ("J-Term", do
      let source := "twoMax X Y M N True.intro"
      let locals := context.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
      let recorded := {context with
        constantInstances := #[]
        leaves := #[]
        readingInstances := #[{source, levels := constantUniverseVectors fixed}]}
      let proof := Proof.show {} (.supplied goal) (.term source)
      let _ ← checkControlArtifact recorded proof goal
        (context.telescope.mkForall locals goal false)
        (context.telescope.mkLambda locals fixed false))]
  let mut failed := false
  for (name, action) in controls do
    let saved ← Term.saveState
    let failure ← try
      let _ ← action.run {}
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none => logInfo m!"N3.2 overlapping maxima/{name}: accepted"
    | some message =>
      failed := true
      logError m!"N3.2 overlapping maxima/{name}: {message}"
  if failed then throwError "overlapping universe controls failed"

#overlapping_universe_controls
end ArtaCore.UniverseSolverControls
