import ArtaCore.Checker

/-! A written argument, Cases parameter, or chain link must stand on its own.
Each paired artifact below uses the kernel term and constant vectors from a
fully specified control. Only the indicated written level changes. -/
set_option autoImplicit false
namespace ArtaCore.ReadingSealTests
open Lean Meta Elab Term Command

structure Token (P : Prop) where
def token (P : Prop) : Token P := ⟨⟩

def Tag.{u} : Prop := ∀ _ : Sort u, True
class Pick (P : Prop) where value : Nat
instance pickZero : Pick Tag.{0} := ⟨0⟩
instance (priority := high) pickOne : Pick Tag.{1} := ⟨1⟩
@[instance_reducible] def chosen {P : Prop} [p : Pick P] : Pick P := p
def chosenToken {P : Prop} [Pick P] : Token P := token P

theorem withToken (P : Prop) (_ : Token P) : True := True.intro
theorem withImplicit (P : Prop) {_t : Token P} : True := True.intro
theorem withPick (P : Prop) (_ : Pick P) : True := True.intro
theorem casesParameter (P : Prop) (_ : Token P) (C : Prop) (minor : C) : C := minor
theorem casesPick (P : Prop) (_ : Pick P) (C : Prop) (minor : C) : C := minor
theorem casesTarget (P : Prop) (C : Token P → Prop) (minor : ∀ t, C t) (t : Token P) : C t := minor t

theorem casesLevel.{u} (_f : PUnit.{u} → Nat) (C : PUnit.{u} → Prop)
    (minor : ∀ t, C t) (t : PUnit.{u}) : C t := minor t

private def truth := Lean.mkConst ``True
private def evidence := Lean.mkConst ``True.intro
private def atLevel (u : String) := s!"∀ _ : Sort {u}, True"

private def application (name : Name) (args : Array Argument) : Proof :=
  .show {} (.supplied truth) (.app (.label name) args)

private def casesProof (name : Name) (params : Array Written) (target := false) : Proof :=
  .cases (if target then #[`t] else #[]) name params none
    #[(`one, if target then #[`x] else #[], .show {} (.supplied truth) (.supplied evidence))]

/-- Check the control in the kernel and through the artifact entry point first.
Replay its exact artifact with the same vectors for the requested source. -/
private def replay (c : Context) (goal : Expr) (fixed source : String)
    (proof : String → Proof) (expect : CheckM Unit → CheckM Unit := id) : CheckM Unit := do
  let control := proof fixed
  let records ← produceContext c (fun scope => checkProof scope control goal)
  let term := (← (checkProof records control goal).run' {}).term
  let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
  let type := c.telescope.mkForall locals goal false
  let value := c.telescope.mkLambda locals term false
  typed c.interface.ambient c.signature {} value type
  let _ ← (checkArtifact records control goal type value).run' {}
  unless (records.readingInstances.filter (·.source == fixed)).size == 1 do
    throwError "fixture did not isolate one reading of `{fixed}`: {records.readingInstances.map (·.source)}"
  let revised := records.readingInstances.map fun r =>
    if r.source == fixed then {r with source} else r
  expect <| discard <| (checkArtifact {records with readingInstances := revised} (proof source) goal type value).run' {}

/-- A refusal must be the universe refusal, after the closed control passed. -/
private def refused (action : CheckM Unit) (reason := "unresolved recorded universe instance") : CheckM Unit := do
  let message ← try action; pure none
    catch error => pure (some (← error.toMessageData.toString))
  match message with
  | none => throwError "open universe escaped the reading seal"
  | some message => unless message.contains reason do throwError "unrelated refusal: {message}"

private def chain (c : Context) (fixed source suffix : String) (entry : Bool) (expect : CheckM Unit → CheckM Unit) : CheckM Unit := do
  let written := fun first => if entry then Written.chainEntry #[first, suffix] 1
    else Written.chainFormula #[first, suffix]
  let goal ← ({c with produceUniverses := true} : Context).readWritten (written fixed)
  let (ctx, _) ← addVariable c.telescope `link goal
  replay {c with telescope := ctx} goal fixed source
    (fun first => .show {} (written first) (.supplied (.bvar 0))) expect

elab "#reading_seal_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← ofExcept <| closure ambient { ``Nonempty, ``True.intro, ``Eq, ``token, ``chosen,
    ``chosenToken, ``pickZero, ``pickOne, ``withToken, ``withImplicit, ``withPick,
    ``casesParameter, ``casesPick, ``casesTarget, ``casesLevel }
  let interface : Interface := {
    ambient, signature, base := signature, results := signature, rawKinds := rootRawKinds.insert `«term_=_»,
    eliminators := #[
      {name := ``casesParameter, positions := #[0, 1, 2, 3], cases := #[(`one, 0)], hasMajor := false},
      {name := ``casesPick, positions := #[0, 1, 2, 3], cases := #[(`one, 0)], hasMajor := false},
      {name := ``casesLevel, positions := #[0, 1, 2, 3], cases := #[(`one, 1)], hasMajor := false},
      {name := ``casesTarget, positions := #[0, 1, 2, 3], cases := #[(`one, 1)], hasMajor := false}] }
  let c : Context := {interface, signature, telescope := {}, leaves := #[]}
  let fixed := atLevel "3"
  let source := atLevel "_"
  let fixedProp ← (readStated interface signature {} fixed (some (.sort .zero))).run' {}
  let witness := mkApp (Lean.mkConst ``token) fixedProp
  let tokenType := mkApp (Lean.mkConst ``Token) fixedProp
  let leaf := {path := #[0, 1], term := witness : Leaf}
  let later := s!"token ({fixed})"
  let (targetCtx, _) ← (addVariable {} `t tokenType).run' {}
  let first := fun (p : String) => s!"token ({p}) = token ({p})"
  let mut controls : Array (String × CheckM Unit) := #[
    ("isolated Sort", refused (discard <| readLeanTerm interface signature {} source)),
    ("J-App later written argument", replay c truth fixed source
      (fun p => application ``withToken #[.term p, .term later]) (refused ·)),
    ("J-App data hole", replay {c with leaves := #[leaf]} truth fixed source
      (fun p => application ``withToken #[.term p, .hole]) (refused ·)),
    ("J-App trailing implicit", replay {c with leaves := #[leaf]} truth fixed source
      (fun p => application ``withImplicit #[.term p]) (refused ·)),
    ("Cases later parameter", replay c truth fixed source
      (fun p => casesProof ``casesParameter #[.text p, .text later]) (refused ·)),
    ("Cases target", replay {c with telescope := targetCtx} truth fixed source
      (fun p => casesProof ``casesTarget #[.text p] true) (refused ·)),
    ("record selects Tag before J-App synthesis", replay c truth "Tag.{0}" "Tag"
      (fun p => application ``withPick #[.term p, .term "chosen"])),
    ("record selects Tag before Cases synthesis", replay c truth "Tag.{0}" "Tag"
      (fun p => casesProof ``casesPick #[.text p, .text "chosen"])),
    ("producer can learn the eliminator head from its target", do
      let (ctx, _) ← addVariable {} `t (Lean.mkConst ``PUnit [.succ .zero])
      let scope := {c with telescope := ctx}
      let proof := casesProof ``casesLevel #[.text "fun _ => Nat.zero"] true
      let checked ← checkProducedProof scope proof truth
      unless checked.term.getAppFn.constLevels! == [.succ .zero] do throwError "wrong eliminator universe"),
    ("stored term and expected type are sealed", do
      let source := "token Tag"
      let expected := mkApp (Lean.mkConst ``Token) (Lean.mkConst ``Tag [← mkFreshLevelMVar])
      let fixedTerm := mkApp (Lean.mkConst ``token) (Lean.mkConst ``Tag [.zero])
      let scope := {c with readingInstances := #[{source, levels := constantUniverseVectors fixedTerm}]}
      scope.beginJudgment truth
      let term ← scope.readLeanTerm source (some expected)
      let some reading := (← get).completedReadings.back? | throwError "missing sealed reading"
      unless sameTerm term fixedTerm do throwError "wrong checked universe"
      if reading.term.hasMVar || reading.expected.any Expr.hasMVar then
        throwError "stored reading still depends on the caller's MCtx"),
    ("record of another constant fixes a related sort", do
      let fixedTerm ← readLeanTerm interface signature {} "Nonempty (Sort 3)"
      let openSource := "Nonempty (Sort _)"
      let scope := {c with
        readingInstances := #[{source := openSource, levels := constantUniverseVectors fixedTerm}]}
      scope.beginJudgment truth
      let actual ← scope.readLeanTerm openSource
      unless sameTerm fixedTerm actual do throwError "shared constant vector did not fix the sort") ]
  for entry in #[false, true] do
    let form := if entry then "chain entry" else "chain endpoints"
    controls := controls.push (s!"{form}: later operand",
      chain c (first fixed) (first source) s!"= {later}" entry (refused ·))
    controls := controls.push (s!"{form}: record precedes later synthesis",
      chain c (first "Tag.{0}") (first "Tag") "= chosenToken" entry id)
  for (name, shape) in ([("sort", id), ("max", fun u => Level.max u (.param `v)),
      ("imax", fun u => Level.imax (.succ .zero) u)] : List (String × (Level → Level))) do
    controls := controls.push (s!"computed {name}", refused do
      let u ← mkFreshLevelMVar
      let _ ← readExpressionPhase (pure (.sort (shape u)))
      pure ())
  controls := controls.push ("local declaration type", refused do
    let (ctx, _) ← addVariable {} `unused (.sort (← mkFreshLevelMVar))
    let _ ← readStated interface signature ctx "True"
    pure ())
  controls := controls.push ("local definition value", refused do
    let openType := Expr.forallE `X (.sort (← mkFreshLevelMVar)) truth .default
    let (ctx, _) ← addDefinition {} `unused (.sort .zero) openType
    let _ ← readStated interface signature ctx "True"
    pure ())
  controls := controls.push ("computed read isolates the caller's universe assignments", do
    let u ← mkFreshLevelMVar
    let closed ← readExpressionPhase do
      unless ← isLevelDefEq u (.succ .zero) do throwError "fixture could not assign its level"
      pure (.sort u)
    unless closed.term == .sort (.succ .zero) do throwError "computed value lost its own assignment"
    unless (← instantiateLevelMVars u).isMVar do throwError "native assignment escaped through the MCtx")
  let mut failures : Nat := 0
  for (name, action) in controls do
    let saved ← Term.saveState
    let failure ← try
      let _ ← withCurrHeartbeats (action.run {})
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    if let some message := failure then
      failures := failures + 1
      logError m!"SEAL FAIL {name}: {message}"
    else logInfo m!"SEAL PASS {name}"
  if failures > 0 then logError m!"{failures}/{controls.size} reading seal controls failed"
  else logInfo m!"SEAL PASSED {controls.size}"

#reading_seal_controls
end ArtaCore.ReadingSealTests
