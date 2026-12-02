import ArtaCore.Input.ParserRun

/-! A proof can leave a universe open in its claim, citation, or justification.
The heading is fixed, so these cases reach the proof's occurrence records. -/
namespace ArtaCore.Input.WrittenUniverseControls
open Lean Meta Elab Term Command

private def formula (level : Level) : Expr :=
  let unit := Lean.mkConst ``PUnit.unit [level]
  mkApp3 (Lean.mkConst ``Eq [level]) (Lean.mkConst ``PUnit [level]) unit unit

private def expectRefusal (action : TermElabM Unit) : TermElabM String := do
  let failure ← try
    action
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  let some message := failure | throwError "the changed occurrence record was accepted"
  return message

run_cmd liftTermElabM do
  let roots := NameSet.ofList [``PUnit, ``PUnit.unit, ``Eq]
  let i ← interfaceFromRoots (← getEnv) roots #[] #[]
  let level ← mkFreshLevelMVar
  let (ctx, x) ← (addVariable {} `x (Lean.mkConst ``PUnit [level])).run' {}
  let formula ← previewStated i i.signature ctx "x = x" (some (.sort .zero))
  unless formula.hasLevelMVar && (freeVars formula).contains x.fvarId! do
    throwError "the preview lost the binder whose universe is still open"
  let failure ← expectRefusal do
    discard <| (readStated i i.signature ctx "x = x" (some (.sort .zero))).run' {}
  unless failure.contains "from outside this written reading" do
    throwError "expected an unresolved universe from the binder, got {failure}"

  let openDomain := Lean.mkConst ``PUnit [level]
  let openGoal := Expr.forallE `y openDomain
    (mkApp3 (Lean.mkConst ``Eq [level]) openDomain (.bvar 0) (.bvar 0)) .default
  let context : ArtaCore.Context := {interface := i, signature := i.signature, telescope := {}, leaves := #[]}
  let (written, membership) ← Parser.letDomain context openGoal `y .goalBinderDomain
  let (inside, rest) ← Parser.contextualBinder context openGoal `y written false
  unless (written matches .goalBinderDomain) && membership.isNone &&
      rest.hasLevelMVar && inside.telescope.size == 1 do
    throwError "the bare Let must take its domain from the goal at the recorded universe"

run_cmd liftTermElabM do
  let roots := NameSet.ofList [``PUnit, ``PUnit.unit, ``Eq, ``Eq.refl, ``rfl, ``And, ``And.left,
    ``And.intro, ``ArtaCore.Rule.note]
  let base ← interfaceFromRoots (← getEnv) roots #[] #[]
  let i := {base with rawKinds := (base.rawKinds.insert `«term_=_»).insert `«term‹_›»}
  let written := "PUnit.unit.{2} = PUnit.unit"
  let bare := "PUnit.unit = PUnit.unit"
  let goal := formula (.succ (.succ .zero))
  for (label, reason, term, named, twice) in [
      ("named", "By h, ", "h", true, false),
      ("quoted reason", s!"By ‹{bare}›, ", s!"‹{bare}›", false, false),
      ("quoted term", "Then ", s!"‹{bare}›", false, false),
      ("later fact", s!"By ‹{bare}›, ", s!"‹{bare}›", false, true),
      ("quotation in a pair", s!"By ‹{bare}›, ", s!"And.left (And.intro ‹{bare}› ‹{bare}›)", false, false)] do
    let earlier ← if twice then Prod.fst <$> (addVariable {} `first (formula (.succ .zero))).run' {} else pure {}
    let (ctx, latest) ← (addVariable earlier `latest goal).run' {}
    let first := if twice then "  Suppose PUnit.unit.{1} = PUnit.unit.\n" else ""
    let name := if named then ", and call this h" else ""
    let heading := s!"Theorem reading\n{first}  Suppose {written}{name}.\n  Then {written}.\nProof\n"
    let body := s!"  {reason}{bare}, as desired := {term}\n"
    let explicit := heading ++ body.replace bare written
    let source := heading ++ body
    let statement ← Parser.parseStatement source
    let headed ← Parser.headingTelescope i statement ctx
    withLCtx headed #[] do
      Parser.verifyHeading i statement headed goal
      let fixed ← Parser.parseProof explicit (some (i, goal))
      let openProof ← Parser.parseProof source (some (i, goal))
      let context : ArtaCore.Context := {
        interface := i, signature := i.signature, telescope := headed, leaves := #[], recordDerivation := true}
      let (_, measured) ← (checkProof {context with produceUniverses := true} fixed.proof goal).run {}
      let recorded ← (context.withUniverseRecords measured).run' {}
      let frozen ← (produceContext recorded (fun c => checkProof c fixed.proof goal)).run' {}
      let control ← (checkProof frozen fixed.proof goal).run' {}
      let xs := headed.getFVars
      let type := headed.mkForall xs goal false
      let value := headed.mkLambda xs control.term false
      let records := frozen.readingInstances.map fun r => {r with source := r.source.replace written bare}
      let some index := records.findIdx? (·.source == bare) | throwError "missing open claim"
      let verify (records : Array RecordedReading) := do
        let (_, state) ← (checkArtifact {frozen with readingInstances := records} openProof.proof goal type value).run {}
        Parser.validateParsedSurface i headed openProof state.judgments
      verify records
      unless (freeVars control.term).contains latest.fvarId! do throwError "the later hypothesis was not cited"
      let missing ← expectRefusal (verify (records.eraseIdx! index))
      let wrong ← expectRefusal (verify (records.modify index fun r =>
        {r with levels := r.levels.map (·.map fun _ => Level.succ .zero)}))
      logInfo m!"LEVEL_ACCEPTED/{label}; missing: {missing}; wrong: {wrong}"

run_cmd liftTermElabM do
  let roots := NameSet.ofList [``PUnit, ``PUnit.unit, ``Eq, ``Eq.refl, ``rfl, ``Exists, ``Exists.intro, ``ArtaCore.Rule.note]
  let base ← interfaceFromRoots (← getEnv) roots #[] #[]
  let i := {base with rawKinds := pilotRawKinds}
  let fixed := "PUnit.unit.{2} = PUnit.unit"
  let openEq := "PUnit.unit = PUnit.unit"
  for (label, statement, body, token, closed) in [
      ("binder domain", "∀ x : PUnit.{2}, x = x", "  Let x ∈ PUnit\n  Then x = x, as desired := rfl", "PUnit", "PUnit.{2}"),
      ("defined value", fixed, s!"  Let x = PUnit.unit\n  Then {fixed}, as desired := Eq.refl x", "Let x = PUnit.unit", "Let x = PUnit.unit.{2}"),
      ("supposition", s!"({fixed}) → ({fixed})", s!"  Suppose {openEq}, and call this h\n  By h, {fixed}, as desired := h", openEq, fixed),
      ("sufficiency and Take", "∃ x : PUnit.{2}, x = x",
        "  It suffices to show ∃ x : PUnit, x = x := fun h ↦ h\n  Take PUnit.unit.{2}\n  The desired result follows := rfl",
        "∃ x : PUnit, x = x", "∃ x : PUnit.{2}, x = x")] do
    let .ok stx := Lean.Parser.runParserCategory (← getEnv) `term statement | throwError "fixture heading"
    let goal ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let goal ← instantiateMVars goal
    let header := s!"Theorem reading\n  Then {statement}.\nProof\n"
    let source := header ++ body ++ "\n"
    let input := header ++ (body.replace token closed) ++ "\n"
    Parser.verifyHeading i (← Parser.parseStatement source) {} goal
    let explicit ← Parser.parseProof input (some (i, goal))
    let openProof ← Parser.parseProof source (some (i, goal))
    let context : ArtaCore.Context := {
      interface := i, signature := i.signature, telescope := {}, leaves := #[], recordDerivation := true}
    let (_, measured) ← (checkProof {context with produceUniverses := true} explicit.proof goal).run {}
    let recorded ← (context.withUniverseRecords measured).run' {}
    let frozen ← (produceContext recorded (fun c => checkProof c explicit.proof goal)).run' {}
    let control ← (checkProof frozen explicit.proof goal).run' {}
    let src := if label == "defined value" then "PUnit.unit.{2}" else closed
    let dst := if label == "defined value" then "PUnit.unit" else token
    let some index := frozen.readingInstances.findIdx? (·.source == src) | throwError "missing {label} record"
    let records := frozen.readingInstances.modify index fun r => {r with source := dst}
    let verify (readings : Array RecordedReading) := do
      let c := {frozen with readingInstances := readings}
      let (_, state) ← (checkArtifact c openProof.proof goal goal control.term).run {}
      let exported ← Parser.checkedParsedProof i {} openProof state.judgments
      discard <| (checkArtifact c exported goal goal control.term).run' {}
    verify records
    discard <| expectRefusal (verify (records.eraseIdx! index))
    discard <| expectRefusal (verify (records.modify index fun r =>
      {r with levels := r.levels.map (·.map fun _ => Level.ofNat 3)}))
    logInfo m!"LEVEL_ACCEPTED/{label} with its record"

end ArtaCore.Input.WrittenUniverseControls
