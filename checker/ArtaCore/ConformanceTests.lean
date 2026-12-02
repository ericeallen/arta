import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.ConformanceTests
open Lean Meta Elab Term Command

def conjunction : Prop := True ∧ True
theorem poly.{u} {A : Sort u} (x : A) (_proof : True) : x = x := rfl
theorem explicitPoly.{u} (A : Sort u) (x : A) : x = x := rfl
theorem proofPoly.{u} (_h : Nonempty (PUnit.{u})) : True := True.intro
theorem outside : True := True.intro
theorem identity (h : True) : True := h

private def refuses {α : Type} (fragment : String) (action : CheckM α) : CheckM Unit := do
  let message ← try
    let _ ← action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  match message with
  | none => throwError "control unexpectedly passed: {fragment}"
  | some message => unless (message.splitOn fragment).length > 1 do
      throwError "expected {fragment}, got {message}"

elab "#conformance_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := ([``Nat, ``OfNat.ofNat, ``instOfNatNat, ``True, ``And, ``Exists,
    ``congrArg, ``id, ``conjunction, ``poly, ``explicitPoly, ``proofPoly, ``identity,
    ``Rule.note, ``Rule.take] : List Name).foldl (·.insert ·) {}
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := (rootRawKinds.insert `«term_=_» |>.insert `«term_∧_»),
    closers := #[{ name := `evidence, theory := #[``outside] }] }
  let context : Context := { interface, signature, telescope := {}, leaves := #[], recordDerivation := true }
  let truth := Lean.mkConst ``True
  let doneTrue : Proof := .show {} "True" (.term "True.intro")
  let controls : Array (String × (CheckM Unit)) := #[
    ("F4 Take substituted continuation and term", do
      let goal ← context.readWritten "Exists (fun n : Nat => n = n)" (some (.sort .zero))
      let proof : Proof := .take "Nat.zero" <| .have false {} `h "Nat.zero = Nat.zero"
        (.term "Eq.refl Nat.zero") (.show {} "Nat.zero = Nat.zero" (.term "h"))
      let checked ← checkProducedControlProof context proof goal
      let expected ← context.readLeanTerm "Rule.take Nat.zero (Rule.note (Eq.refl Nat.zero) (fun h => h))" (some goal)
      unless sameTerm checked.term expected do throwError "Take term differs from printed rule"
      let some entry := (← get).judgments.find? (fun j => j.rule == "Have")
        | throwError "missing continuation judgment"
      let formula ← context.readWritten "Nat.zero = Nat.zero" (some (.sort .zero))
      unless sameTerm entry.goal formula do throwError "Take continuation was not substituted"),
    ("F5 Split exposed goal", do
      let goal ← context.readWritten "conjunction" (some (.sort .zero))
      let checked ← checkProducedControlProof context (.split #[(`left, doneTrue), (`right, doneTrue)]) goal
      let expected ← context.readLeanTerm
        "@Rule.note True (And True True) True.intro (fun left => @Rule.note True (And True True) True.intro (fun right => And.intro left right))" (some goal)
      unless sameTerm checked.term expected do throwError "Split term differs from printed rule"),
    ("F6a J-App polymorphic result", do
      let goal ← context.readWritten "Nat.zero = Nat.zero" (some (.sort .zero))
      let c := { context with
        interface := { interface with closers := #[{ name := `evidence, theory := #[] }] },
        leaves := #[{ path := #[0], term := Lean.mkConst ``Nat },
          { path := #[2], term := Lean.mkConst ``True.intro }] }
      let checked ← checkProducedJustification c (.app (.label ``poly) #[.term "Nat.zero", .closer `evidence #[]]) goal
      let expected ← context.readLeanTerm "poly Nat.zero True.intro" (some goal)
      unless sameTerm checked.term expected do throwError "polymorphic application differs"),
    ("F6b J-App without closer", do
      let _ ← checkProducedJustification context (.app (.label ``identity) #[.term "True.intro"]) truth),
    ("F6e J-App supplied polymorphic data", do
      let goal ← context.readWritten "Nat.zero = Nat.zero" (some (.sort .zero))
      let _ ← checkProducedJustification context
        (.app (.label ``explicitPoly) #[.supplied (Lean.mkConst ``Nat), .term "Nat.zero"]) goal),
    ("F6f J-App recorded polymorphic data hole", do
      let goal ← context.readWritten "Nat.zero = Nat.zero" (some (.sort .zero))
      let c := { context with leaves := #[{ path := #[0], term := Lean.mkConst ``Nat }] }
      let _ ← checkProducedJustification c (.app (.label ``explicitPoly) #[.hole, .term "Nat.zero"]) goal),
    ("F6g J-App closer fixes universe", do
      let witness := mkApp2 (Lean.mkConst ``Nonempty.intro [.succ .zero])
        (Lean.mkConst ``PUnit [.succ .zero]) (Lean.mkConst ``PUnit.unit [.succ .zero])
      let c := { context with
        interface := { interface with closers := #[{ name := `evidence, theory := #[] }] },
        leaves := #[{ path := #[0], term := witness }] }
      let _ ← checkProducedJustification c (.app (.label ``proofPoly) #[.closer `evidence #[]]) truth),
    ("F6h J-App supplied closer fixes universe", do
      let witness := mkApp2 (Lean.mkConst ``Nonempty.intro [.succ .zero])
        (Lean.mkConst ``PUnit [.succ .zero]) (Lean.mkConst ``PUnit.unit [.succ .zero])
      let c := { context with
        interface := { interface with closers := #[{ name := `evidence, theory := #[] }] },
        leaves := #[{ path := #[0], term := witness }] }
      let _ ← checkProducedJustification c (.app (.label ``proofPoly) #[.closerSupplied `evidence #[]]) truth),
    ("F6c closer theory must be a subset", do
      let c := { context with leaves := #[{ path := #[], term := Lean.mkConst ``outside }] }
      refuses "closer theory outside item signature" (checkProducedJustification c (.closer `evidence #[]) truth)),
    ("F6d enclosing result keeps item signature", do
      refuses "constant outside signature" (result context truth (Lean.mkConst ``outside) (({} : Signature).insert ``outside))),
    ("F7 tuple exact arity", do
      let goal ← context.readWritten "True ∧ True ∧ True" (some (.sort .zero))
      refuses "wrong number of tuple fields" <| checkProducedJustification context
        (.tuple #[.term "True.intro", .term "True.intro", .term "True.intro"]) goal
      let _ ← checkProducedJustification context
        (.tuple #[.term "True.intro", .justification (.tuple #[.term "True.intro", .term "True.intro"])]) goal),
    ("F8 equation above skips definition equation", do
      let equation ← context.readWritten "Nat.zero = Nat.zero" (some (.sort .zero))
      let (ctx, prior) ← addVariable {} `prior equation
      let (ctx, owner) ← addDefinition ctx `d (Lean.mkConst ``Nat) (mkNatLit 1)
      let definitionEquation ← withTelescope ctx <| mkAppM ``Eq #[owner, mkNatLit 1]
      let (ctx, mark) ← addVariable ctx `d_def definitionEquation
      let marks := ({} : FVarIdSet).insert mark.fvarId!
      let term ← Surface.operation interface signature ctx marks "(id : Nat → Nat)" equation
      unless (freeVars term).contains prior.fvarId! && !(freeVars term).contains mark.fvarId! do
        throwError "operation selected definition equation") ]
  let mut failed := false
  for (name, action) in controls do
    try
      let _ ← action.run { environments := #[(signature, ambient)] }
      logInfo m!"{name}: passed"
    catch error =>
      failed := true
      logError m!"{name}: {error.toMessageData}"
  if failed then throwError "conformance controls failed"

#conformance_controls
end ArtaCore.ConformanceTests
