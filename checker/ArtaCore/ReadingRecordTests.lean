import ArtaCore.Checker

/-! Written readings cannot receive expression data from universe records.
The forged witnesses below are kernel-valid: refusal must come from reading the
written source and from the closer rules, rather than proof-term ill-typing. -/
set_option autoImplicit false
namespace ArtaCore.ReadingRecordTests
open Lean Meta Elab Term Command

theorem wrapper (_h : True) : True := True.intro
theorem proofLock (h : True) (_equation : h = True.intro) : True := h
class Marker (A : Type) : Prop where valid : True
instance instMarkerNat : Marker Nat := ⟨True.intro⟩
instance instMarkerPUnit : Marker PUnit := ⟨True.intro⟩
instance unitZero : OfNat PUnit 0 := ⟨PUnit.unit⟩
theorem secretLemma : Marker PUnit := instMarkerPUnit
attribute [instance] secretLemma
theorem useZero {A : Type} (_x : A) [Marker A] : True := True.intro
/-- Phantom universe parameters are kernel-valid even though the ordinary
declaration elaborator refuses unused parameters on inductive declarations. -/
elab "#phantom_pick_fixture" : command => liftCoreM do
  let name := `ArtaCore.ReadingRecordTests.Pick
  let type := Expr.forallE `A (.sort (.succ .zero)) (.sort (.succ .zero)) .default
  let ctor := Expr.forallE `A (.sort (.succ .zero))
    (.forallE `val (Lean.mkConst ``Nat) (mkApp (Lean.mkConst name [.param `u]) (.bvar 1)) .default) .implicit
  addDecl (.inductDecl [`u] 1 [{name, type, ctors := [{name := name ++ `mk, type := ctor}]}] false)
  compileDecls #[name]
  -- This host class registry treats u as an input. Inferring output universes
  -- from a phantom parameter would test a different instance-resolution state.
  setEnv <| classExtension.addEntry (log := .decl name) (← getEnv)
    {name, outParams := #[], outLevelParams := #[]}

#phantom_pick_fixture
instance pickZero : Pick.{0} Nat := Pick.mk 0
instance pickOne : Pick.{1} Nat := Pick.mk 1
noncomputable def chosen.{u} {A : Type} (_x : A) [p : Pick.{u} A] : Nat :=
  @Pick.rec A (fun _ => Nat) (fun val => val) p
theorem negativeInt : (0 : Int) - 1 < 0 := by decide

private def reading (source : String) (term : Expr) : RecordedReading :=
  {source, levels := constantUniverseVectors term}

elab "#reading_record_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots : NameSet := {``True, ``True.intro, ``Nat, ``Nat.zero, ``Int,
    ``negativeInt, ``wrapper, ``proofLock, ``useZero, ``instMarkerNat, ``instMarkerPUnit,
    ``secretLemma, ``unitZero, ``pickZero, ``pickOne, ``chosen, ``Eq, ``Eq.refl,
    ``And, ``And.intro, ``Exists, ``Exists.intro, ``Rule.note, ``Rule.take,
    ``Rule.choose, ``instOfNatNat, ``OfNat.ofNat, ``instLTNat, ``instSubNat}
  let signature ← match closure ambient roots with
    | .ok value => pure value
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_» |>.insert `«term_-_» |>.insert `«term_<_»,
    closers := #[{name := `evidence, theory := #[]}] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let zero := Lean.mkConst ``Nat.zero
  let base : Context := {interface, signature, telescope := {}, leaves := #[]}
  let withRecord := fun source term => {base with readingInstances := #[reading source term]}
  let native ← (readLeanTerm interface signature {} "0 - 1 < 0" (some (.sort .zero))).run' {}
  unless (constants native).contains ``Nat && !(constants native).contains ``Int do
    throwError "numeral control did not default to Nat"
  let intFormula ← (readLeanTerm interface signature {} "(0 : Int) - 1 < 0" (some (.sort .zero))).run' {}
  let chosenSource := "chosen 0 = 0"
  let nativePick ← (readLeanTerm interface signature {} chosenSource (some (.sort .zero))).run' {}
  unless (constants nativePick).contains ``pickOne do
    throwError "instance control did not natively choose pickOne"
  let forgedPick ← (readLeanTerm interface signature {} "@chosen.{0} Nat 0 pickZero = 0"
    (some (.sort .zero))).run' {}
  let reflZero := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) nat zero
  let _ ← (typed ambient signature {} reflZero forgedPick).run {}
  let unitWitness ← (readLeanTerm interface signature {} "@useZero PUnit 0 secretLemma"
    (some truth)).run' {}
  let secretWitness ← (readLeanTerm interface signature {} "@useZero PUnit 0 secretLemma"
    (some truth)).run' {}
  let nativeUnit ← (readLeanTerm interface signature {} "useZero 0" (some truth)).run' {}
  unless (constants nativeUnit).contains ``instMarkerNat do
    throwError "closer control did not natively choose Nat"
  let andGoal := mkApp2 (Lean.mkConst ``And) truth truth
  let truthEquation := mkApp3 (Lean.mkConst ``Eq [.zero]) truth evidence evidence
  let truthReflexivity := mkApp2 (Lean.mkConst ``Eq.refl [.zero]) truth evidence
  let lockedTruth := mkApp2 (Lean.mkConst ``proofLock) evidence truthReflexivity
  let _ ← (typed ambient signature {} truthReflexivity truthEquation).run {}
  let _ ← (typed ambient signature {} lockedTruth truth).run {}
  let existsGoal := mkApp2 (Lean.mkConst ``Exists [.succ .zero]) nat
    (.lam `n nat truth .default)
  for (source, native, goal) in #[("Eq.refl (_ : True)", truthReflexivity, truthEquation),
      ("proofLock _ (Eq.refl True.intro)", lockedTruth, truth)] do
    let checked ← (checkJustification (withRecord source native) (.term source) goal).run' {}
    unless sameTerm checked.term native do throwError "native proof placeholder changed the reading"
    logInfo m!"READING_RECORD_NATIVE_PLACEHOLDER_ACCEPTED: {source}"
  let controls : Array (String × CheckM Unit) := #[
    ("U1/J-Term-proof-hole", do
      let _ ← checkJustification (withRecord "_" evidence) (.term "_") truth),
    ("U1/A-Term-application-proof-hole", do
      let c := {withRecord "_" evidence with
        constantInstances := #[{path := #[], name := ``wrapper, levels := []}]}
      let _ ← checkJustification c (.app (.label ``wrapper) #[.term "_"]) truth),
    ("U1/A-Term-tuple-proof-hole", do
      let c := {withRecord "_" evidence with
        constantInstances := #[{path := #[], name := ``And.intro, levels := []}]}
      let _ ← checkJustification c (.tuple #[.term "_", .supplied evidence]) andGoal),
    ("U1/Show-formula-hole", do
      let _ ← checkProof (withRecord "_" truth) (.show {} "_" (.supplied evidence)) truth),
    ("U1/Have-formula-hole", do
      let c := {withRecord "_" truth with
        constantInstances := #[{path := #[], name := ``Rule.note, levels := []}]}
      let _ ← checkProof c (.have true {} `h "_" (.supplied evidence)
        (.show {} (.supplied truth) (.supplied evidence))) truth),
    ("U1/Let-domain-hole", do
      let goal := Expr.forallE `x nat truth .default
      let _ ← checkProof (withRecord "_" nat) (.let `x "_"
        (.show {} (.supplied truth) (.supplied evidence))) goal),
    ("U1/Take-witness-hole", do
      let c := {withRecord "_" zero with
        constantInstances := #[{path := #[], name := ``Rule.take, levels := [.succ .zero]}]}
      let _ ← checkProof c (.take "_" (.show {} (.supplied truth) (.supplied evidence))) existsGoal),
    ("U1/LetDef-definiens-hole", do
      let c := {withRecord "_" zero with constantInstances := #[
        {path := #[], name := ``Eq, levels := [.succ .zero]},
        {path := #[], name := ``Eq.refl, levels := [.succ .zero]},
        {path := #[], name := ``Rule.note, levels := []}]}
      let _ ← checkProof c (.letDef `x "_"
        (.show {} (.supplied truth) (.supplied evidence))) truth),
    ("U2.1/numeral-carrier", do
      let c := withRecord "0 - 1 < 0" intFormula
      let _ ← checkProof c (.show {} "0 - 1 < 0" (.supplied (Lean.mkConst ``negativeInt))) intFormula),
    ("U2.2/polymorphic-instance", do
      let c := withRecord chosenSource forgedPick
      let _ ← checkProof c (.show {} (.text chosenSource) (.supplied reflZero)) forgedPick),
    ("U2.3/closer-shrunk-results", do
      let c := {withRecord "useZero 0" unitWitness with
        interface := {interface with base := signature.erase ``instMarkerNat},
        leaves := #[{path := #[], term := evidence}]}
      let _ ← checkJustification c (.closer `evidence #["useZero 0"]) truth),
    ("U2.3/closer-smuggled-secret", do
      let c := {withRecord "useZero 0" secretWitness with
        interface := {interface with base := signature.erase ``secretLemma},
        leaves := #[{path := #[], term := secretWitness}]}
      let _ ← checkJustification c (.closer `evidence #["useZero 0"]) truth)
  ]
  let mut accepted : Nat := 0
  for (label, action) in controls do
    let saved ← Term.saveState
    let failure ← try let _ ← action.run {}; pure none
      catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none =>
      accepted := accepted + 1
      logError m!"READING_RECORD_FALSE_ACCEPTANCE/{label}"
    | some message =>
      let expected := if label.startsWith "U1/" then "unresolved written term"
        else if label.startsWith "U2.1/" then "Show states a different goal"
        else if label.startsWith "U2.2/" then "wrong recorded reading"
        else "wrong number of recorded universe levels for Nat"
      unless (message.splitOn expected).length > 1 do
        throwError "{label}: expected refusal `{expected}`, got `{message}`"
      logInfo m!"READING_RECORD_REFUSED/{label}: {message}"
  unless accepted == 0 do throwError "{accepted}/{controls.size} false acceptances"
  logInfo m!"READING_RECORD_CONTROLS_PASSED: {controls.size}"

#reading_record_controls
end ArtaCore.ReadingRecordTests
