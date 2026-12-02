import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.InterfacePremiseTests
open Lean Meta Elab Term Command

class MyProp (A : Type) : Prop where
  valid : True
instance instMyPropNat : MyProp Nat := ⟨True.intro⟩
theorem useZero {A : Type} (_x : A) [MyProp A] : True := True.intro
theorem wrapper (_h : True) : True := True.intro
def Through (_h : True) : Prop := True
theorem dependentWrapper (h : True) (_proof : Through h) : True := True.intro
theorem eliminate.{u} (A : Sort u) (C : A → Prop) (minor : ∀ y, C y)
    (x : A) (_major : x = x) : C x := minor x
theorem eliminatePair.{u} (A : Sort u) (C : A → Prop) (minor : ∀ y, C y)
    (x : A) (_major : And (x = x) (x = x)) : C x := minor x
theorem natEliminate (n : Nat) (C : Prop) (minor : C) (_major : n = n) : C := minor
theorem explode (h : False) : ∀ {P : Prop}, P := fun {_} => False.elim h
set_option linter.checkUnivs false in
def maxNat.{u,v} (_A : Type (max u v)) : Nat := Nat.zero

/-- The kernel admits phantom level parameters even though declaration
elaboration normally removes them. -/
elab "#premise_fixtures" : command => liftCoreM do
  addDecl (.defnDecl {
    name := `ArtaCore.InterfacePremiseTests.phantomNat, levelParams := [`u],
    type := Lean.mkConst ``Nat, value := Lean.mkConst ``Nat.zero,
    hints := .regular 0, safety := .safe })

#premise_fixtures

private def expectRefusal (message : String) (action : CheckM Unit) : CheckM Unit := do
  let saved ← Term.saveState
  let failure ← try action; pure none catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  match failure with
  | some failure =>
    unless (failure.splitOn message).length > 1 do throwError "wrong refusal: {failure}"
  | none => throwError "false acceptance: expected {message}"

elab "#premise_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``True, ``True.intro, ``False, ``False.elim,
    ``Nat, ``instOfNatNat, ``Eq, ``Eq.refl, ``And, ``And.intro, ``Exists, ``PUnit,
    ``MyProp, ``instMyPropNat, ``useZero, ``wrapper, ``Through, ``dependentWrapper,
    ``eliminate, ``eliminatePair, ``natEliminate, ``explode, ``phantomNat, ``maxNat,
    ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature.erase ``instMyPropNat, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_» |>.insert `«term‹_›» |>.insert `«term∃_,_» ,
    closers := #[{name := `evidence, theory := #[]}],
    eliminators := #[
      {name := ``eliminate, cases := #[(`one, 1)], positions := #[0, 1, 2, 3, 4]},
      {name := ``eliminatePair, cases := #[(`one, 1)], positions := #[0, 1, 2, 3, 4]},
      {name := ``natEliminate, cases := #[(`one, 0)], positions := #[0, 1, 2, 3]}] }
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let ((telescope, hFalse, x, _h), _) ← (do
    let (ctx, hFalse) ← addVariable {} `hFalse (Lean.mkConst ``False)
    let (ctx, x) ← addVariable ctx `x nat
    let equation := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) nat x x
    let (ctx, h) ← addVariable ctx `h equation
    pure (ctx, hFalse, x, h) : CheckM (Telescope × Expr × Expr × Expr)).run {}
  let context : Context := {interface, signature, telescope, leaves := #[]}
  let validWitness := mkApp3 (Lean.mkConst ``useZero) nat (Lean.mkConst ``Nat.zero)
    (Lean.mkConst ``instMyPropNat)
  -- An independent kernel measurement establishes that the synthesized-instance
  -- witness itself is legal; the closer's occurrence condition is separate.
  let _ ← (typed ambient signature telescope validWitness truth).run {}
  let withWitness := fun path term => {context with leaves := #[{path, term}]}
  let casesProof := fun elim side => Proof.cases #[`x] elim #["Nat"] (some ({}, side))
    #[(`one, #[`y], .show {} "True" (.term "True.intro"))]
  let equation := mkApp3 (Lean.mkConst ``Eq [.succ .zero]) nat x x
  let quantified := Expr.forallE `Q (.sort .zero) (.bvar 0) .implicit
  let controls : Array (String × CheckM Unit) := #[
    ("N1 omit synthesized result refused", expectRefusal "cited result or definition does not occur" do
      let _ ← checkProducedJustification (withWitness #[0] evidence)
        (.app (.label ``wrapper) #[.closer `evidence #["useZero 0"]]) truth),
    ("N1 use synthesized result accepted", do
      let _ ← checkProducedJustification (withWitness #[0] validWitness)
        (.app (.label ``wrapper) #[.closer `evidence #["useZero 0"]]) truth),
    ("N1 completed domain/bracket accepted", do
      let _ ← checkProducedJustification (withWitness #[1] validWitness)
        (.app (.label ``dependentWrapper) #[.term "useZero 0", .closer `evidence #[]]) truth),
    ("N1 completed domain carries synthesized fact", do
      let (ctx, fact) ← addVariable telescope `localInstance (mkApp (Lean.mkConst ``MyProp) nat)
      let ctx := ctx.setBinderInfo fact.fvarId! .instImplicit
      let localWitness := mkApp3 (Lean.mkConst ``useZero) nat (Lean.mkConst ``Nat.zero) fact
      typed ambient signature ctx localWitness truth
      let locals := ctx.foldl (init := #[]) fun values declaration => values.push declaration.toExpr
      let c := {context with telescope := ctx, leaves := #[{path := #[1], term := localWitness.abstract locals}]}
      let checked ← checkProducedJustification c (.app (.label ``dependentWrapper)
        #[.term "useZero 0", .closer `evidence #[]]) truth
      unless (freeVars checked.term.getAppArgs[0]!).contains fact.fvarId! do
        throwError "host did not synthesize the local fact in the domain"),
    ("N2 Cases block side", do
      let _ ← checkProducedControlProof context (casesProof ``eliminate
        (.block (.show {} "x = x" (.term "h")))) truth),
    ("N2 Cases tuple side", do
      let _ ← checkProducedControlProof context (casesProof ``eliminatePair
        (.tuple #[.term "h", .term "h"])) truth),
    ("N3 explode recorded trailing implicit", do
      let c := {context with leaves := #[{path := #[0], term := .bvar 2},
        {path := #[1], term := quantified}]}
      let checked ← checkProducedJustification c (.app (.label ``explode) #[.closer `evidence #["hFalse"]]) quantified
      let fixed := mkApp2 (Lean.mkConst ``explode) hFalse quantified
      typed ambient signature telescope fixed quantified
      unless sameTerm fixed checked.term do throwError "trailing implicit was not consumed"),
    ("N3 explicit universe J-Term", do
      let _ ← checkProducedJustification context (.term "@Eq.refl.{1} Nat x") equation)
  ]
  let mut controls := controls
  for source in #["phantomNat.{0}", "maxNat.{1,0} (Type 0)"] do
    let formula := s!"{source} = {source}"
    controls := controls ++ #[
      (s!"N3/{source}/Have", do
        let p := Proof.have true {} `unused formula (.term s!"Eq.refl ({source})")
          (.show {} "True" (.term "True.intro"))
        let _ ← checkProducedControlProof context p truth),
      (s!"N3/{source}/Show", do
        let goal ← context.readLeanTerm formula
        let _ ← checkProducedControlProof context (.show {} formula (.term s!"Eq.refl ({source})")) goal),
      (s!"N3/{source}/Suffices", do
        let p := Proof.suffices {} formula
          (.block (.suppose `q formula (.show {} "True" (.term "True.intro"))))
          (.show {} formula (.term s!"Eq.refl ({source})"))
        let _ ← checkProducedControlProof context p truth),
      (s!"N3/{source}/Let", do
        -- Let requires data: use a function type containing the formula.
        let dataDomain := s!"Eq ({source}) ({source}) → Nat"
        let goal ← context.readLeanTerm s!"∀ _ : ({dataDomain}), True"
        let _ ← checkProducedControlProof context (.let `f dataDomain (.show {} "True" (.term "True.intro"))) goal),
      (s!"N3/{source}/Suppose", do
        let goal ← context.readLeanTerm s!"({formula}) → True"
        let _ ← checkProducedControlProof context (.suppose `q formula (.show {} "True" (.term "True.intro"))) goal),
      (s!"N3/{source}/Choose domain", do
        let dataDomain := s!"Eq ({source}) ({source}) → Nat"
        let p := Proof.choose {} `chosen dataDomain `proof "chosen = chosen"
          (.tuple #[.term "fun _ => Nat.zero", .term "Eq.refl _"])
          (.show {} "True" (.term s!"(fun _ : ({dataDomain}) => True.intro) chosen"))
        let _ ← checkProducedControlProof context p truth),
      (s!"N3/{source}/Choose formula", do
        let p := Proof.choose {} `chosen "Nat" `proof s!"chosen = {source}"
          (.tuple #[.term source, .term s!"Eq.refl ({source})"])
          (.show {} "True" (.term "(fun _ : Nat => True.intro) chosen"))
        let _ ← checkProducedControlProof context p truth),
      (s!"N3/{source}/Take", do
        let goal ← context.readLeanTerm "Exists (fun _ : Nat => True)"
        let _ ← checkProducedControlProof context (.take source (.show {} "True" (.term "True.intro"))) goal),
      (s!"N3/{source}/LetDef", do
        let _ ← checkProducedControlProof context (.letDef `value source (.show {} "True" (.term "True.intro"))) truth),
      (s!"N3/{source}/quotation J-Term", do
        let formulaTerm ← context.readLeanTerm formula
        let (ctx, _) ← addVariable telescope `quoted formulaTerm
        let c := {context with telescope := ctx}
        let _ ← checkProducedJustification c (.term s!"‹{formula}›") formulaTerm),
      (s!"N3/{source}/quotation A-Term", do
        let formulaTerm ← context.readLeanTerm formula
        let (ctx, _) ← addVariable telescope `quoted formulaTerm
        let c := {context with telescope := ctx}
        let goal ← c.readLeanTerm "Exists (fun _ : Nat => True)"
        let _ ← checkProducedJustification c (.tuple #[.term s!"(fun _ => Nat.zero) ‹{formula}›", .term "True.intro"]) goal),
      (s!"N3/{source}/J-Term", do
        let goal ← context.readLeanTerm formula
        let _ ← checkProducedJustification context (.term s!"Eq.refl ({source})") goal),
      (s!"N3/{source}/Cases parameter", do
        let _ ← checkProducedControlProof context (.cases #[] ``natEliminate #[.text source]
          (some ({}, .term s!"Eq.refl ({source})"))
          #[(`one, #[], .show {} "True" (.term "True.intro"))]) truth)
    ]
  let mut failures : Nat := 0
  for (name, action) in controls do
    let saved ← Term.saveState
    let failure ← try let _ ← action.run {}; pure none
      catch error => pure (some (← error.toMessageData.toString))
    saved.restore
    match failure with
    | none => logInfo m!"PREMISE_PASSED: {name}"
    | some error =>
      failures := failures + 1
      logError m!"PREMISE_FAILED: {name}: {error}"
  if failures > 0 then throwError "{failures}/{controls.size} premise controls failed"
  logInfo m!"PREMISE_ALL_PASSED: {controls.size}"

#premise_controls
end ArtaCore.InterfacePremiseTests
