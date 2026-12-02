import ArtaCore.ControlFuzzer

/-! Positive controls for the premise shapes left open by Appendix B of the
premise checks. Every control independently replays its artifact with fixed leaves. -/
set_option autoImplicit false
namespace ArtaCore.PremiseShapeControls
open Lean Meta Elab Term Command

def Natural : Type := Nat
def Wrapped (formula : Prop) : Prop := formula
def Dependent (_proof : True) : Prop := True
def globalNat : Nat := Nat.zero
theorem globalNatEquation : globalNat = Nat.zero := rfl
theorem identityTrue (fact : True) : True := fact
theorem trailingTrue (fact : True) {formula : Prop} : formula → True := fun _ => fact

structure ThreeFacts : Prop where
  first : True
  second : True
  third : True

theorem numericEliminate.{u} (A : Type u) (n : A) (C : Prop)
    (minor : C) (_major : n = n) : C := minor

private def doneTrue : Proof := .show {} "True" (.term "True.intro")

private def cite (name : Name) : Reason := { results := .only #[name] }

private def tupleGoal : String := "Exists (fun _ : Nat => True)"

elab "#premise_extended_sweep" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``True, ``True.intro, ``False, ``False.elim,
    ``Nat, ``Eq, ``Eq.refl, ``Exists, ``Exists.intro, ``And, ``And.intro,
    ``Natural, ``Wrapped, ``Dependent, ``globalNat, ``globalNatEquation,
    ``identityTrue, ``trailingTrue, ``ThreeFacts, ``numericEliminate,
    ``instOfNatNat, ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_» |>.insert `«term‹_›»
      |>.insert `«term∃_,_»,
    equations := #[( ``globalNat, #[``globalNatEquation])],
    closers := #[{name := `evidence, theory := #[]}],
    eliminators := #[
      {name := ``False.elim, cases := #[], positions := #[0, 1]},
      {name := ``numericEliminate, cases := #[(`one, 0)], positions := #[0, 1, 2, 3, 4]}] }
  let truth := Lean.mkConst ``True
  let truthProof := Lean.mkConst ``True.intro
  let zero := Lean.mkConst ``Nat.zero
  let zeroEquation := mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) (Lean.mkConst ``Nat) zero
  let controls : Array (String × String × Proof × Array Leaf) := #[
    ("J-App/fact head", "True → (True → True) → True",
      .suppose `h "True" <| .suppose `f "True → True" <|
      .show {} "True" (.app (.label `f) #[.term "h"]), #[]),
    ("J-App/ordinary trailing implicit", "True → True",
      .show {} "True → True" (.app (.label ``trailingTrue) #[.term "True.intro"]),
      #[{path := #[0, 1], term := truth}]),
    ("J-Tuple/zero fields", "True", .show {} "True" (.tuple #[]), #[]),
    ("J-Tuple/A-Closer direct proof", tupleGoal,
      .show {} tupleGoal (.tuple #[.term "Nat.zero", .closer `evidence #[]]),
      #[{path := #[0, 1], term := truthProof}]),
    ("J-Tuple/A-Just application", tupleGoal,
      .show {} tupleGoal (.tuple #[.term "Nat.zero",
        .justification (.app (.label ``identityTrue) #[.term "True.intro"])]), #[]),
    ("O-Just/this reference", "True → True",
      .suppose `h "True" <| .show {facts := .only #[.this]} "True" (.term "this"), #[]),
    ("O-Just/formula reference", "True → True",
      .suppose `h "True" <| .show {facts := .only #[.formula "True"]}
        "True" (.term "‹True›"), #[]),
    ("O-Just/result citation", "True",
      .show (cite ``identityTrue) "True" (.term "identityTrue True.intro"), #[]),
    ("O-Just/global definition direct", "globalNat = globalNat",
      .show (cite ``globalNat) "globalNat = globalNat" (.term "Eq.refl globalNat"), #[]),
    ("O-Just/global definition equation", "True",
      .show (cite ``globalNat) "True"
        (.term "Rule.note globalNatEquation (fun _ => True.intro)"), #[]),
    ("O-Just/local definition direct", "True",
      .letDef `n "Nat.zero" <| .show (cite `n) "True"
        (.term "(fun _ : Nat => True.intro) n"), #[]),
    ("O-Block/result citation", "True",
      .show (cite ``identityTrue) "True"
        (.block <| .show {} "True" (.term "identityTrue True.intro")), #[]),
    ("O-Block/global definition direct", "globalNat = globalNat",
      .show (cite ``globalNat) "globalNat = globalNat"
        (.block <| .show {} "globalNat = globalNat" (.term "Eq.refl globalNat")), #[]),
    ("O-Block/global definition equation", "True",
      .show (cite ``globalNat) "True"
        (.block <| .show {} "True" (.term "Rule.note globalNatEquation (fun _ => True.intro)")), #[]),
    ("O-Block/local definition direct", "True",
      .letDef `n "Nat.zero" <| .show (cite `n) "True"
        (.block <| .show {} "True" (.term "(fun _ : Nat => True.intro) n")), #[]),
    ("Let/convertible domain", "∀ n : Nat, True",
      .let `n "Natural" doneTrue, #[]),
    ("Suppose/dependent convertible domain", "∀ h : True, Dependent h",
      .suppose `h "Wrapped True" doneTrue, #[]),
    ("Choose/witness used without chosen fact", "True",
      .choose {} `chosen "Nat" `unused "True"
        (.tuple #[.term "Nat.zero", .term "True.intro"])
        (.show {} "True" (.term "(fun _ : Nat => True.intro) chosen")), #[]),
    ("Take/convertible predicate domain", "@Exists Nat (fun _ : Natural => True)",
      .take "Nat.zero" doneTrue, #[]),
    ("LetDef/direct definition citation", "True",
      .letDef `defined "Nat.zero" <| .show (cite `defined) "True"
        (.term "(fun _ : Nat => True.intro) defined"), #[]),
    ("Split/three fields", "ThreeFacts",
      .split #[(`first, doneTrue), (`second, doneTrue), (`third, doneTrue)], #[]),
    ("Cases/zero arms", "False → True",
      .suppose `impossible "False" <|
      .cases #[] ``False.elim #[] (some ({}, .term "impossible")) #[], #[]),
    ("Cases/closer side and dependent numeric parameter", "True",
      .cases #[] ``numericEliminate #["Nat", "0"]
        (some ({}, .closer `evidence #["Eq.refl (Nat.zero)"]))
        #[(`one, #[], doneTrue)], #[{path := #[0], term := zeroEquation}])]
  let mut failures : Nat := 0
  for (name, source, proof, leaves) in controls do
    let saved ← Term.saveState
    let outcome ← try
      let context : ArtaCore.Context := {
        interface, signature, telescope := {}, leaves, recordDerivation := true }
      let ((goal, value, context), production) ← (do
        -- Headings are compiled Lean declarations, rather than stated inputs
        -- inside the proof. A dependent heading may bind its own proof argument.
        let sourceTree ← match Parser.runParserCategory ambient `term source with
          | .ok sourceTree => pure sourceTree
          | .error message => throwError "{message}"
        let goal ← elabTermAndSynthesize sourceTree (some (.sort .zero))
        let goal ← requireUniverseInstance goal
        typed ambient signature {} goal (.sort .zero)
        let context ← produceContext context (fun c => checkProof c proof goal)
        let checked ← checkProof context proof goal
        pure (goal, checked.term, context) : CheckM (Expr × Expr × Context)).run {}
      let (_, replay) ← (do
        let accepted ← checkControlArtifact context proof goal goal value
        typed ambient signature {} accepted.term goal
        : CheckM Unit).run {}
      pure (Except.ok (production.kernelCalls + replay.kernelCalls) : Except String Nat)
    catch error => pure (.error (← error.toMessageData.toString))
    saved.restore
    match outcome with
    | .ok calls => logInfo m!"PREMISE_SWEEP_PASSED: {name} ({calls} kernel calls)"
    | .error message =>
      failures := failures + 1
      logError m!"PREMISE_SWEEP_FAILED: {name}: {message}"
  if failures > 0 then throwError "{failures}/{controls.size} extended sweep controls failed"
  logInfo m!"PREMISE_SWEEP_ALL_PASSED: {controls.size}"

#premise_extended_sweep
end ArtaCore.PremiseShapeControls
