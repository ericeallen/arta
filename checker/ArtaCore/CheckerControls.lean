import ArtaCore.ControlFuzzer

/-!
# Rules of the core language that no other control tries

`ArtaCore/Checker.lean` must refuse each proof below, for the rule that its label names. The interface
is a small one, as in `ArtaCore/RuleTests.lean`. The one proof that keeps every rule must pass, so that
its neighbors are refused for what they change.
-/

set_option autoImplicit false
namespace ArtaCore.CheckerControls
open Lean Meta Elab Term Command

theorem dataArgument (_n : Nat) : True := True.intro
theorem proofArgument (_h : True) : True := True.intro
theorem outsideResult : True := True.intro
theorem polymorphic (_A : Type) (C : Prop) (minor : C) : C := minor
theorem natCases (C : Nat → Prop) (zero : C 0) (succ : ∀ n, C (n + 1)) (n : Nat) : C n :=
  match n with | 0 => zero | k + 1 => succ k
def namedWitness : Prop := ∃ n : Nat, n = 0
def truth : Prop := True

/-- The checker must refuse what `action` asks, or with `passes` take it. -/
private def control (label : String) (action : CheckM Result) (passes := false) : CheckM Unit := do
  let before ← get
  let reason? ← try
    let _ ← action
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  set before
  match reason?, passes with
  | none, true => logInfo m!"CHECKER_CONTROL/{label}: accepted"
  | some reason, false => logInfo m!"CHECKER_CONTROL/{label}: refused: {(reason.splitOn "\n").head!}"
  | none, false => logError m!"CHECKER_CONTROL_FAILED/{label}: accepted"
  | some reason, true => logError m!"CHECKER_CONTROL_FAILED/{label}: refused: {reason}"

private def readType (source : String) : TermElabM Expr := do
  let .ok s := Parser.runParserCategory (← getEnv) `term source | throwError "goal parse failed: {source}"
  instantiateMVars (← elabTermAndSynthesize s (some (.sort .zero)))

private def doneTrue : Proof := .show {} "True" (.term "True.intro")

elab "#checker_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := ([``True, ``False, ``Not, ``Nat, ``Bool, ``And, ``Exists, ``id, ``OfNat.ofNat, ``instOfNatNat,
    ``dataArgument, ``proofArgument, ``polymorphic, ``natCases, ``truth, ``instHAdd, ``instAddNat, ``HAdd.hAdd,
    ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take] : List Name).foldl (·.insert ·) {}
  let sig ← match closure ambient roots with | .ok s => pure s | .error e => throwError "{e}"
  let i : Interface := {
    ambient, signature := sig, base := sig, results := sig, rawKinds := rootRawKinds.insert `«term¬_» |>.insert `«term_=_»
    closers := #[{ name := `evidence, theory := #[] }]
    eliminators := #[
      { name := ``polymorphic, cases := #[(`minor, 0)], positions := #[0, 1, 2], hasMajor := false },
      { name := ``natCases, cases := #[(`zero, 0), (`succ, 1)], positions := #[0, 1, 2, 3], hasMajor := false }] }
  let c : Context := { interface := i, signature := sig, telescope := {}, leaves := #[] }
  let trueGoal := Lean.mkConst ``True
  let nat := Lean.mkConst ``Nat
  let proof (label : String) (p : Proof) (goal : String) (passes := false) : CheckM Unit := do
    control label (checkProducedProof c p (← readType goal)) passes
  let leaf (term : Expr) (path : Array Nat) : Leaf := { path, term }
  let app (label : String) (c : Context) (j : Justification) (goal : Expr) : CheckM Unit := do
    control label (checkJustification c j goal)
  let instance_ (name : Name) : Array ConstantInstance := #[{ path := #[], name, levels := [] }]
  let (_, _) ← (do
    -- The arguments and the head of an application (J-App)
    app "a hole supplies a proof" { c with leaves := #[leaf (Lean.mkConst ``True.intro) #[0]], constantInstances := instance_ ``proofArgument }
      (.app (.label ``proofArgument) #[.hole]) trueGoal
    app "a closer supplies data" { c with leaves := #[leaf (Lean.mkConst ``Nat.zero) #[0]], constantInstances := instance_ ``dataArgument }
      (.app (.label ``dataArgument) #[.closer `evidence #[]]) trueGoal
    app "a justification is an ordinary argument" { c with constantInstances := instance_ ``proofArgument }
      (.app (.label ``proofArgument) #[.justification (.term "True.intro")]) trueGoal
    app "an eliminator is cited as a result" c
      (.app (.label ``polymorphic) #[.term "Nat", .term "True", .term "True.intro"]) trueGoal
    app "the head is not a result" { c with interface := { i with results := sig.erase ``dataArgument } }
      (.app (.label ``dataArgument) #[.term "Nat.zero"]) trueGoal
    app "a tuple component is a hole" { c with leaves := #[leaf (Lean.mkConst ``True.intro) #[0]], constantInstances := instance_ ``And.intro }
      (.tuple #[.hole, .term "True.intro"]) (← readType "True ∧ True")
    app "a closer's theory lies outside the signature"
      { c with interface := { i with closers := #[{ name := `evidence, theory := #[``outsideResult] }] }
               leaves := #[leaf (Lean.mkConst ``True.intro) #[]] } (.closer `evidence #[]) trueGoal
    -- What a reason may cite
    let (dataCtx, _) ← addVariable {} `n nat
    control "a citation names data" (checkProducedObligation { c with telescope := dataCtx }
      { facts := .only #[.label `n] } (.term "True.intro") trueGoal)
    control "a citation outside the signature" (checkProducedObligation c
      { results := .only #[``outsideResult] } (.term "True.intro") trueGoal)
    control "hence uses no fact" (checkProducedObligation c { hence := true } (.term "True.intro") trueGoal)
    -- What a sentence binds
    proof "Let introduces a hypothesis" (.let `h "True" doneTrue) "True → True"
    proof "Suppose introduces data" (.suppose `n "Nat" doneTrue) "∀ n : Nat, True"
    proof "Let states another type" (.let `n "Bool" doneTrue) "∀ n : Nat, True"
    proof "Choose binds nothing used" (.choose {} `x "Nat" `h "True"
      (.tuple #[.term "Nat.zero", .term "True.intro"]) doneTrue) "True"
    let existential ← readType "∃ n : Nat, True"
    control "Take names another binder" (checkProducedProof { c with goalSource := .inherited (some existential) }
      (.take (.namedWitness `k "Nat.zero") doneTrue) existential)
    control "a bare ending states the goal only by unfolding" (checkProducedProof c
      (.show {} (.bareEnding .missing "True") (.term "True.intro")) (Lean.mkConst ``truth))
    -- What Split takes apart
    proof "Split gives a data field" (.split #[(`w, .show {} "True" (.term "True.intro")), (`h, doneTrue)]) "∃ n : Nat, True"
    control "Split takes data apart" (checkProducedProof c (.split #[]) nat)
    -- A proof's goal and a claim are propositions
    control "the goal is data" (checkProducedProof c (.show {} (.supplied nat) (.term "Nat.zero")) nat)
    control "a claim is data" (checkProducedProof c
      (.have true {} `h (.supplied nat) (.term "Nat.zero") doneTrue) trueGoal)
    -- Cases
    let arms (succ : Array Name) : Array (Name × Array Name × Proof) := #[(`zero, #[], doneTrue), (`succ, succ, doneTrue)]
    proof "every case in its place" (.let `n "Nat" <| .cases #[`n] ``natCases #[] none (arms #[`k])) "∀ n : Nat, True" (passes := true)
    proof "an arm names too few binders" (.let `n "Nat" <| .cases #[`n] ``natCases #[] none (arms #[])) "∀ n : Nat, True"
    proof "an arm names too many binders" (.let `n "Nat" <| .cases #[`n] ``natCases #[] none (arms #[`k, `j])) "∀ n : Nat, True"
    proof "the for-list holds the target" (.let `n "Nat" <| .casesFor #[`n] #[`n] ``natCases #[] none (arms #[`k])) "∀ n : Nat, True"
    proof "the target is a local definition" (.letDef `n "Nat.zero" <| .cases #[`n] ``natCases #[] none (arms #[`k])) "True"
    proof "a target is given twice" (.let `n "Nat" <| .cases #[`n, `n] ``natCases #[] none (arms #[`k])) "∀ n : Nat, True"
    -- An artifact holds only the leaves its rules used
    control "a leaf record that no rule used" (checkArtifact { c with leaves := #[leaf (Lean.mkConst ``True.intro) #[7]] }
      doneTrue trueGoal trueGoal (Lean.mkConst ``True.intro))
    -- A cited definition or result occurs in the proof
    proof "a cited local definition is not used" (.letDef `n "Nat.zero" <|
      .show { results := .only #[`n] } "True" (.term "True.intro")) "True"
    proof "a cited result is not used" (.show { results := .only #[``dataArgument] } "True" (.term "True.intro")) "True"
    : CheckM Unit).run { environments := #[(sig, ambient)] }

#checker_controls
end ArtaCore.CheckerControls
