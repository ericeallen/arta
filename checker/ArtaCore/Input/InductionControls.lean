import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.Induction
import ArtaCore.Input.SurfaceCheck

/-! Byte-read positive and refused mutation controls for the natural-number
induction surface. Kernel checking is explicit; parser shape alone is not an
acceptance test. V4 requires some arm to use an actual induction hypothesis. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command

private def refuses (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let some message := failure | throwError "induction control accepted a mutation: {fragment}"
  unless (message.splitOn fragment).length > 1 do
    throwError "induction control expected {fragment}, got {message}"

private def vacuousSource : String :=
  "Theorem induction_control\n  Then ∀ n : ℕ, n = n\nProof\n  Let n ∈ ℕ\n  We use induction on n\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case n + 1\n    Then n + 1 = n + 1 := Eq.refl (n + 1)\n"

private def structuralSource : String :=
  vacuousSource.replace ":= Eq.refl (n + 1)" ":= congrArg Nat.succ ih"

private def strongSource : String :=
  "Theorem strong_induction_control\n  Then ∀ n : ℕ, P n\nProof\n  Let n ∈ ℕ\n  We use strong induction on n\n  Then P n := strongStep n ih\n"

private def generalizedSource : String :=
  "Theorem generalized_induction_control\n  Then ∀ n m : ℕ, n = n\nProof\n  Let n ∈ ℕ\n  Let m ∈ ℕ\n  We use induction on n, for every m\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case n + 1\n    Then n + 1 = n + 1 := congrArg Nat.succ (ih m)\n"

elab "#induction_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``Nat.recAux, ``Nat.rec, ``Nat.strongRecOn,
    ``Nat, ``Eq, ``Eq.refl, ``HAdd.hAdd, ``instHAdd, ``OfNat.ofNat,
    ``instOfNatNat, ``instAddNat, ``congrArg, ``Rule.note]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature
    results := signature, rawKinds := pilotRawKinds,
    eliminators := Parser.inductionEliminators }
  let verify := fun (source : String) (goalSource : String) => do
    let goalSyntax ← match Lean.Parser.runParserCategory (← getEnv) `term goalSource with
      | .ok parsedGoal => pure parsedGoal
      | .error message => throwError "{message}"
    let goal ← withoutErrToSorry <| elabType goalSyntax
    synthesizeSyntheticMVarsNoPostponing
    let goal ← instantiateMVars goal
    let parsed ← Parser.parseProof source (some (interface, goal))
    let initial ← getLCtx
    let context : Context := {
      interface, signature, telescope := initial
      leaves := #[], recordDerivation := true }
    let context ← (produceContext context (fun c => checkProof c parsed.proof goal)).run' {}
    let (checked, _) ← (checkProof { context with recordDerivation := false }
      parsed.proof goal).run { environments := #[(signature, ambient)] }
    let locals := initial.foldl (init := #[]) fun entries d => entries.push d.toExpr
    let acceptedType := initial.mkForall locals goal false
    let acceptedValue := initial.mkLambda locals checked.term false
    let (_, measurements) ← (do
      typed ambient signature {} acceptedValue acceptedType
      let _ ← checkControlArtifact context parsed.proof goal acceptedType acceptedValue
      : CheckM Unit).run { environments := #[(signature, ambient)] }
    Parser.validateControlSurface interface initial parsed measurements.judgments
  verify structuralSource "∀ n : Nat, n = n"
  logInfo "INDUCTION_CONTROL_ACCEPTED: parsed structural induction; core, kernel and surface"
  let predicateType := Expr.forallE `n (mkConst ``Nat) (.sort .zero) .default
  withLocalDeclD `P predicateType fun predicate => do
    let stepType ← elabType (← `(∀ n : Nat, (∀ m : Nat, m < n → $(← exprToSyntax predicate) m) →
      $(← exprToSyntax predicate) n))
    synthesizeSyntheticMVarsNoPostponing
    withLocalDeclD `strongStep (← instantiateMVars stepType) fun _ =>
      verify strongSource "∀ n : Nat, P n"
  logInfo "INDUCTION_CONTROL_ACCEPTED: parsed strong induction; core, kernel and surface"
  verify generalizedSource "∀ n m : Nat, n = n"
  logInfo "INDUCTION_CONTROL_ACCEPTED: parsed bare-name generalization; core, kernel and surface"
  refuses "no induction hypothesis used after normalization" do
    verify vacuousSource "∀ n : Nat, n = n"
  refuses "no induction hypothesis used after normalization" do
    verify (structuralSource.replace "congrArg Nat.succ ih"
      "ArtaCore.Rule.note ih (fun _ ↦ Eq.refl (n + 1))") "∀ n : Nat, n = n"
  refuses "no induction hypothesis used after normalization" do
    verify (generalizedSource.replace "congrArg Nat.succ (ih m)" "Eq.refl (n + 1)")
      "∀ n m : Nat, n = n"
  refuses "no induction hypothesis used after normalization" do
    verify "Theorem unused_strong_control\n  Then ∀ n : ℕ, n = n\nProof\n  Let n ∈ ℕ\n  We use strong induction on n\n  Then n = n := Eq.refl n\n"
      "∀ n : Nat, n = n"
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    for (name, refusal) in [(`ih, "this arm would name its induction hypothesis `ih`, but the earlier binder `ih`"),
        (`prior, "no induction hypothesis used after normalization")] do
      withLocalDeclD name (← mkEq n n) fun _ => do
        refuses refusal do
          verify s!"Theorem shadowed_hypothesis_control\n  Then n = n\nProof\n  We use induction on n\n  Case 0\n    Then 0 = 0 := {name}\n  Case n + 1\n    Then n + 1 = n + 1 := {name}\n"
            "n = n"
  logInfo "INDUCTION_CONTROL_REFUSED: unused, decorative, generalized-unused, strong-unused and copied-name hypotheses"
  refuses "unknown Cases target missing" do
    verify (structuralSource.replace "induction on n" "induction on missing")
      "∀ n : Nat, n = n"
  logInfo "INDUCTION_CONTROL_REFUSED: changed induction target"
  refuses "must state 0 or n + 1" do
    let _ ← Parser.parseProof (structuralSource.replace "Case n + 1" "Case n + 2")
    pure ()
  logInfo "INDUCTION_CONTROL_REFUSED: changed successor case"
  refuses "unknown generalized variable absent" do
    verify (generalizedSource.replace "for every m" "for every absent")
      "∀ n m : Nat, n = n"
  logInfo "INDUCTION_CONTROL_REFUSED: unknown generalized variable"
  refuses "is written with a condition or a relation" do
    let _ ← Parser.parseProof (generalizedSource.replace "for every m" "for every m : ℤ")
    pure ()
  logInfo "INDUCTION_CONTROL_REFUSED: syntax-only fallback requires contextual reading for annotations"

#induction_controls

end ArtaCore.Input
