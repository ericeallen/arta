import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck

/-! R2 depends on where a fact was written, even after induction makes a
fresh, authenticated copy of that fact in each branch. -/
namespace ArtaCore.Input.CopyControls
open Lean Meta Elab Term Command

private def headingSource : String :=
  "Theorem copied_heading_control\n  Then n = n.\nProof\n  We use induction on n\n  Case 0\n    Thus 0 = 0 := headingFact\n  Case n + 1\n    Thus n + 1 = n + 1 := Eq.trans (congrArg Nat.succ (ih (Eq.refl n))) headingFact\n"

private def argumentSource : String :=
  "Theorem copied_argument_control\n  Then n = n.\nProof\n  We have n = n, and call this writtenFact\n    := headingFact\n  We use induction on n\n  Case 0\n    Hence 0 = 0 using writtenFact := writtenFact\n  Case n + 1\n    Hence n + 1 = n + 1 := Eq.trans (congrArg Nat.succ (ih (Eq.refl n) (Eq.refl n))) writtenFact\n"

private def excludedSource : String :=
  (headingSource.replace "Then n = n." "Then ∀ k : ℕ, n = n.").replace
    "Proof\n" "Proof\n  Let k : ℕ\n"

private def refusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let failure ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let some message := failure | throwError "copy control unexpectedly accepted: {fragment}"
  unless (message.splitOn fragment).length > 1 do
    throwError "copy control expected {fragment}, got {message}"

elab "#copy_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``Nat.recAux, ``Nat, ``Eq, ``Eq.refl,
    ``Rule.note, ``congrArg, ``Eq.trans, ``HAdd.hAdd, ``instHAdd,
    ``OfNat.ofNat, ``instOfNatNat, ``instAddNat]
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds, eliminators := Parser.inductionEliminators }
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let goal ← mkEq n n
    withLocalDeclD `headingFact goal fun _ => do
      let verify := fun source target => do
        let parsed ← Parser.parseProof source (some (interface, target))
        let initial ← getLCtx
        let context : Context := {
          interface, signature, telescope := initial, leaves := #[], recordDerivation := true }
        let context ← (produceContext context (fun c => checkProof c parsed.proof target)).run' {}
        let (produced, _) ← (checkProof context parsed.proof target).run {
          environments := #[(signature, ambient)] }
        let binders := initial.foldl (init := #[]) fun values declaration => values.push declaration.toExpr
        let acceptedType := initial.mkForall binders target false
        let acceptedValue := initial.mkLambda binders produced.term false
        let (_, measurements) ← (do
          typed ambient signature {} acceptedValue acceptedType
          let _ ← checkControlArtifact context parsed.proof target acceptedType acceptedValue
          : CheckM Unit).run { environments := #[(signature, ambient)] }
        logInfo "COPY_RAW_CORE_ACCEPTED: parsed bytes and independent kernel checks"
        Parser.validateControlSurface interface initial parsed measurements.judgments
      verify argumentSource goal
      logInfo "COPY_SURFACE_ACCEPTED: written argument facts retain their origin in induction arms"
      verify headingSource goal
      logInfo "COPY_SURFACE_ACCEPTED: heading facts remain argument facts in induction arms"
      let boundaryGoal := Expr.forallE `k (mkConst ``Nat) goal .default
      verify (excludedSource.replace "Let k : ℕ" "Let k ∈ ℕ") boundaryGoal
      refusal "Hence has no normalized fact of the argument" <| verify excludedSource boundaryGoal
      logInfo "COPY_SURFACE_REFUSED: a variable alone excludes earlier facts and their induction copies"

#copy_controls
end ArtaCore.Input.CopyControls
