import ArtaCore.ControlFuzzer

set_option autoImplicit false
namespace ArtaCore.ConstantInstanceUsageTests
open Lean Meta Elab Term Command

theorem identityTrue (fact : True) : True := fact

elab "#constant_instance_usage_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let signature ← match closure ambient {``identityTrue} with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature, rawKinds := rootRawKinds }
  let truth := Lean.mkConst ``True
  let proof := Proof.show {} "True" (.app (.label ``identityTrue) #[.term "True.intro"])
  let value := mkApp (Lean.mkConst ``identityTrue) (Lean.mkConst ``True.intro)
  let used : ConstantInstance := {path := #[0], name := ``identityTrue, levels := []}
  let context : Context := {interface, signature, telescope := {}, leaves := #[], constantInstances := #[used]}
  let context ← (produceContext context (fun c => checkProof c proof truth)).run' {}
  let _ ← (checkControlArtifact context proof truth truth value).run {}
  logInfo "CONSTANT_INSTANCE_USED_ACCEPTED"
  let unused : ConstantInstance := {path := #[99], name := ``identityTrue, levels := []}
  let extra := {context with constantInstances := #[used, unused]}
  let saved ← Term.saveState
  let failure ← try
    let _ ← (checkControlArtifact extra proof truth truth value).run {}
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  saved.restore
  match failure with
  | none => throwError "unused constant instance record was accepted"
  | some message =>
    unless (message.splitOn "unused constant universe instance records").length > 1 do
      throwError "wrong unused-instance refusal: {message}"
  logInfo "CONSTANT_INSTANCE_UNUSED_REFUSED"

#constant_instance_usage_controls
end ArtaCore.ConstantInstanceUsageTests
