import ArtaCore.Examples.ExtensionRun

set_option autoImplicit false
namespace ArtaCore.Examples
open Lean Meta Elab Term Command

private def requireFatal (label expected : String) (action : TermElabM (Option String)) : TermElabM Unit := do
  let failure ← try
    let _ ← action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  if failure == some expected then
    logInfo m!"EXTENSION_FAILURE_CONTROL_PASSED/{label}"
  else
    logError m!"EXTENSION_FAILURE_CONTROL_FAILED/{label}: expected fatal `{expected}`, got {repr failure}"

elab "#extension_failure_controls" : command => liftTermElabM do
  unless (← IO.getEnv "ARTA_RECORD_FUZZ") == some "1" do
    throwError "extension failure controls require ARTA_RECORD_FUZZ=1"
  let optional ← captureRetryFailure false (throwError "unsupported candidate")
  unless optional == some "unsupported candidate" do throwError "optional refusal changed"
  requireFatal "published-example" "required example refused" <|
    captureRetryFailure true (throwError "required example refused")
  let ambient ← getEnv
  let interface : Interface := {ambient, signature := {}, base := {}, results := {}}
  let context : Context := {interface, signature := {}, telescope := {}, leaves := #[], produceUniverses := true}
  let truth := Lean.mkConst ``True
  let native := Lean.mkConst ``True.intro
  let proof := Proof.show {} (.supplied truth) (.supplied native)
  requireFatal "record-fuzzer" "record fuzzer requires a frozen verification context" <|
    captureRetryFailure false (fuzzRecords "failure-control" context proof truth truth native)

#extension_failure_controls

/-- Pin the verdicts of the new mutation families through the public fuzzer.
The two occurrences of id share a vector, and a fresh let wraps a legal leaf
in a term whose type is unchanged and whose artifact identity differs. A record
that no judgment uses is refused by the artifact checker alone, so the fuzzer
notices a checker that overlooks one. -/
elab "#record_mutation_families" : command => liftTermElabM do
  let env ← getEnv
  let sig ← Lean.ofExcept <| closure env {``Eq, ``Eq.refl, ``id, ``Nat.zero}
  let interface : Interface := {
    ambient := env, signature := sig, base := sig, results := {}
    rawKinds := rootRawKinds, closers := #[{name := `evidence, theory := #[]}]}
  let zero := Lean.mkConst ``Nat.zero
  let goal ← mkEq zero zero
  let value ← mkEqRefl zero
  let proof := Proof.show {} (.text "Eq (id Nat.zero) (id Nat.zero)") (.closer `evidence #[])
  let c : Context := {interface, signature := sig, telescope := {}, leaves := #[{path := #[0], term := value}]}
  let frozen ← (produceContext c (fun ctx => checkProof ctx proof goal)).run' {}
  let name := "mutation-family-control"
  fuzzRecords name frozen proof goal goal value
  let report ← Lean.ofExcept <| Json.parse (← IO.FS.readFile s!".cache/phases/fuzzer/{name}.json")
  let entries ← Lean.ofExcept <| report.getObjValAs? (Array Json) "evidence"
  let has (description verdict : String) := entries.any fun e =>
    (e.getObjValAs? String "mutant").toOption.any (·.startsWith description) &&
      (e.getObjValAs? String "verdict").toOption.any (·.startsWith verdict)
  for (description, verdict) in [("coordinated ", "record refused"),
      ("leaf[0] <- fresh let", "artifact identity refused"), ("additional fresh leaf", "record refused"),
      ("additional constant instance", "record refused"), ("additional reading", "record refused")] do
    unless has description verdict do logError m!"missing mutation family or verdict: {description} / {verdict}"
  logInfo "FUZZER_FAMILIES: coordinated vectors, fresh same-typed term and unused records checked"
  let overlooking : List (String × RecordFuzzer.ArtifactChecker) := [
    ("fresh leaf", fun c =>
      checkArtifact {c with leaves := c.leaves.extract 0 frozen.leaves.size}),
    ("constant instance", fun c => checkArtifact {c with
      constantInstances := c.constantInstances.extract 0 frozen.constantInstances.size}),
    ("reading", fun c => checkArtifact {c with
      readingInstances := c.readingInstances.extract 0 frozen.readingInstances.size})]
  for (record, check) in overlooking do
    requireFatal s!"overlooked-{record}"
      s!"record fuzzer: the checker accepted a record that nothing uses: {name}: additional {record}" <|
      captureRetryFailure false (fuzzRecords name frozen proof goal goal value (check := check))

#record_mutation_families

end ArtaCore.Examples
