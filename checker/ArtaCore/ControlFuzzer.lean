import ArtaCore.RecordFuzzer

/-! Run the record fuzzer on each complete artifact admitted by the control
suites. Some suites exercise several artifacts with the same theorem name. -/
namespace ArtaCore
open Lean Elab Term

private initialize controlIndex : IO.Ref Nat ← IO.mkRef 0

private def enabled : IO Bool := do
  let mode ← IO.getEnv "ARTA_RECORD_FUZZ"
  return mode == some "1" || mode == some "readings"

private def fuzzControl (c : Context) (proof : ProofInput) (goal acceptedType acceptedValue : Expr) :
    TermElabM Unit := do
  let index ← controlIndex.modifyGet fun i => (i, i + 1)
  fuzzRecords s!"control-{← getMainModule}-{index}" c proof goal acceptedType acceptedValue

/-- The ordinary checker supplies the verdict. Each successful invocation in
this test process is a separate fuzzer subject, including repeated headings. -/
def checkControlArtifact (c : Context) (proof : ProofInput) (goal acceptedType acceptedValue : Expr) :
    CheckM Result := do
  let result ← checkArtifact c proof goal acceptedType acceptedValue
  if ← enabled then fuzzControl c proof goal acceptedType acceptedValue
  return result

/-- Some controls assemble an entire proof and let the producer supply its
records. Freeze those records and use the control's accepted term as the artifact. -/
def checkProducedControlProof (c : Context) (proof : ProofInput) (goal : Expr) : CheckM Result := do
  let result ← checkProducedProof c proof goal
  if ← enabled then
    let saved ← Term.saveState
    try
      let frozen ← (produceContext c (fun scope => checkProof scope proof goal)).run' {}
      let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
      fuzzControl frozen proof goal (c.telescope.mkForall locals goal false)
        (c.telescope.mkLambda locals result.term false)
    finally saved.restore (restoreInfo := true)
  return result

end ArtaCore
