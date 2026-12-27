import ArtaCore.Input.ParserRun

/-! The manuscript record retains typed resource limits from the kernel. -/
open Lean Elab Command

private theorem kernelBudgetProof : (List.range 100).length = 100 := rfl

run_cmd liftTermElabM do
  let env ← getEnv
  let .thmInfo info ← getConstInfo ``kernelBudgetProof | throwError "missing control proof"
  let decl := Declaration.thmDecl { info with name := `kernelBudgetControl }
  unless (env.addDeclCore 0 0 decl none).isOk do
    throwError "the unrestricted kernel rejected the control"
  let .error .deterministicTimeout := env.addDeclCore 1 0 decl none
    | throwError "the control did not exhaust the kernel's heartbeat budget"
  for (error, limit) in [(Kernel.Exception.deterministicTimeout, "heartbeats"),
                         (Kernel.Exception.deepRecursion, "recursionDepth"),
                         (Kernel.Exception.excessiveMemory, "memory")] do
    let record ← tryCatchRuntimeEx (Arta.throwKernelError error "kernel refused") fun e =>
      Json.mkObj <$> ArtaCore.Input.manuscriptFailure "" "kernel" e
    unless record.getObjValAs? String "failedStage" == .ok "kernel" &&
        record.getObjValAs? String "unanswered" == .ok limit do
      throwError "expected {limit} during kernel checking: {record.compress}"

run_cmd liftTermElabM do
  let env ← getEnv
  let .thmInfo info ← getConstInfo ``kernelBudgetProof | throwError "missing control proof"
  let decl := Declaration.thmDecl { info with name := `kernelCheckpointControl }
  IO.FS.withTempFile fun _ path => do
    let report ← IO.mkRef ({ fields := [], stage := "produce" } : ArtaCore.Input.RunReport)
    ArtaCore.Input.checkParsedKernel path report do
      let record ← IO.FS.readFile path
      unless (Json.parse record >>= (·.getObjValAs? String "stage")) == .ok "kernel" do
        throwError "missing kernel checkpoint before checking the declaration: {record}"
      return env.addDeclCore 0 0 decl none
