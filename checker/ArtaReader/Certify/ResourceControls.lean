import ArtaReader.Certify.Certify

/-! Resource limits on required passes of an already elaborated proof. -/
open Lean Elab Command

elab "#check_resource_limits " cmd:command : command => do
  elabCommand cmd
  let (names, mismatches) ← Arta.Validate.validateCommand cmd
  unless names.size == 1 && mismatches.isEmpty do
    logError "the unrestricted validator rejected the control"
  let reports ← Arta.Certify.Certificates.certifyCommand cmd
  unless reports.size == 1 && reports.all (·.stage == .checked) do
    logError "the unrestricted certifier rejected the control"
  let opts := (← getScope).opts
  modifyScope fun scope => { scope with opts := maxHeartbeats.set opts 40 }
  try
    let exhausted ← try
      discard <| Arta.Validate.validateCommand cmd
      pure false
    catch e =>
      unless e.toMessageData.hasTag (· == `runtime.maxHeartbeats) do throw e
      pure true
    unless exhausted do logError "the validator returned a mismatch after running out of heartbeats"
    let reports ← Arta.Certify.Certificates.certifyCommand cmd
    unless reports.size == 1 && reports.all (fun report =>
        report.stage == .operational && report.unanswered == some (.limit .heartbeats)) do
      logError "the certifier returned a proof refusal after running out of heartbeats"
  finally
    modifyScope fun scope => { scope with opts }

#check_resource_limits
Theorem valid
  Let n ∈ Nat
  Then (n + 1) - 1 = n + 1 - 1
Proof
  Then (n + 1) - 1 = n + 1 - 1, as desired
    := rfl

elab "#check_domain_limits " cmd:command : command => do
  elabCommand cmd
  let (names, mismatches) ← Arta.Validate.validateCommand cmd
  unless names.size == 1 && mismatches.isEmpty do
    throwError "the unrestricted validator rejected the application-domain control"
  let reports ← Arta.Certify.Certificates.certifyCommand cmd
  unless reports.size == 1 && reports.all (·.stage == .checked) do
    throwError "the unrestricted certifier rejected the application-domain control: {reports.map (·.why)}"
  let some (id, block) := Arta.Validate.theoremBlockIn? (← getEnv) cmd
    | throwError "expected an application-domain theorem block"
  let some name ← Arta.Validate.declarationName? id
    | throwError "expected the application's theorem declaration"
  let some (.thmInfo info) := (← getEnv).find? name
    | throwError "expected the elaborated application-domain theorem"
  let .ok assembled ← liftTermElabM <|
      Arta.Certify.Certificates.assemble name (Arta.Validate.statementSource (← getEnv) cmd id) block info.type
        info.value #[]
    | throwError "could not assemble the application-domain certificate"
  withScope (fun scope => { scope with opts := Arta.arta.junkValueWalkHeartbeats.set scope.opts 1 }) do
    let exhausted ← try
      discard <| Arta.Validate.validateCommand cmd
      pure false
    catch e =>
      unless Arta.ResourceLimit.ofException? e == some .heartbeats do throw e
      pure true
    unless exhausted do logError "the validator lost the application-domain heartbeat limit"
    let reports ← Arta.Certify.Certificates.certifyCommand cmd
    unless reports.size == 1 && reports.all (fun report =>
        report.stage == .operational && report.unanswered == some (.limit .heartbeats)) do
      logError m!"the certifier lost the application-domain heartbeat limit: {reports.map (·.why)}"
    -- Assemble at full budget so the validator cannot stop the separate source-formula check.
    let formulaExhausted ← try
      discard <| liftTermElabM <| Arta.Certify.Certificates.verify assembled assembled.candidate
      pure false
    catch e =>
      unless Arta.ResourceLimit.ofException? e == some .heartbeats do throw e
      pure true
    unless formulaExhausted do logError "the source-formula check lost the application-domain heartbeat limit"

private def PositiveArgument (n : Nat) : Prop := 0 < n

@[application_domain PositiveArgument [0]]
private def restricted (n : Nat) : Nat := n

#check_domain_limits
Theorem restricted_reflexive
  Let n ∈ Nat
  Suppose 0 < n
  Then restricted n = restricted n
Proof
  Then restricted n = restricted n, as desired
    := rfl

run_cmd liftTermElabM do
  let exhausted : Tactic.TacticM Unit := throwMaxRecDepthAt .missing
  let refused : Tactic.TacticM Unit := throwError "ordinary failure"
  let prove : Tactic.TacticM Unit := Tactic.evalTactic (← `(tactic| exact True.intro))
  let test := fun tactics => do
    let goal ← Meta.mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
    Tactic.run goal.mvarId! (Arta.Inspection.firstAttempt tactics)
  let limitsPreserved ← tryCatchRuntimeEx
    (do discard <| test [exhausted, refused]; pure false)
    (fun error => pure error.isMaxRecDepth)
  unless limitsPreserved do logError "inspection discarded the recursion limit"
  unless (← test [exhausted, prove]).isEmpty do
    logError "the fallback proof left an open goal"

/-! ## A claim that runs out of a limit after one that is refused

The certificate has its answer at the first claim that is refused, whatever a later one does. -/

private def takesSteps : Nat → Nat
  | 0 => 0
  | n + 1 => takesSteps n

run_cmd liftTermElabM do
  let refused : ArtaSemantics.TrustedClaim := .conv [] (.natLit 0) (.natLit 1)
  let unanswered : ArtaSemantics.TrustedClaim :=
    .conv [] (.app (.ref (.const ``takesSteps)) (.natLit 100000)) (.natLit 0)
  -- What a pass over the claims says, if it ends.
  let pass (claims : List ArtaSemantics.TrustedClaim) :
      Meta.MetaM (Option (Except Arta.Certify.Inputs.ClaimFailure Unit)) :=
    tryCatchRuntimeEx (some <$> Arta.Certify.Inputs.dischargeClaimsDetailed {} claims) fun _ => return none
  unless (← pass [unanswered]).isNone do throwError "the claim that runs out of a limit has an answer"
  unless (← pass [unanswered, refused]).isNone do throwError "a claim after one with no answer is asked"
  match ← pass [refused, unanswered] with
  | some (.error failure) =>
    unless failure.position == 0 && failure.later.isEmpty do throwError "another claim is named: {failure.message}"
  | some (.ok _) => throwError "0 = 1 is accepted"
  | none => throwError "a claim that is refused has no answer beside one that runs out of a limit"
