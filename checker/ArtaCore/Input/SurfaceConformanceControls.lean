import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser

/-! Controls for , including branches absent from the
eleven release examples. Each command isolates one audited departure. -/
namespace ArtaCore.Input.SurfaceConformanceControls
open Lean Meta Elab Term Command

def definedZero : Nat := 0
theorem definedZero_equation : definedZero = 0 := rfl

private def refusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let message ← try action; pure none catch error => pure (some (← error.toMessageData.toString))
  let some message := message | throwError "conformance control unexpectedly accepted: {fragment}"
  unless (message.splitOn fragment).length > 1 do
    throwError "conformance control expected {fragment}, got {message}"

private def fixture : TermElabM Interface := do
  let ambient ← getEnv
  let signature ← match closure ambient (NameSet.ofList [``Nat, ``Fin, ``instOfNatNat,
      ``OfNat.ofNat, ``Eq, ``Eq.refl, ``Not, ``False, ``absurd, ``Rule.note,
      ``Rule.suffices, `of_not_not, ``definedZero, ``definedZero_equation]) with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  return {
    ambient, signature, base := signature, results := signature, rawKinds := pilotRawKinds,
    equations := #[( ``definedZero, #[``definedZero_equation])] }

private def check (interface : Interface) (proof : Proof) (goal : Expr) :
    TermElabM (Array CheckedJudgment) := do
  let initial ← getLCtx
  let context : Context := {
    interface, signature := interface.signature, telescope := initial,
    leaves := #[], recordDerivation := true }
  let (checked, measurements) ← (checkProducedControlProof context proof goal).run {}
  let _ ← (typed interface.ambient interface.signature initial checked.term goal).run {}
  return measurements.judgments

elab "#heading_hence_conformance" : command => liftTermElabM do
  let interface ← fixture
  withLocalDeclD `P (.sort .zero) fun p => withLocalDeclD `hp p fun _ => do
    let initial ← getLCtx
    let proof : Proof := .show { hence := true } "P" (.term "hp")
    validateSurface initial proof (← check interface proof p)
    logInfo "F9_HEADING_HENCE_ACCEPTED: heading hypotheses belong to the argument"

elab "#carrier_boundary_conformance" : command => liftTermElabM do
  let interface ← fixture
  withLocalDeclD `P (.sort .zero) fun p => withLocalDeclD `hp p fun _ => do
    let initial ← getLCtx
    let context : Context := { interface, signature := interface.signature, telescope := initial, leaves := #[] }
    let goal ← context.readWritten "∀ k : Fin 1, P" (some (.sort .zero)) |>.run' {}
    let proof : Proof := .have false {} `prior "P" (.term "hp") <|
      .let `k (.carrier "Fin 1") (.show { hence := true } "P" (.term "prior"))
    let judgments ← check interface proof goal
    refusal "Hence has no normalized fact of the argument" <| validateSurface initial proof judgments #[] #[] #[#[1]]
    logInfo "F9_CARRIER_BOUNDARY_REFUSED: the variable alone ends the argument"

elab "#local_definition_conformance" : command => liftTermElabM do
  let interface ← fixture
  let initial ← getLCtx
  let context : Context := { interface, signature := interface.signature, telescope := initial, leaves := #[] }
  let goal ← context.readWritten "(0 : Nat) = 0" (some (.sort .zero)) |>.run' {}
  let proof : Proof := .letDef `x "(0 : Nat)" <|
    .show { results := .only #[`x] } "x = 0" (.term "x_def")
  validateSurface initial proof (← check interface proof goal)
  let unused : Proof := .letDef `x "(0 : Nat)" <|
    .show { results := .only #[`x] } "x = 0"
      (.term "ArtaCore.Rule.note x_def (fun _ => Eq.refl 0)")
  let judgments ← check interface unused goal
  refusal "cited definition absent after normalization" <| validateSurface initial unused judgments
  logInfo "F9_LOCAL_EQUATION_ACCEPTED: authenticated definition equation meets its citation"

elab "#global_definition_conformance" : command => liftTermElabM do
  let interface ← fixture
  let initial ← getLCtx
  let text := "Theorem equation_citation\n  Then definedZero = 0.\nProof\n  By definedZero, definedZero = 0, as desired\n    := definedZero_equation\n"
  let context : Context := { interface, signature := interface.signature, telescope := initial, leaves := #[] }
  let goal ← context.readWritten "definedZero = 0" (some (.sort .zero)) |>.run' {}
  let parsed ← Parser.parseProof text (some (interface, goal))
  Parser.validateControlSurface interface initial parsed (← check interface parsed.proof goal)
  let unused : Proof := .show { results := .only #[``definedZero] } "definedZero = 0"
    (.term "ArtaCore.Rule.note definedZero_equation (fun _ => Eq.refl 0)")
  let judgments ← check interface unused goal
  refusal "cited result" <| validateSurface initial unused judgments #[] interface.equations
  logInfo "F9_GLOBAL_EQUATION_ACCEPTED: interface equation meets its definition citation"

elab "#suppose_not_conformance" : command => liftTermElabM do
  let interface ← fixture
  withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `hp p fun _ => do
    let initial ← getLCtx
    for (name, statement, introduction, goal) in #[
        ("direct", "p", "", p),
        ("after_suppose", "p → p", "  Suppose p\n", Expr.forallE `h p p .default)] do
      let text := s!"Theorem {name}\n  Then {statement}.\nProof\n{introduction}  Suppose not\n  We have p\n    := hp\n  This is a contradiction\n"
      let parsed ← Parser.parseProof text (some (interface, goal))
      Parser.validateControlSurface interface initial parsed (← check interface parsed.proof goal)
    logInfo "F10_SUPPOSE_NOT_ACCEPTED: direct contradiction and after an implication supposition"

#heading_hence_conformance
#carrier_boundary_conformance
#local_definition_conformance
#global_definition_conformance
#suppose_not_conformance
end ArtaCore.Input.SurfaceConformanceControls
