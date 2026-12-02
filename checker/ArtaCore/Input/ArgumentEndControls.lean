import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.Interfaces

/-! R2 completeness controls: only an authored variable alone ends the argument.
The positive induction controls start from actual theorem-command bytes. -/
namespace ArtaCore.Input.ArgumentEndControls
open Lean Meta Elab Term Command

private def fixture : TermElabM Interface := do
  let ambient ← getEnv
  let roots := NameSet.ofList (coreResults.toList ++ [``Nat.strongRecOn, ``Nat,
    ``OfNat.ofNat, ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat,
    ``Eq.refl, ``Eq.mp, ``congrArg, ``sizeOf_nat, ``And.intro, ``And.left, ``Set, ``Set.instMembership, ``Membership.mem])
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  return {
    ambient, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds.insert `«term_∈_», eliminators := Parser.inductionEliminators }

private def judgments (interface : Interface) (proof : Proof) (goal : Expr) :
    TermElabM (Array CheckedJudgment) := do
  let initial ← getLCtx
  let context := { Parser.readingContext interface initial with recordDerivation := true }
  let context ← (produceContext context (fun c => checkProof c proof goal)).run' {}
  let (produced, _) ← (checkProof context proof goal).run {}
  let locals := Parser.telescopeValues initial
  let acceptedType := initial.mkForall locals goal false
  let acceptedValue := initial.mkLambda locals produced.term false
  let (_, measurements) ← (do
    typed interface.ambient interface.signature {} acceptedValue acceptedType
    let _ ← checkControlArtifact context proof goal acceptedType acceptedValue
    : CheckM Unit).run {}
  return measurements.judgments

private def verify (interface : Interface) (source goalText : String) : TermElabM Unit := do
  let initial ← getLCtx
  let context := Parser.readingContext interface initial
  let goal ← context.readWritten (.text goalText) (some (.sort .zero)) |>.run' {}
  let parsed ← Parser.parseProof source (some (interface, goal))
  Parser.checkInductionPermissions interface parsed.inductions {}
  let checked ← judgments interface parsed.proof goal
  logInfo m!"R2_CORE_KERNEL_ACCEPTED: {parsed.theoremName}"
  Parser.validateControlSurface interface initial parsed checked

private def expressionSource : String :=
  "Theorem r2_expression\n  Then P (n + 0) ∧ Q.\nProof\n  We have Q, and call this prior\n    := hq\n  We use strong induction on m = n + 0\n  Hence Q, and call this preserved using prior\n    := prior\n  By preserved, P (n + 0) ∧ Q := And.intro (Eq.mp (congrArg P hm) (strongStep m (fun k hk ↦ (ih k hk k (Eq.refl k)).1))) preserved\n"

private def sizeSource : String :=
  "Theorem r2_size\n  Then P (sizeOf n) ∧ Q.\nProof\n  We use induction on the size m of n\n  Hence Q, and call this preserved\n    := hq\n  By preserved, P (sizeOf n) ∧ Q := And.intro (Eq.mp (congrArg P hm) (strongStep m (fun k hk ↦ (ih k hk k (Eq.refl k)).1))) preserved\n"

private def inductionControl (source goalText : String) : TermElabM Unit := do
  let interface ← fixture
  withLocalDeclD `P (.forallE `n (mkConst ``Nat) (.sort .zero) .default) fun p => do
    let stepType ← elabType (← `(∀ n : Nat, (∀ k : Nat, k < n → $(← exprToSyntax p) k) →
      $(← exprToSyntax p) n))
    synthesizeSyntheticMVarsNoPostponing
    withLocalDeclD `strongStep (← instantiateMVars stepType) fun _ =>
      withLocalDeclD `Q (.sort .zero) fun q => withLocalDeclD `hq q fun _ =>
        withLocalDeclD `n (mkConst ``Nat) fun _ => verify interface source goalText

elab "#argument_end_expression_control" : command => liftTermElabM do
  inductionControl expressionSource "P (n + 0) ∧ Q"
  logInfo "R2_EXPRESSION_ACCEPTED: claim before expression induction remains in the argument"

elab "#argument_end_size_control" : command => liftTermElabM do
  inductionControl sizeSource "P (sizeOf n) ∧ Q"
  logInfo "R2_SIZE_ACCEPTED: heading hypothesis inside size induction remains in the argument"

elab "#argument_end_membership_control" : command => liftTermElabM do
  let interface ← fixture
  withLocalDeclD `Q (.sort .zero) fun q => withLocalDeclD `hq q fun _ => do
    let setType ← mkAppM ``Set #[mkConst ``Nat]
    withLocalDeclD `S setType fun _ => do
      let initial ← getLCtx
      let goal ← (Parser.readingContext interface initial).readWritten
        "∀ x : Nat, x ∈ S → Q" (some (.sort .zero)) |>.run' {}
      let proof : Proof := .have false {} `prior "Q" (.term "hq") <|
        .let `x "Nat" (.suppose `hx "x ∈ S" (.show { hence := true } "Q" (.term "prior")))
      let checked ← judgments interface proof goal
      logInfo "R2_CORE_KERNEL_ACCEPTED: paired set-membership lowering"
      validateSurface initial proof checked
      logInfo "R2_MEMBERSHIP_ACCEPTED: a paired membership Let preserves the preceding argument"

elab "#argument_end_standalone_control" : command => liftTermElabM do
  let interface ← fixture
  withLocalDeclD `Q (.sort .zero) fun q => withLocalDeclD `hq q fun _ => do
    let source := "Theorem r2_standalone\n  Then ∀ x : Nat, Q.\nProof\n  We have Q, and call this prior\n    := hq\n  Let x : Nat\n  Hence Q using prior := prior\n"
    let failure ← try
      verify interface source "∀ x : Nat, Q"
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    let some message := failure | throwError "standalone control unexpectedly accepted"
    unless (message.splitOn "Hence has no normalized fact of the argument").length > 1 do
      throwError "standalone control failed for the wrong reason: {message}"
    logInfo "R2_STANDALONE_REFUSED: an authored variable alone still ends the argument"

#argument_end_expression_control
#argument_end_size_control
#argument_end_membership_control
#argument_end_standalone_control
end ArtaCore.Input.ArgumentEndControls
