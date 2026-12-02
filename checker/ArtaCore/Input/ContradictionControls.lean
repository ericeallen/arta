import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck

/-! Proof by contradiction has no construct in the core. These controls parse
source bytes, check the core proof and its kernel term, and check the surface
premises: S4's order for an unmarked `Suppose`, and S7's two premises of a
supposition for a contradiction, that the goal after it is `False` and that its
label is used. The dropped construct, written in a source, is refused by name. -/
namespace ArtaCore.Input.ContradictionControls
open Lean Meta Elab Term Command

private def refusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let error ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  match error with
  | none => throwError "contradiction control unexpectedly accepted: {fragment}"
  | some message =>
    unless (message.splitOn fragment).length > 1 do
      throwError "contradiction control expected {fragment}, got {message}"

private def formula (source : String) : TermElabM Expr := do
  let stx ← match Lean.Parser.runParserCategory (← getEnv) `term source with
    | .ok stx => pure stx
    | .error message => throwError "{message}"
  instantiateMVars (← elabTermAndSynthesize stx (some (.sort .zero)))

private def source (name statement : String) (body : List String) : String :=
  s!"Theorem {name}\n  Then {statement}.\nProof\n" ++ String.join (body.map (· ++ "\n"))

/-- Parse with the goal, check the core proof, the kernel term and the surface premises. -/
private def check (interface : Interface) (text : String) (goal : Expr) : TermElabM Parser.ParsedProof := do
  let parsed ← Parser.parseProof text (some (interface, goal))
  let initial ← getLCtx
  let context : Context := {
    interface, signature := interface.signature, telescope := initial,
    leaves := #[], recordDerivation := true }
  let (checked, measurements) ← (checkProducedControlProof context parsed.proof goal).run {
    environments := #[(interface.signature, interface.ambient)] }
  let _ ← (typed interface.ambient interface.signature initial checked.term goal).run {
    environments := #[(interface.signature, interface.ambient)] }
  Parser.validateControlSurface interface initial parsed measurements.judgments
  unless measurements.kernelCalls > 0 && !measurements.judgments.isEmpty do
    throwError "contradiction control omitted core/kernel checks or derivation records"
  return parsed

/-- S4's step (2): `suffices (plain; ∅; of_not_not) ¬¬G by of_not_not`, then `suppose`. -/
private def insertedStep (proof : Proof) : Bool :=
  match proof with
  | .suffices reason _ (.term "of_not_not") (.suppose ..) =>
    !reason.hence &&
      (match reason.facts with | .only facts => facts.isEmpty | .all => false) &&
      (match reason.results with | .only names => names == #[`of_not_not] | .all => false)
  | _ => false

private def isSuppose : Proof → Bool
  | .suppose .. => true
  | _ => false

/-- The shared fixture: propositions `p` and `q`, with `hp : p`, `hq : q` and `nq : ¬q`. -/
private def withFixture (body : Interface → Expr → Expr → Expr → TermElabM Unit) :
    TermElabM Unit := do
  let env ← getEnv
  let roots := NameSet.ofList [``Not, ``False, ``absurd, ``Rule.note, ``Rule.suffices,
    `of_not_not]
  let signature ← match closure env roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient := env, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds }
  withLocalDeclD `p (.sort .zero) fun p => withLocalDeclD `q (.sort .zero) fun q =>
  withLocalDeclD `hp p fun _ => withLocalDeclD `hq q fun _ =>
  withLocalDeclD `nq (mkApp (mkConst ``Not) q) fun _ => do
    body interface (← formula "p") (← formula "q → p") (← formula "¬ q")

/-- S7's use premise. The pair differs in whether the contradiction uses the
supposition (`p` against it) or ignores it (`q` against `¬ q`). -/
elab "#contradiction_use_controls" : command => liftTermElabM <| withFixture fun interface atP _ _ => do
  let used := ["  Suppose for a contradiction that ¬ p", "  We have p", "    := hp",
    "  This is a contradiction"]
  let unused := ["  Suppose for a contradiction that ¬ p", "  We have ¬ q", "    := nq",
    "  We have q", "    := hq", "  This is a contradiction"]
  let parsed ← check interface (source "contradiction_used" "p" used) atP
  unless insertedStep parsed.proof && parsed.contradictions == #[#[1]] do
    throwError "contradiction control: the marked supposition did not elaborate to suffices and suppose"
  logInfo "CONTRADICTION_USED_ACCEPTED: suffices ¬¬p by of_not_not, suppose, core, kernel, surface"
  refusal "the supposition for a contradiction" <|
    discard <| check interface (source "contradiction_unused" "p" unused) atP
  logInfo "CONTRADICTION_UNUSED_REFUSED: a supposition for a contradiction that nothing uses"

/-- S4's order for an unmarked Suppose, one case for each outcome. -/
elab "#suppose_order_controls" : command => liftTermElabM <| withFixture fun interface atP implication _ => do
  let first ← check interface
    (source "order_implication" "q → p" ["  Suppose q", "  Then p, as desired", "    := hp"]) implication
  unless isSuppose first.proof && first.contradictions.isEmpty do
    throwError "order control (1): an implication's hypothesis was not a plain suppose"
  logInfo "ORDER_1_IMPLICATION: plain suppose, no use premise (the hypothesis is unused)"
  let second ← check interface (source "order_negation" "p"
    ["  Suppose ¬ p", "  We have p", "    := hp", "  This is a contradiction"]) atP
  unless insertedStep second.proof && second.contradictions == #[#[1]] do
    throwError "order control (2): the negation of the goal did not insert the suffices step"
  logInfo "ORDER_2_NEGATION: suffices ¬¬p by of_not_not inserted before suppose"
  refusal "the supposition for a contradiction" <| discard <| check interface
    (source "order_negation_unused" "p"
      ["  Suppose ¬ p", "  We have ¬ q", "    := nq", "  We have q", "    := hq",
       "  This is a contradiction"]) atP
  logInfo "ORDER_2_UNUSED_REFUSED: step (2) carries the use premise"
  refusal "has neither reading" <| discard <| check interface
    (source "order_neither" "p" ["  Suppose q", "  Then p, as desired", "    := hp"]) atP
  logInfo "ORDER_3_REFUSED: neither the hypothesis of an implication nor the negation of the goal"

/-- The negation form, the goal-False premise, and `Suppose not`. -/
elab "#contradiction_form_controls" : command => liftTermElabM <| withFixture fun interface atP implication negated => do
  let body (opener : String) := [s!"  {opener} q", "  We have ¬ q", "    := nq", "  This is a contradiction"]
  let marked ← check interface (source "negation_form" "¬ q"
    (body "Suppose, for a contradiction, that")) negated
  unless isSuppose marked.proof && marked.contradictions == #[#[]] do
    throwError "negation form control: expected plain suppose with the use premise"
  for malformed in ["Suppose, for a contradiction that", "Suppose, for a contradiction,",
      "Assume, for a contradiction, that"] do
    refusal "expected" <| discard <| Parser.parseStatement (source "negation_form" "¬ q" (body malformed))
  logInfo "NEGATION_FORM_ACCEPTED: plain suppose at goal ¬q, no classical step"
  refusal "must leave the goal False" <| discard <| check interface
    (source "not_false" "q → p" ["  Suppose for a contradiction that q",
      "  Then p, as desired", "    := absurd this (absurd hq nq)"]) implication
  logInfo "FALSE_GOAL_REFUSED: for a contradiction asserts the goal after it is False"
  let negatedGoal ← check interface (source "suppose_not" "p"
    ["  Suppose not", "  We have q", "    := absurd hp this", "  We have ¬ q", "    := nq",
     "  This is a contradiction"]) atP
  unless insertedStep negatedGoal.proof && negatedGoal.contradictions == #[#[1]] do
    throwError "Suppose not control: expected the suffices step"
  logInfo "SUPPOSE_NOT_ACCEPTED: Suppose not is the supposition of ¬p for a contradiction"

/-- The dropped construct, written in a source, is refused with its name. -/
elab "#dropped_construct_control" : command => liftTermElabM <| withFixture fun interface atP _ _ => do
  refusal "suppose^contra is not a construct of the core" <| discard <| check interface
    (source "dropped_construct" "p"
      ["  suppose^contra h : ¬ p", "  We have p", "    := hp", "  This is a contradiction"]) atP
  logInfo "DROPPED_CONSTRUCT_REFUSED: suppose^contra"

#contradiction_use_controls
#suppose_order_controls
#contradiction_form_controls
#dropped_construct_control
end ArtaCore.Input.ContradictionControls
