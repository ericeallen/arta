import ArtaCore.Input.Producer
import Mathlib

set_option autoImplicit false

/-! Output-term confinement experiments, not confined tactic search.
Each experiment exports the finite interface footprint of its term and type.
Its measured candidate theory is the observed result footprint outside the
data/core background. This is not a preselected production closer registry. -/
namespace ArtaCore.Input.CloserControls
open Lean Meta Elab Term Command

axiom HiddenProposition : Prop
@[simp] axiom hiddenResult : HiddenProposition

private structure Control where
  name : String
  statement : String
  proof : String

private def controls : Array Control := #[
  { name := "simp", statement := "∀ n : Nat, 0 + n = n", proof := "by intro n; simp" },
  { name := "rw", statement := "∀ n : Nat, 0 + n = n", proof := "by intro n; rw [Nat.zero_add]" },
  { name := "omega", statement := "∀ a b : Nat, a ≤ b → a + 1 ≤ b + 1",
    proof := "by intro a b hab; omega" },
  { name := "linarith", statement := "∀ a b : Rat, a ≤ b → a + 1 ≤ b + 1",
    proof := "by intro a b hab; linarith" },
  { name := "ring", statement := "∀ x y : Int, (x + y)^2 = x^2 + 2*x*y + y^2",
    proof := "by intro x y; ring" }]

private def emit (message : String) : CheckM Unit := do
  let stream ← IO.getStderr
  stream.putStrLn message
  stream.flush

private def require (condition : Bool) (message : String) : CheckM Unit := do
  unless condition do throwError "closer control failed: {message}"

private def parse (ambient : Environment) (source : String) : CheckM Syntax :=
  match Parser.runParserCategory ambient `term source with
  | .ok stx => pure stx
  | .error message => throwError "closer control parse failed: {message}"

private def synthesize (ambient : Environment) (source : String)
    (expected : Option Expr) : CheckM Expr := do
  let stx ← parse ambient source
  withEnv ambient <| withLCtx {} #[] do
    let term ← instantiateMVars (← elabTermAndSynthesize stx expected)
    match inlineNewDeclarations ambient (← getEnv) term with
    | .ok e => pure e
    | .error e => throwError "{e}"

private def resultNames (ambient : Environment) (names : Signature) : CheckM Signature :=
  withEnv ambient do
    let mut results : Signature := {}
    for name in names do
      let some ci := ambient.toKernelEnv.find? name | throwError "unknown control constant {name}"
      if ← isProp ci.type then results := results.insert name
    pure results

private def without (names removed : Signature) : Signature :=
  names.foldl (init := {}) fun kept name =>
    if removed.contains name then kept else kept.insert name

private def refusesOutside (action : CheckM Unit) (named : Option Name := none) : CheckM String := do
  let reason ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let expected := match named with
    | some name => s!"constant outside signature: {name}"
    | none => "constant outside signature:"
  match reason with
  | none => throwError "closer control unexpectedly accepted; expected {expected}"
  | some message =>
    require ((message.splitOn expected).length > 1)
      s!"wrong refusal: expected {expected}, got {message}"
    pure message

private structure Footprint where
  base : Signature
  theory : Signature
  allowed : Signature
  results : Signature

private def footprint (ambient : Environment) (proof statement : Expr) : CheckM Footprint := do
  let mentioned := constants proof ++ constants statement
  let exported ← closed ambient (mentioned.insert ``Eq.refl)
  let exportedResults ← resultNames ambient exported
  let data := without exported exportedResults
  let base ← closed ambient (data.insert ``Eq.refl)
  let results ← resultNames ambient (constants proof)
  let theory := without results base
  let allowed ← closed ambient (base ++ theory ++ constants statement)
  pure { base, theory, allowed, results }

private def removeResult (ambient : Environment) (proof statement : Expr)
    (f : Footprint) : CheckM Unit := do
  let mut discriminating : Option (Name × Signature) := none
  for result in f.theory do
    let remaining := without f.theory {result}
    let reduced ← closed ambient (f.base ++ remaining ++ constants statement)
    if !reduced.contains result then
      discriminating := some (result, reduced)
      break
  match discriminating with
  | none => emit "  no discriminating result: data/core or other retained types carry every candidate"
  | some (result, reduced) =>
    let message ← refusesOutside (typed ambient reduced {} proof statement) (some result)
    emit s!"  removed result {result}: {message}"

private def runControl (ambient : Environment) (control : Control) : CheckM Unit := do
  emit s!"closer {control.name}: generating term in ambient reader"
  let statement ← synthesize ambient control.statement (some (.sort .zero))
  let started ← IO.monoMsNow
  let proof ← synthesize ambient control.proof (some statement)
  let generated := (← IO.monoMsNow) - started
  let beforeClosure ← IO.monoMsNow
  let f ← footprint ambient proof statement
  let closureMillis := (← IO.monoMsNow) - beforeClosure
  let beforeCheck ← IO.monoMsNow
  typed ambient f.allowed {} proof statement
  let checkMillis := (← IO.monoMsNow) - beforeCheck
  emit s!"  output results={f.results.size}, candidate theory={f.theory.size}, background={f.base.size}, scoped signature={f.allowed.size}; generation={generated}ms, footprint={closureMillis}ms, kernel+replay={checkMillis}ms"
  removeResult ambient proof statement f

private def hiddenSimpControl (ambient : Environment) : CheckM Unit := do
  emit "closer hidden-simp: registered ambient result, declared empty theory"
  let statement := Lean.mkConst ``HiddenProposition
  let proof ← synthesize ambient "by simp" (some statement)
  -- @[simp] registers a generated theorem converting a proposition to `= True`.
  -- Inspect the actual proof head instead of assuming it names the source axiom.
  let hidden := (constants proof).toList.find? fun name =>
    name == ``hiddenResult || Name.isPrefixOf ``hiddenResult name
  let some hidden := hidden | throwError "ambient simp did not use its registered hidden theorem"
  emit s!"  ambient simp used {hidden}"
  let f ← footprint ambient proof statement
  require (!f.base.contains hidden)
    "data/core closure already carries the hidden result; this control does not discriminate"
  typed ambient f.allowed {} proof statement
  let emptyTheory ← closed ambient (f.base ++ constants statement)
  let message ← refusesOutside (typed ambient emptyTheory {} proof statement)
  emit s!"  ambient output names hiddenResult; empty theory refuses: {message}"
  -- Removing just this named result distinguishes it even if simp's output also
  -- names logical plumbing outside the tiny declared core.
  let remaining := without f.theory {hidden}
  let withoutHidden ← closed ambient (f.base ++ remaining ++ constants statement)
  require (!withoutHidden.contains hidden)
    "other retained result types carry hiddenResult; this control does not discriminate"
  let message ← refusesOutside (typed ambient withoutHidden {} proof statement) (some hidden)
  emit s!"  deleting hiddenResult alone refuses: {message}"

elab "#closer_controls" : command => liftTermElabM do
  let ambient ← getEnv
  for control in controls do
    let (_, measurements) ← (runControl ambient control).run {}
    logInfo m!"closer {control.name}: {measurements.kernelCalls} kernel calls, {measurements.replayMillis}ms replay"
  let (_, measurements) ← (hiddenSimpControl ambient).run {}
  logInfo m!"hidden simp confinement passed: {measurements.kernelCalls} kernel calls"

#closer_controls
end ArtaCore.Input.CloserControls
