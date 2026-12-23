import ArtaCore.Examples.Run

/-! Retry every formerly set-aside theorem. A refusal records its actual first
failure and does not abort the remaining independent attempts. Acceptance still
requires unchanged bytes, heading and body controls, the kernel, the core, and
all surface premises. Each target uses its reviewed manifest entry. -/
namespace ArtaCore.Examples
open Lean Meta Elab Term Command
open ArtaCore ArtaCore.Input

private structure Retry where
  target : Name
  origins : Array Nat
  before : String
  after : String
  keepGoalBinders : Nat := 0
  required : Bool := false

private def retry (name : String) : Option Retry :=
  match name with
  | "inner_basic" => some {
      target := ``Corpus.Axler.inner_basic
      origins := #[]
      before := "= star a ⋅ ⟪u, v⟫, as desired"
      after := "= 0, as desired" }
  | "norm_basic" => some {
      required := true
      target := ``Corpus.Axler.norm_basic
      origins := #[483, 484, 486, 488, 490, 492, 496,
        497, 497, 497, 497, 497, 497, 505, 508, 510, 512]
      before := "Then ‖a • v‖ = ‖a‖ ⋅ ‖v‖, as desired"
      after := "Then ‖a • v‖ = 2 ⋅ ‖a‖ ⋅ ‖v‖, as desired" }
  | "orthogonality_zero" => some {
      required := true
      target := ``Corpus.Axler.orthogonality_zero
      origins := #[540, 541, 542, 545, 546]
      before := "By inner_definite, v is orthogonal to v ↔ v = 0, as desired"
      after := "By inner_definite, v is orthogonal to v ↔ v ≠ 0, as desired" }
  | "orthogonal_decomposition" => some {
      target := ``Corpus.Axler.orthogonal_decomposition
      origins := #[575, 577, 579, 581, 583, 583, 583, 583, 583, 589]
      before := "Thus u = c • v + w ∧ w is orthogonal to v, as desired"
      after := "Thus u ≠ c • v + w ∧ w is orthogonal to v, as desired" }
  | "cauchy_schwarz" => some {
      target := ``Corpus.Axler.cauchy_schwarz
      origins := #[]
      before := "By inequality, ‖⟪u, v⟫‖ ≤ ‖u‖ ⋅ ‖v‖ ∧"
      after := "By inequality, ‖⟪u, v⟫‖ < ‖u‖ ⋅ ‖v‖ ∧" }
  | "triangle_inequality" => some {
      target := ``Corpus.Axler.triangle_inequality
      origins := #[]
      before := "By inequality, ‖u + v‖ ≤ ‖u‖ + ‖v‖ ∧"
      after := "By inequality, ‖u + v‖ < ‖u‖ + ‖v‖ ∧" }
  | "norm_sq_orthonormal_combination" => some {
      target := ``Corpus.Axler.norm_sq_orthonormal_combination
      origins := #[]
      before := "Then ∀ a : Fin m → F, ‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2, as desired"
      after := "Then ∀ a : Fin m → F, ‖∑ k, a k • e k‖ ^ 2 = 1 + ∑ k, ‖a k‖ ^ 2, as desired"
      keepGoalBinders := 1 }
  | "orthonormal_length_dim" => some {
      required := true
      target := ``Corpus.Axler.orthonormal_length_dim
      origins := #[186, 188, 191]
      before := "Then IsOrthonormalBasis V e, as desired"
      after := "Then ¬ IsOrthonormalBasis V e, as desired" }
  | "orthonormal_expansion" => some {
      target := ``Corpus.Axler.orthonormal_expansion
      origins := #[201, 202, 204, 206, 207, 208, 212, 213, 214, 216,
        218, 219, 221, 227, 228, 229, 231, 233, 235]
      before := "Hence ⟪u, v⟫ = ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫, as desired"
      after := "Hence ⟪u, v⟫ ≠ ∑ k, ⟪u, e k⟫ ⋅ star ⟪v, e k⟫, as desired" }
  | _ => none

/-- Unsupported candidates may be set aside; published examples and fuzzer
failures must abort the pipeline. -/
def captureRetryFailure (required : Bool) (action : TermElabM Unit) : TermElabM (Option String) := do
  try
    action
    return none
  catch error =>
    if required || RecordFuzzer.isFailure error then throw error
    return some (← error.toMessageData.toString)

elab "#retry_6ab " name:str : command => liftTermElabM do
  let name := name.getString
  let some attempt := retry name | throwError "no alternative proof for {name}"
  withTheReader Core.Context (fun ctx => { ctx with currNamespace := `Corpus.Axler }) do
    let failure ← captureRetryFailure attempt.required do
      runOne name attempt.target attempt.origins attempt.before attempt.after
        "Show states a different goal" attempt.keepGoalBinders (includeStudy := !attempt.required)
    if let some failure := failure then
      logInfo m!"SET ASIDE {name}: {failure}"
    else logInfo m!"ADMITTED {name}: kernel, independent core, surface premises and both mutations"

private def checkReleaseExample (key : String) (input : ReleaseInput) : TermElabM Unit := do
  let currNamespace := match input with
    | .published => `Corpus.Axler
    | .manuscript target _ => target.getPrefix
  withTheReader Core.Context (fun ctx => { ctx with currNamespace }) do
    match key with
    | "orthonormal_linIndep" => checkOrthonormalLinIndep input
    | "parallelogram" => checkParallelogram input
    | _ =>
      if let some attempt := retry key then
        unless attempt.required do
          match input with
          | .published => throwError "no published proof for {key}"
          | .manuscript target _ => throwError "no reviewed release interface for {target}"
        -- Published and manuscript drivers open just these two names for the extension examples.
        let openDecls := OpenDecl.explicit `im ``RCLike.im ::
          OpenDecl.explicit `re ``RCLike.re :: (← getOpenDecls)
        withTheReader Core.Context (fun ctx => { ctx with openDecls }) do
          runOne key attempt.target attempt.origins attempt.before attempt.after
            (keepGoalBinders := attempt.keepGoalBinders) (input := input)
          if input.isPublished then
            logInfo m!"ADMITTED {key}: kernel, independent core, surface premises and both mutations"
      else
        if input.isPublished then
          IO.FS.createDirAll ".cache/prototype/parser"
        checkParserExample key input

/-- Check one published proof with its heading and body controls, export and record fuzzer. -/
def checkPublishedExample (key : String) : TermElabM Unit :=
  checkReleaseExample key .published

/-- The same frozen interfaces and proof checks as the published drivers. The caller
supplies the name already selected by the release theorem index. -/
def checkReleasedManuscript (key : String) (target declaringModule : Name) : TermElabM Unit :=
  checkReleaseExample key (.manuscript target declaringModule)

end ArtaCore.Examples
