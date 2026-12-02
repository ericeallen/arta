import ArtaReader.IdentificationRegistry

/-!
# Justification by an adopted identification

Normalize the two sides of an equality with exactly the adopted preservation equations.
There is no ambient simplification set, congruence registry, simproc or hypothesis search.
The resulting proof uses the book's adoption statements, so its dependencies record which
conventions it actually needed.
-/

namespace Arta.Identification

open Lean Meta Elab Tactic

/-- Close a fully determined equality by the adopted equations alone. Failure leaves the
goal untouched; a convention never chooses an unknown side or leaves a new obligation. -/
def close (goal : MVarId) : Term.TermElabM Unit := goal.withContext do
  let names := active.getState (← getEnv)
  if names.isEmpty then throwError "no identification convention is adopted in this scope"
  let type ← instantiateMVars (← goal.getType)
  if type.hasExprMVar then
    throwError "identification requires both sides of the equality to be determined"
  let some (_, lhs, rhs) := type.eq?
    | throwError "identification justifies an equality, by its preservation equations"
  let mut lemmas : SimpTheorems := {}
  for name in names do
    let parameters := (adoptionFor? (← getEnv) name).map (·.parameters) |>.getD #[]
    if parameters.isEmpty then
      lemmas ← lemmas.addConst name
    else
      let sections := (← read).sectionFVars
      let arguments := parameters.filterMap (sections.find? ·)
      let locals ← getLCtx
      -- A later standing declaration may replace a variable, and a theorem may omit it.
      -- Neither permits this convention to choose another variable with the same name.
      unless arguments.size == parameters.size &&
          arguments.all (fun x => locals.contains x.fvarId!) do continue
      let levelsBefore ← Term.getLevelNames
      -- Specialize exactly the declared parameters. App-builder elaboration also fills
      -- subsequent implicit binders (for example a sum's index type), but these must
      -- remain universally quantified for the simplifier to instantiate at each use.
      let proof ← mkConstWithFreshMVarLevels name
      let proof := mkAppN proof arguments
      check proof
      let proof ← Term.levelMVarToParam (← instantiateMVars proof)
      let levels := (← Term.getLevelNames).filter (!levelsBefore.contains ·)
      lemmas ← lemmas.add (.decl name) levels.toArray proof
  let ctx ← Simp.mkContext
    (config := {
      decide := false, contextual := false, zetaDelta := true, implicitDefEqProofs := false })
    (simpTheorems := #[lemmas]) (congrTheorems := {})
  let (left, _) ← simp lhs ctx (discharge? := some fun _ => pure none)
  let (right, _) ← simp rhs ctx (discharge? := some fun _ => pure none)
  unless ← withReducible (isDefEq left.expr right.expr) do
    throwError "the two sides are not equal after normalization by the adopted identifications\n\
      left: {left.expr}\nright: {right.expr}"
  let proof ← mkEqTrans (← left.getProof) (← mkEqSymm (← right.getProof))
  goal.assign proof

/-- Close an equality with precisely the preservation facts of the identifications adopted
by `Throughout, we think of ….`; no other simplification facts are used. -/
syntax (name := identificationTactic) &"identification" : tactic

@[tactic identificationTactic] def elabIdentification : Tactic := fun _ => do
  close (← getMainGoal)
  replaceMainGoal []

end Arta.Identification
