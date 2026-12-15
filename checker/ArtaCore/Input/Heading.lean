import ArtaCore.Input.DeclarationContext
import ArtaCore.Input.Grammar
import ArtaCore.Input.FrozenReadings
import ArtaCore.Input.HeadingFormulas

namespace ArtaCore.Input.Parser
open Lean Meta Elab Term

/-- Where and how a theorem's heading is read. -/
structure HeadingScope where
  /-- The theorem's section variables, which its heading leaves out. -/
  standing : FVarIdSet := {}
  /-- The theorem's reader state; `none` reads the heading in the interface's
  own environment. -/
  closure : Option HeadingClosure := none

/-- Preserve the first token's column for a multiline binder. -/
private def statementText (statement : Syntax) : TermElabM String := do
  let .original leading first .. := statement.getHeadInfo
    | throwError "heading: original statement text is unavailable"
  let some last := statement.getTailPos? | throwError "heading: no end of statement"
  let column := ((FileMap.ofString leading.str).toPosition first).column
  return String.ofList (List.replicate column ' ') ++ String.Pos.Raw.extract leading.str first last

/-- Match each recorded section variable to its leading position in the
theorem. A theorem's own parameter may subsequently be renamed in its heading. -/
def standingLocals (ctx : Telescope) (used : Array StandingName) : TermElabM FVarIdSet := do
  let locals := ctx.getFVarIds
  let mut uids : NameSet := {}
  let mut result := {}
  for (v, index) in used.zipIdx do
    let some id := locals[index]? | throwError "the theorem's standing variables do not fit its sequent"
    unless v.index == index && !uids.contains v.uid && (ctx.get! id).userName == v.name do
      throwError "section variable {v.name} does not match its place in the theorem telescope"
    uids := uids.insert v.uid
    result := result.insert id
  return result

private def verifyHeadingIn (i : Interface) (statement : Syntax) (ctx : Telescope) (goal : Expr)
    (scope : HeadingScope) : TermElabM HeadingBinders := do
  if let some closed := scope.closure then
    let used ← closed.standing
    let outer := standingTelescope ctx (← standingLocals ctx used)
    let expected := (← getConstInfo closed.target).type
    unless sameHeadingType outer (ctx.mkForall ctx.getFVars goal false) expected do
      throwError "parsed heading differs from the frozen theorem type"
    closed.readStatement (← statementText statement) ctx.getFVars.size i
  else withEnv i.ambient do
    checkHeadingTelescope i statement ctx goal scope.standing

/-- Check the written heading against its actual imported signature, including
the stated-term audit of carried proofs, before comparing it with the theorem.

The kernel's type must be the statement as read, compared structurally up to
bound names, not up to definitional equality (semantics, "The checker and
Lean's kernel"); only the binder annotations of the theorem's own parameters are not
compared (`withoutParameterInfo`). A heading states every binder of the theorem except its
section variables, `scope.standing`: the binders that come from the section's
variables (`Throughout`), not from the theorem's own declaration. Lean places
them before the theorem's own binders. Each parameter the heading states
is the theorem's binder there; `headingTelescope` gives each the name the proof may write. -/
def verifiedHeadingBinders (i : Interface) (statement : Syntax) (ctx : Telescope) (goal : Expr)
    (scope : HeadingScope := {}) : TermElabM (Array Name) := do
  -- Instance results cached under one reader state must not answer in another.
  Meta.resetSynthInstanceCache
  try
    let binders ← withRef statement <| verifyHeadingIn (withProseReading i) statement ctx goal scope
    return binders.conclusion
  finally Meta.resetSynthInstanceCache

def verifyHeading (i : Interface) (statement : Syntax) (ctx : Telescope) (goal : Expr)
    (scope : HeadingScope := {}) : TermElabM Unit :=
  discard <| verifiedHeadingBinders i statement ctx goal scope

/-- The telescope a proof reads: the theorem's, with each binder its heading states under the
name the heading gives it. The statement as read is compared with the theorem up to bound names
(semantics, "The checker and Lean's kernel"), so the heading's names are the text's: `Let b ∈ ℕ`
over a theorem stated `∀ a, …` binds `b`, and the proof writes `b`; so for a supposition the
heading calls `hz` where the theorem's binder is `h`. A parameter the heading leaves unnamed gets a
name no text can write, so a proof names only what its text declares. Where the heading's
parameters do not align with the theorem's binders, the telescope is unchanged, and
`verifyHeading` refuses the heading; so too where a formula fails the kind screen
(`screenHeading`), which runs before anything is elaborated. -/
def headingTelescope (i : Interface) (statement : Syntax) (ctx : Telescope)
    (standing : FVarIdSet := {}) (closure : Option HeadingClosure := none) : TermElabM Telescope := do
  if let some closed := closure then
    let used ← closed.standing
    discard <| standingLocals ctx used
    let xs := ctx.getFVars
    let names ← closed.readStatement (← statementText statement) xs.size i
    return nameHeadingBinders ctx (xs.extract used.size xs.size) names.parameters
  withEnv i.ambient <| inHeadingContext (standingTelescope ctx standing) do
    let saved ← saveState
    let parameters ← try (← screenHeading i statement).parameters
      catch _ => saved.restore; return ctx
    let stated := ctx.getFVars.filter (!standing.contains ·.fvarId!)
    unless parameters.size == stated.size do return ctx
    return nameHeadingBinders ctx stated (parameters.map (·.name.getId))

end ArtaCore.Input.Parser
