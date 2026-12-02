import ArtaReader.Completion
import ArtaReader.WordFormulas

/-!
# The goal `the desired result` names

`the desired result`, a word formula (`ArtaReader.WordFormulas`), is the goal in force at the sentence
it is written in. Every sentence form's elaboration is
wrapped here, once, so that it sets that goal before its formulas are elaborated
(`WordFormulas.withDesiredResult`): `If ℓ = 0, then the desired result holds := j`, `By X, the
desired result holds`. A sentence inside another, as in `To prove that p, S`, sets it again, to
the goal `S` is at. The validator sets it the same way, to the goal it tracks at each sentence.
The same wrapper gives labels the goals they are read among (`ArtaReader.Labels`).
-/

namespace Arta

open Lean Elab Tactic

/-- The option by which the wrapper knows the sentence it is elaborating again, its position plus
one, as `Arta.collectSentence` knows it. Never set by a text. -/
def desiredResultAt : Name := `arta.desiredResultAt

/-- A sentence, elaborated by its own elaborators with the goal open at it the goal `the desired
result` names. Final (`no_fallback`), so that a sentence is never elaborated twice. -/
@[no_fallback] def withSentenceGoal : Tactic := fun stx => do
  let some here := stx.getPos? | throwUnsupportedSyntax
  let marker := here.byteIdx + 1
  if (← getOptions).get desiredResultAt 0 == marker then throwUnsupportedSyntax
  let some goal := (← getUnsolvedGoals).head? | throwUnsupportedSyntax
  let target ← instantiateMVars (← goal.getType)
  -- What labels name in the sentence's formulas: the conditions of the goals here, found only if
  -- a label formula is read (`Labels.itemsAt`).
  let labels : Labels.Scope := { goals := ← getGoals, outside := ← openGoalsOutside }
  Labels.withScope labels <| WordFormulas.withDesiredResult target do
    withOptions (·.set desiredResultAt marker) (evalTactic stx)

-- Wrap every sentence form declared so far in `withSentenceGoal`, tried before the form's own
-- elaborators and the checks before them. Run once, here, rather than declared as a command,
-- which would reserve its name as a keyword.
run_cmd do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    Command.elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.withSentenceGoal))

end Arta
