import ArtaReader.Budget

/-!
# An expression written for a later command

A definition finds a type, as that of a function that its equations define, and writes it into the command that declares
it, which reads it again. Lean's print need not say what was printed: `{n : Int // n ≤ 5}` prints as `{ n // n ≤ 5 }`,
which is read over ℕ. `Term.exprToSyntax` holds an expression only as long as the elaboration that it is made in. So a
print counts here only if it reads back as the expression (`syntaxOf`).
-/

namespace Arta

open Lean Meta Elab Term

/-- Whether `stx` reads as `e` here, up to reducible definitions and whatever a command says after it: a type that is
defined as another is another type, nothing may be left to a default, as the type of a numeral is, and no universe may
be open that `e` does not leave open too. -/
def readsAs (stx : Term) (e : Expr) : TermElabM Bool := do
  let saved ← saveState
  let same? ← Unanswered.trial? <| withNewMCtxDepth do
    let read ← elabTerm stx none
    synthesizeSyntheticMVars (postpone := .yes)
    let read ← instantiateMVars read
    if read.hasExprMVar then return false
    let universes := (collectLevelMVars {} read).result
    unless ← withReducible <| isDefEq read e do return false
    let universes ← universes.mapM fun u => instantiateLevelMVars (.mvar u)
    return universes.all (·.isMVar) && universes.allDiff
  saved.restore
  return same?.getD false

/-- The syntax of `e` for a later command: Lean's print, if that reads back here as `e` (`readsAs`), or else the print
that names every argument, or also every universe. Where none does, the command would speak of something else, so this
is an error. -/
def syntaxOf (e : Expr) : TermElabM Term := do
  let explicit (o : Options) : Options := pp.natLit.set (pp.proofs.set (pp.explicit.set o true) true) true
  for options in [id, explicit, fun o => pp.universes.set (explicit o) true] do
    let stx ← withOptions options <| PrettyPrinter.delab e
    if ← readsAs stx e then return stx
  throwError "this needs the type{indentExpr e}\nin a command of its own, but Lean does not read its print of the type \
    back as the same type; define a name for the type, and use the name"

end Arta
