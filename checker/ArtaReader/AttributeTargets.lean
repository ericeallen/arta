import ArtaReader.Theorems

/-!
# A heading after `attribute`

Lean's `attribute [a] x y` reads names until something that is no name. The words that begin a
ArtaReader heading are not reserved (`ArtaReader/Reserved.lean`), so it reads `Definition` or `Theorem`
on the next line as one more name, and the rest of the heading as an error of its own. The parser
cannot stop there: Lean's reading is the longer, and the longest reading wins. So the command is
refused here, saying what happened, in place of `Unknown constant Definition`.
-/

namespace Arta.AttributeTargets

open Lean Elab Command

/-- The words, none reserved, that begin a ArtaReader command: a heading, and `Throughout`. -/
def commandWords : List String :=
  "Throughout" :: (Theorems.HeadingKind.definition :: Theorems.resultKinds).map (·.word)

/-- Why `attribute` may not take `word`, the word it read from a heading, as a name. -/
def headingReadAsName (word : String) : MessageData :=
  m!"`{word}` begins an ArtaReader heading, but `attribute` reads every name after it as one more to \
    mark, up to a Lean keyword, and `{word}` is not reserved. Nothing is marked and this heading \
    is not read, which any error just after this one follows from. Write the `attribute` line \
    where a Lean command follows it, such as `section`, `open` or `end`, or give the heading after \
    it a docstring, which also ends the names"

/-- Refuse an `attribute` command that has read a heading's word as a name; a constant of that
name is a name. Otherwise it declines, and Lean's own elaborator runs. -/
@[command_elab Lean.Parser.Command.attribute]
def refuseHeadingAsTarget : CommandElab := fun stx => do
  for target in stx[4].getArgs do
    let word := target.getId.eraseMacroScopes.toString
    if commandWords.contains word && (← liftCoreM (resolveGlobalName target.getId)).isEmpty then
      throwErrorAt target (headingReadAsName word)
  throwUnsupportedSyntax

end Arta.AttributeTargets
