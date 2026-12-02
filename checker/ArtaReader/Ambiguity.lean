import Lean

/-!
# Sentences that read two ways

When two sentence forms of the same priority read the same words (`Arta.sentence`), or a
tactic reads them as a sentence does, the parser keeps both readings, and Lean would run the
first, whatever the text means. A reading that fails without a message then leaves the
proof incomplete with no error: "Then 8.20 shows that p" was read as the claim word `Then`
with the claim `8.20 shows that p`, and the proof stopped there silently. A sentence that
reads two ways is an error here instead; the language resolves the tie by giving one form
priority, as `Let` and the cited-subject sentence have it.
-/

namespace Arta

open Lean Elab Tactic

/-- Whether a reading of a sentence is one of ArtaReader's sentence forms. -/
def isArtaSentence (reading : Syntax) : Bool :=
  (`Arta).isPrefixOf reading.getKind

/-- A sentence with two readings, one of them ArtaReader's, is an error; any other tie is
Lean's to resolve. The error does not fall back to Lean's own handling of a tie, which would
run the first reading after all. -/
@[tactic choice, no_fallback] def rejectAmbiguousSentence : Tactic := fun stx => do
  let readings := stx.getArgs
  unless readings.any isArtaSentence do throwUnsupportedSyntax
  let forms := readings.toList.map fun reading => m!"`{reading.getKind}`"
  throwErrorAt stx m!"this sentence reads {readings.size} ways, as {MessageData.joinSep forms ", "}; \
    ArtaReader would take the first, whatever the text means. One form needs priority over the \
    others: a defect of the language"

end Arta
