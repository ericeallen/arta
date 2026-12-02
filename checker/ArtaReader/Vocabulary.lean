import Lean

/-!
# The words that begin a claim

Mathematicians vary the word that introduces a claim, and authors differ in which they
use: Axler never writes "since" or "therefore" in 521 proofs, while Judson writes "since"
166 times in every 1000 sentences. ArtaReader groups the words by
what they assert about the argument and accepts an author's choice within a group. The
assertion, not the word, is what a reader must know, and it is checked, so a synonym
costs nothing in precision.

This table is the single source for these words: the general sentence's leads (the note group,
which asserts nothing) and its reason words (every other group) are generated from it
(`Arta.declareSentenceWords`), and `arta vocabulary` prints it for the specification.
-/

namespace Arta

/-- What a claim word asserts about the argument, beyond the claim itself. -/
inductive Word where
  /-- Nothing beyond the claim. -/
  | note
  /-- The claim follows from the argument so far. -/
  | consequence
  /-- The claim follows from the latest fact. -/
  | latest
  /-- The claim follows from the latest equation. -/
  | equation
  /-- The step is easy. -/
  | clearly
  /-- The claim is already known. -/
  | recall
  /-- The claim restates the preceding fact. -/
  | restatement
  /-- The claim holds by unfolding definitions. -/
  | definition
  /-- The claim follows from the induction hypothesis. -/
  | induction
  deriving DecidableEq, Repr, Inhabited

/-- What a word asserts, and how the assertion is checked, for the specification. -/
def Word.assertion : Word → String
  | .note => "nothing beyond the claim"
  | .consequence => "the claim follows from the argument so far: its justification uses a \
      fact introduced since the last variable introduced alone"
  | .latest => "the claim follows from the latest fact: its justification uses that fact"
  | .equation => "the claim follows from the latest equation (or chain of equations ending in `≠`): its justification uses it"
  | .clearly => "the step is easy: every link closes by inspection"
  | .recall => "the claim is already known: it is a hypothesis, or it cites a result"
  | .restatement => "the claim restates the preceding fact: it is that statement with \
      definitions unfolded"
  | .definition => "the claim holds by unfolding definitions: it is a known fact with \
      definitions unfolded, or relates two sides that are equal by definition"
  | .induction => "the claim follows from the induction hypothesis: its justification uses \
      it"

/--
The phrases that begin a sentence before its move, by what they assert: the leads, which assert
nothing (`.note`), and the reason words. A bracketed word is optional. Any phrase may be followed
by a comma. Phrases that share their first words with another reason are not here but with that
reason: `By …` in `By X,`; `This implies that`, `The equation above shows that` and `Our induction
hypothesis implies that` are subjects, what a subject's list cites (`Arta.subjectReason`). `Similarly` is not one: it replays an argument, which
`Arta.similarlySentence` checks.
-/
def claimWords : List (Word × List String) := [
  (.note, ["Note [that]", "Also", "Furthermore", "Moreover", "Then", "But", "But then", "Yet",
    "However", "Indeed", "Of course", "Conversely", "We have", "Now", "Finally"]),
  (.consequence, ["Hence", "Thus", "So", "Therefore", "Consequently", "It follows that",
    "We see that", "We deduce that", "We conclude that", "In particular"]),
  (.clearly, ["Clearly"]),
  (.recall, ["Recall [that]", "We know that"]),
  (.restatement, ["That is"])
]

/-- One word of a phrase, and whether it is optional. -/
structure PhraseWord where
  text : String
  optional : Bool

/-- The words of a phrase such as `Note [that]`. -/
def phraseWords (phrase : String) : List PhraseWord :=
  (phrase.splitOn " ").filter (!·.isEmpty) |>.map fun w =>
    if w.startsWith "[" && w.endsWith "]" then
      { text := ((w.drop 1).dropEnd 1).toString, optional := true }
    else { text := w, optional := false }

/-- A name for the syntax of a phrase: `Note [that]` is `Note_that`. -/
def phraseName (phrase : String) : String :=
  "_".intercalate ((phraseWords phrase).map (·.text))

/-- The words of a phrase that are not optional, as the core records a lead: `Note [that]` is
`Note`. -/
def phraseSpelling (phrase : String) : String :=
  " ".intercalate (((phraseWords phrase).filter (!·.optional)).map (·.text))

/-- The phrase of the word table that a lead's or a reason word's syntax kind names, with its
word: `Arta.Lead.Note_that` names `Note [that]`, `Arta.ReasonWord.Hence` `Hence`
(`Arta.declareSentenceWords`). -/
def sentenceWordOf? (kind : Lean.Name) : Option (Word × String) :=
  if !((`Arta.Lead).isPrefixOf kind || (`Arta.ReasonWord).isPrefixOf kind) then none else
  let simple := match kind with
    | .str _ s => s
    | _ => ""
  claimWords.findSome? fun (word, phrases) =>
    (phrases.find? (phraseName · == simple)).map (word, ·)

end Arta
