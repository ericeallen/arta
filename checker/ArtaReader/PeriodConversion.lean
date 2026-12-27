import ArtaReader.Theories

/-!
# Taking the periods out of an old text

Arta v0.4.1 ended each sentence of a statement with a period. A sentence ends by its layout now, and
the reader refuses the period. `Draft.cleanCommand` takes the periods out of one command: it reads
the command, deletes the point that the reader refuses, if that point is a period, and reads the
command again, until it reads.

**What is deleted.** Only a point for which the reader refuses the command, and nothing but that. An
ordinary reading says where the command is refused and why. A second reading of the same text, which
differs in nothing but what its error holds (`Points.conversionOption`), says for which point. The two
must agree (`refusalOf?`). Then the point is a period if one of these holds (`isPeriod`):

* it stands where v0.4.1 ended the sentence with a period (`Points.Refusal.endedSentence`), also after
  a digit, `Suppose n = 2.`: no number of an old text ends there;
* it is a final period as the reader has it, and the reader's grammar is known to be the author's:
  no command failed before it, in this module or in one that it imports.

The second needs its condition. A command that failed may have been the one that declares a notation,
and without the postfix `⁺.` the reader takes the point of `n⁺.` for a period, if there is a postfix
`⁺`. The first needs none: an old text has its period there in any grammar.

**In which form a command is read.** Several forms may begin with the same words, and Lean tells only of
the one that gets furthest. For a result in sentences that can be another form than its own. Lean's own
`Theorem 3.8 name x y : type` takes words for names, so it reads `(a title) Let U be a vector space`
too, and may go on past the period, or read an old text to its end. And since a sentence may begin with
a bracket, `(cited: Source, Theorem 3.8)` is read as the beginning of one, which then has the points of
the whole statement. So a command is first read without these two (`inSentences`). If that does not
convert it, it is read as the reader reads it, since a numbered theorem may well be Lean's.

**What stops a run.** Any other fault of the reading, and any other point that is refused: a number's,
which may be a number or a sentence's end, and a period between two sentences on one line, where the
author has to break the line. A sentence loses one period and no more: in `Then f 1..` the point that
is left may be a number's or a second period, and only the author knows which.

A command that reads stays as it is, so a text without periods comes back unchanged. Nothing here is
elaborated: what a command that reads then means is its caller's concern.
-/

namespace Arta.PeriodConversion

open Lean Parser

/-- A period deleted from a text: where its sentence begins and where it stood, as bytes of the text
that was given. -/
structure Deletion where
  start : Nat
  dot : Nat
  deriving BEq, Repr, ToJson, FromJson

/-- A text without the periods deleted so far, which stand in the order of the text. -/
structure Draft where
  text : String
  deletions : Array Deletion := #[]
  deriving Repr

/-- A fault of a text that is no period: where it is, as a byte of the text that was given, and what
is said of it. -/
structure Fault where
  byte : Nat
  message : String
  deriving Inhabited, BEq, Repr, ToJson, FromJson

/-- Where the byte `byte` of the draft stands in the text that was given. -/
def Draft.given (draft : Draft) (byte : Nat) : Nat :=
  draft.deletions.foldl (fun place deletion => if deletion.dot ≤ place then place + 1 else place) byte

/-- `draft` without the byte `dot`, the period of the sentence that begins at `start`. -/
def Draft.delete (draft : Draft) (start dot : Nat) : Draft :=
  let text := draft.text
  { text := String.Pos.Raw.extract text 0 ⟨dot⟩ ++
      String.Pos.Raw.extract text ⟨dot + 1⟩ text.rawEndPos
    deletions := (draft.deletions.push { start := draft.given start, dot := draft.given dot }).qsort
      (·.dot < ·.dot) }

/-- A reading of one command, always the same one, in a text: the ordinary one, or the one for the
converter (`Points.conversionOption`). It reports each failure as an error and leaves nothing out. -/
abbrev Reading := (forConversion : Bool) → (text : String) → ParserState

/-- `parser` from `start` on, in the scope of `scope`, with no failure collected. -/
def readingOf (parser : ParserFn) (scope : ParserModuleContext) (fileName : String)
    (start : String.Pos.Raw) : Reading := fun forConversion text =>
  let options := withoutCollecting scope.options
  let options := if forConversion then options.setBool Points.conversionOption true else options
  (andthenFn whitespace parser).run (mkInputContext text fileName) { scope with options }
    (getTokenTable scope.env) { cache := initCacheForInput text, pos := start }

/-- `scope`, in which a result under its heading is read in sentences: neither as Lean's own numbered
theorem, nor with its citation as the beginning of a sentence (see the module's description). -/
def inSentences (scope : ParserModuleContext) : ParserModuleContext :=
  let read := categoryParserFnExtension.getState scope.env
  let readInSentences : CategoryParserFn := fun category c s =>
    if category == `command && !(Theorems.resultPrefix.fn c s).hasError then
      Theorems.resultHeading.fn c s
    else if [`arta_preamble_sentence, `arta_conclusion].contains category &&
        Layout.wordsAt c s s.pos == ["(", "cited"] then
      s.mkError "a sentence"
    else read category c s
  { scope with
    env := categoryParserFnExtension.setState scope.env readInSentences (asyncMode := .local) }

/-- The refusal of a point that is all the fault of a text, by its ordinary reading `plain` and by
the converter's, `asked`: both end in its error, where it is reported, and neither recovered from
another. -/
def refusalOf? (plain asked : ParserState) : Option Points.Refusal := do
  let [tag] := (← asked.errorMsg).expected | none
  let refusal ← Points.Refusal.ofTag? tag
  let isAllOf (s : ParserState) (forConversion : Bool) : Bool :=
    s.recoveredErrors.isEmpty && s.pos == refusal.place &&
      s.errorMsg == some (refusal.error forConversion)
  guard (isAllOf plain false && isAllOf asked true)
  return refusal

/-- What Lean says of `error`, with the token that it did not expect, which `toString` leaves out.
`Lean.Parser.mkErrorMessage` puts it in the same words, but is private. -/
def saidOf (error : Parser.Error) : String :=
  let unexpected := match error.unexpectedTk with
    | .missing => error.unexpected
    | .ident .. => "unexpected identifier"
    | .atom _ token => s!"unexpected token '{token}'"
    | _ => "unexpected token"
  toString { error with unexpected }

/-- Whether the point of `refusal` is a period (see the module's description). `grammarIsKnown` says
that no command failed before. -/
def isPeriod (refusal : Points.Refusal) (grammarIsKnown : Bool) : Bool :=
  match refusal.meaning with
  | .final => refusal.endedSentence || grammarIsKnown
  | .number _ => refusal.endedSentence
  | .between => false

/-- `draft` without the periods for which `read` refuses the command from `start` on, or the fault for
which it still does not read. Each deletion shortens the text, so the readings end. -/
partial def Draft.clean (draft : Draft) (read : Reading) (start : Nat) (grammarIsKnown : Bool) :
    Except Fault Draft := do
  let plain := read false draft.text
  let some (place, _, error) := plain.allErrors[0]? | return draft
  let fault : Fault := { byte := draft.given place.byteIdx, message := saidOf error }
  let some refusal := refusalOf? plain (read true draft.text) | throw fault
  let isInCommand := start ≤ refusal.start && refusal.start < refusal.point &&
    String.Pos.Raw.get? draft.text ⟨refusal.point⟩ == some '.'
  -- Sentences are read in order, so that a point gone from this one's start on was this one's.
  let hasLostOne := draft.deletions.any (·.dot ≥ draft.given refusal.start)
  unless isInCommand && !hasLostOne && isPeriod refusal grammarIsKnown do throw fault
  (draft.delete refusal.start refusal.point).clean read start grammarIsKnown

/-- `draft` without the periods of the command that begins at `start`, read in `scope`, or the fault for
which that command does not read. It is converted in sentences, if the reader reads what that leaves,
and otherwise as the reader reads it. Of the two faults it is the further one, as in Lean. -/
def Draft.cleanCommand (draft : Draft) (scope : ParserModuleContext) (fileName : String)
    (start : String.Pos.Raw) (grammarIsKnown : Bool) : Except Fault Draft :=
  let cleanIn (scope : ParserModuleContext) (draft : Draft) : Except Fault Draft :=
    let read := readingOf topLevelCommandParserFn scope fileName start
    draft.clean read start.byteIdx grammarIsKnown
  match cleanIn (inSentences scope) draft >>= cleanIn scope with
  | .ok converted => .ok converted
  | .error fault => (cleanIn scope draft).mapError fun other =>
      if other.byte > fault.byte then other else fault

/-- Whether the reader took `command`, or a command in it, for Lean's own numbered theorem. It may be in
sentences then, with their periods, although it reads. -/
def mayBeInSentences (command : Syntax) : Bool :=
  (command.find? (·.isOfKind ``Theorems.numberedTheorem)).isSome

end Arta.PeriodConversion
