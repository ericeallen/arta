import ArtaReader.Layout
import ArtaReader.Modes

/-!
# What a point means

A sentence ends by its layout, never with a period, and a number never ends with a bare point, `1.`.
A text written in another style, or by habit, has both. `refusal?` is the one place that says what a
point means, for a statement's sentence and a book's command (`Preamble.statementSentenceFn`) and for
a proof's sentence (`readSentenceFn`). A sentence is refused at the first of its points that means
something.

**A point that ends a number** has one meaning wherever it stands, also at the end of its sentence,
`Suppose n = 2.`: "Delete the point, or write 2.0.", where the number begins. No reading could
choose between the two. `f 1.` before a line `so` reads as `f` applied to two arguments and as a
claim with its consequence, and `1.` and `1` differ in type. The point stands directly after the
number's digits, in a formula or in a text that the sentence keeps as written, as a definition's
left side. It is refused only in a text that reads, or that is known to be a sentence by its first
word: Lean asks for a sentence wherever a tactic may stand, also at `let x := 1.0; let y := 1.` and,
behind the bracket of the label in `(2.3) We have p`, at `2.3)`.

**A point that ends no number** means the first of these that holds of it:

1. *A final period*: "Delete the final period. A sentence ends by layout.", at the point. The
   sentence's own text ends there, and the text up to the point reads as a whole sentence.
2. *A period between two sentences*: "Put the next sentence on a new line. …", at the point. A
   sentence begins after it and a space, on its line, and the text up to it reads as a sentence.
   Without the space the point is a field's, `(p).A`.
3. *A stray final period*, with the first one's advice: the point ends a line inside a bracket, `(α.`
   before a line that begins `:= Prop)`, where no sentence ends, but the whole text reads without it.

If the text that reads still holds a number with a bare point, the number is named instead: the
reading shows that this is a sentence, also where its first word is only a name to Lean, as `Adding`.

Lean's ellipsis, `h ..`, is no point. It is an argument, and an argument stands after a space
(`Term.argument`: `checkWsBefore "expected space"`, then `ellipsis`), so `..` is a point only directly
after the text it ends, as in `x.1..`. No reading tells the two apart: `h .` reads as well, since a `.`
after a space is Lean's `·`. No other term ends in a point: of the other tokens that do, with all of
Mathlib, `...`, `*...`, `<...`, `|>.`, `→.` and `≃.` need something after them, and are no points.

A point that means nothing leaves the sentence to the message Lean has. So does a number's point that
no more digits can follow, `2.3.`, in the middle of a term.

The sentence is refused either way, but not always at its best place. Of the points that end no
number only the first `readingBound` are read for. And the scan for points takes an interpolated
string at its quotation marks alone: the number of `s!"{1.}"` is named only after every other point,
and in a sentence that does not read, `s!"{"1."}"` may be named for the number that it seems to hold.

A person reads the message. The program that takes the periods out of an old text
(`ArtaReader/PeriodConversion.lean`) reads the refusal itself, `Refusal`, which the error holds beside
its message in a reading for that program (`conversionOption`).
-/

namespace Arta.Points

open Lean Parser

/-- A point of a text: the last byte of a token `.`, of a number, `1.`, or of a token `..` that stands
directly after the text it ends, `x.1..`. After a space `..` is Lean's ellipsis. -/
structure Point where
  byte : String.Pos.Raw
  /-- Where the number that the point ends begins, and the number as written. `none` if it ends no
  number, as after a field's index, `p.1.`. -/
  number? : Option (String.Pos.Raw × String)
  /-- Whether the point is its line's first token, as Lean's bullet `.` is. -/
  opensLine : Bool
  /-- Whether the point is its line's last token. -/
  endsLine : Bool
  /-- Where the next token begins, or the text ends. -/
  next : String.Pos.Raw

/-- The points of the text from `start` to `stop`, in order, by Lean's own lexer. Fails explicitly
with `Layout.scanFuelMessage` if the scan runs out of fuel with input pending. -/
def pointsChecked (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw) :
    Except String (Array Point) := do
  unless (c.substring start stop).any (· == '.') do return #[]
  let tokens ← Layout.tokensInChecked c s start stop
  let endOf (token : String.Pos.Raw × String) : String.Pos.Raw :=
    ⟨token.1.byteIdx + token.2.utf8ByteSize⟩
  let breaksLine (first last : String.Pos.Raw) : Bool := (c.substring first last).any (· == '\n')
  return tokens.zipIdx.filterMap fun (token, i) => do
    let (begins, text) := token
    let before? := if i == 0 then none else tokens[i - 1]?
    let isJoined := before?.any (endOf · == begins)
    let isNumber := text.endsWith "." && text.front.isDigit
    guard (isNumber || text == "." || text == ".." && isJoined)
    let next := (tokens[i + 1]?.map (·.1)).getD stop
    -- Digits directly after a `.` are a field's index: `p.1.` reads as `p`, `.` and `1.`.
    let isIndex := isJoined && before?.any (·.2 == ".")
    return { byte := ⟨(endOf token).byteIdx - 1⟩
             number? := if isNumber && !isIndex then some (begins, text) else none
             opensLine := before?.all fun before => breaksLine (endOf before) begins
             endsLine := next ≥ c.endPos || breaksLine (endOf token) next
             next }

/-- What a point means that its sentence is refused for (see the module's description). -/
inductive Meaning where
  /-- A final period, or a stray one. -/
  | final
  /-- A period between two sentences. -/
  | between
  /-- The point that ends the number `written`, `2.`. -/
  | number (written : String)
  deriving BEq, Repr, ToJson, FromJson

/-- A point that a sentence is refused for, its places as bytes of the text. -/
structure Refusal where
  /-- Where the sentence begins. -/
  start : Nat
  /-- The point. -/
  point : Nat
  meaning : Meaning
  /-- Whether the point stands where Arta v0.4.1 ended the sentence with a period, whatever it means
  now. That version ended each sentence of a statement so, and each of a book's commands, and none of
  a proof's. It took the last byte of the sentence's last token for the period before it read a
  formula, so also after a number's digits; in a fact that a statement notes, `Note that p.`, that of
  the last token before the first line that begins with `:=`. -/
  endedSentence : Bool
  deriving BEq, Repr, ToJson, FromJson

namespace Refusal

/-- Where the refusal is reported: where the number begins, or at the point. -/
def place (refusal : Refusal) : String.Pos.Raw :=
  match refusal.meaning with
  | .number written => ⟨refusal.point + 1 - written.utf8ByteSize⟩
  | .final | .between => ⟨refusal.point⟩

def message (refusal : Refusal) : String :=
  match refusal.meaning with
  | .final => Layout.finalPeriodMessage
  | .between => Layout.sameLinePeriodMessage
  | .number written => Layout.bareDecimalMessage written

/-- What stands before a refusal written for a program, with the version of that form. -/
def tagMark : String := "arta.refusal/1 "

/-- The refusal as a program reads it. -/
def tag (refusal : Refusal) : String :=
  tagMark ++ (toJson refusal).compress

/-- The refusal that `text` is the tag of. -/
def ofTag? (text : String) : Option Refusal := do
  let written ← text.dropPrefix? tagMark
  let refusal : Refusal ← (Json.parse written.toString >>= fromJson?).toOption
  guard (refusal.tag == text)
  return refusal

/-- The parser's error for the refusal: its message and, in a reading `forConversion`, its tag as the
one thing expected. Two readings that refuse different points in one place give an error with both
tags, for Lean joins what was expected and keeps one message. -/
def error (refusal : Refusal) (forConversion : Bool) : Parser.Error :=
  { unexpected := refusal.message, expected := if forConversion then [refusal.tag] else [] }

end Refusal

/-- The option set while the period converter reads a command that the reader refuses, to learn for
which point (`Refusal.error`). Nothing else of the reading changes. -/
def conversionOption : Name := `arta.periodConversion

/-- `s`, refused for `refusal`. -/
def refuse (c : ParserContext) (s : ParserState) (refusal : Refusal) : ParserState :=
  let s := (s.setPos refusal.place).setError (refusal.error (c.options.getBool conversionOption))
  s.pushSyntax .missing

/-- The option set while a sentence's own text is read to see what a point of it means (`reading?`).
No sentence in it then judges its own points, so that the text is read as it stands; and a formula
that heads a block takes every line, since the block is no part of that text (`beforeBlockFn`). -/
def trialOption : Name := `arta.pointTrial

/-- What `read` reads from `s.pos` to the end of the text of `c`, changed by `change`; `none` if it
fails or recovers from an error. The reading starts from an empty cache, collects no failures, and is
a trial (`trialOption`). Nothing else of it is kept. -/
private def reading? (read : ParserFn) (c : ParserContext) (s : ParserState)
    (change : ParserContextCore → ParserContextCore := id) : Option Syntax :=
  let options := withoutCollecting (c.options.setBool trialOption true)
  let trial := adaptUncacheableContextFn (fun core => change { core with options }) read
  let r := trial c { s with cache := initCacheForInput c.inputString, errorMsg := none }
  if r.hasError || r.recoveredErrors.size > s.recoveredErrors.size then none
  else some (mkNullNode (r.stxStack.extract s.stxStack.size r.stxStack.size))

/-- `core` with the byte at `point` removed from its text and nothing else changed: the positions
after it, the text's end and the saved position move back by one. -/
private def withoutByte (point : String.Pos.Raw) (core : ParserContextCore) : ParserContextCore :=
  let input := core.inputString
  let after := String.Pos.Raw.next input point
  let edited :=
    String.Pos.Raw.extract input 0 point ++ String.Pos.Raw.extract input after input.rawEndPos
  let shift (pos : String.Pos.Raw) : String.Pos.Raw :=
    if pos ≥ after then ⟨pos.byteIdx - (after.byteIdx - point.byteIdx)⟩ else pos
  if h : shift core.endPos ≤ edited.rawEndPos then
    { core with
      toInputContext := InputContext.mk edited core.fileName (shift core.endPos) h
      savedPos? := core.savedPos?.map shift }
  else core

/-- Whether `pos` is inside a string or a comment of `stx`. What stands there is no number of the text;
what stands inside the braces of `s!"…"` is, since only the pieces around them are a string. -/
private def isInStringOrComment (stx : Syntax) (pos : String.Pos.Raw) : Bool :=
  let kinds := [strLitKind, interpolatedStrLitKind, ``Lean.Parser.Command.docComment]
  (stx.find? fun part =>
    kinds.contains part.getKind && part.getRange?.any (·.contains pos) ||
      part.getTrailing?.any fun space => space.startPos ≤ pos && pos < space.stopPos).isSome

/-- The most points of one sentence that are read for. A number's point needs no reading. -/
def readingBound : Nat := 16

/-- What kind of sentence a text is, for what its points mean. -/
inductive SentenceKind where
  /-- A statement's sentence or a book's command: known by where it stands. -/
  | statement
  /-- A sentence of a proof. `known` says whether the text is known to be one even where it does not
  read. -/
  | proof (known : Bool)

/-- The first point of a sentence that means something (see the module's description), for which the
sentence is refused (`refuse`). `none` if no point means anything, and in a trial (`trialOption`).

The sentence's text is that of `c` from `s.pos` on, and its own text ends at `own`: where the block
beneath it, or a command joined to it, begins, or at the text's end. `read` reads a text to its end
as such a sentence, or fails, and `whole?` is what it read of this one, `none` if it failed. `begins`
says whether a sentence begins at a position. Fails explicitly with `Layout.scanFuelMessage` if the
scan for points runs out of fuel. -/
def refusal? (read : ParserFn) (begins : ParserContext → ParserState → String.Pos.Raw → Bool)
    (kind : SentenceKind) (c : ParserContext) (s : ParserState) (own : String.Pos.Raw)
    (whole? : Option Syntax) : Except String (Option Refusal) := do
  if c.options.getBool trialOption then return none
  -- The scan sees a number also in `s!"{"1."}"`, whose `"{"` it takes for a whole string, and in the
  -- words of a doc comment. What is a string or a comment, the tree says, if the sentence reads.
  let points := (← pointsChecked c s s.pos own).toList.filter fun p =>
    p.number?.isNone || !whole?.any (isInStringOrComment · p.byte)
  let beforeJustification (p : Point) : Bool :=
    p.next < own && (Layout.wordsAt c s p.next).head? == some ":="
  let isStatement := kind matches .statement
  let isNoted := isStatement && (Layout.wordsAt c s s.pos).head?.any ["By", "Note"].contains
  let justification? ← if isNoted && !points.isEmpty then
      Layout.firstLineChecked? c s s.pos own (·.words.head? == some ":=")
    else pure none
  let refused (p : Point) (meaning : Meaning) : Refusal :=
    { start := s.pos.byteIdx, point := p.byte.byteIdx, meaning
      -- The text's end, not `own`: a command joined to this one was no exception then.
      endedSentence := isStatement && match justification? with
        | some line => p.next == line.begins
        | none => p.next ≥ c.endPos }
  let ofNumber? := points.findSome? fun p => p.number?.map fun (_, written) => refused p (.number written)
  let isSentence := isStatement || kind matches .proof true
  let number? := if isSentence || whole?.isSome then ofNumber? else none
  let endsNoNumber (p : Point) : Bool := p.number?.isNone
  let periods := if number?.isSome then points.takeWhile endsNoNumber else points.filter endsNoNumber
  -- Whether the sentence's own text may end at `p`. A line's first point may be a bullet.
  let mayEnd (p : Point) : Bool :=
    beforeJustification p || p.endsLine && (p.next ≥ own || !p.opensLine)
  let maySeparate (p : Point) : Bool :=
    !p.endsLine && !p.opensLine && p.byte.byteIdx + 1 < p.next.byteIdx && begins c s p.next
  let mayBeStray (p : Point) : Bool := whole?.isNone && (p.endsLine || beforeJustification p)
  let refusalOf? (p : Point) : Option Refusal := do
    let upTo? := if mayEnd p || maySeparate p then reading? read (Layout.contextUpTo c p.byte) s
      else none
    let without? := if upTo?.isNone && mayBeStray p then
        reading? read (Layout.contextUpTo c own) s (withoutByte p.byte)
      else none
    let text ← upTo? <|> without?
    let period := refused p (if upTo?.isSome && !mayEnd p then .between else .final)
    return if (Layout.bareDecimal? text).isSome then ofNumber?.getD period else period
  let readFor := periods.filter fun p => mayEnd p || maySeparate p || mayBeStray p
  -- Whatever the scan saw of the text, no number with a bare point is left in a sentence that reads.
  let unseen? := (whole?.bind Layout.bareDecimal?).map fun (number, written) =>
    { start := s.pos.byteIdx, point := number.byteIdx + written.utf8ByteSize - 1
      meaning := .number written, endedSentence := false : Refusal }
  return (readFor.take readingBound).findSome? refusalOf? <|> number? <|> unseen?

/-- Whether `error` is what `refusal?` says of a point. -/
def isRefusal (error : Parser.Error) : Bool :=
  [Layout.finalPeriodMessage, Layout.sameLinePeriodMessage].contains error.unexpected ||
    error.unexpected.startsWith Layout.bareDecimalAdvice

end Arta.Points
