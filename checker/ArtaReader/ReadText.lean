import ArtaReader.Modes
import ArtaReader.Points
import ArtaReader.SpellingData

/-!
# Reading a stretch of Arta text

Some constructs keep a stretch of their text as one token of the command's syntax tree, and read it
when the command is elaborated, because only then is it known how: a structure's axioms and an
inductive definition's clauses use notation and phrases that the command itself declares, a `with`
clause and a proof's part heading hold formulas between words, and a structure's parent is a phrase
in another word order. A walk over the command's tree sees nothing of what such a token holds.

So each of these texts is read here, by one function (`read`). It keeps what it has read with what the
command's elaboration records, and `textsOf` gives every text of a command: its own tree, and each text
that was read later. A check of what a text writes takes the texts from there, and so sees them all.

Two things are asked of a text at once, before anything elaborates it:

* no number ends with a bare point, `1.` (`Layout.bareDecimal?`);
* in a book or a chunk, each symbol has the spelling that the page shows, and types come in only by
  phrases (`ArtaReader.Spelling`).

A sentence that such a text holds, as in `by Then True := h`, is read by its own reader, which refuses
its points (`Points.refusal?`). No failure is collected here (`withoutCollecting`): the text would be
read with the sentence skipped, and the warning lost where the text is elaborated as a trial.

A refusal cannot be overlooked. A text that has to read (`source`) gives its syntax only through
`Reading.logged` or `Reading.thrown`, which report what is refused in it. A text that may be a term or
something else, as a part heading's (`term`), has three answers (`Outcome`): a term, no term, or
refused at a place, which is reported before the text is taken for anything else.

The words of such a term may stand in the source in another order than they are read in. Each token of
its syntax has the place where the source writes it (`placeIn`), so that an error, a check and an
elaborator that looks a position up in the file, as that of a `with` clause does, find there what the
text says.

A new construct that keeps its text must read it here too. `scripts/test_text_readings.py`, which
`check-controls` runs, counts the direct calls of Lean's parser in the reader and the engine, and
fails at one that is not listed there with its reason.
-/

namespace Arta.ReadText

open Lean Parser Elab Command

/-! ## Words -/

/-- A word of a text to read that is no one stretch of the source, as a parent's phrase in its other
word order is not. -/
structure Word where
  text : String
  /-- Where the word begins in the source, if it stands there. -/
  start? : Option String.Pos.Raw := none
  deriving Inhabited

/-- The word's first byte in the source and the one after its last; no bytes if it does not stand
there. -/
def Word.bytes (word : Word) : Nat × Nat :=
  match word.start? with
  | some start => (start.byteIdx, start.byteIdx + word.text.utf8ByteSize)
  | none => (0, 0)

/-- The words of `text`, between its spaces and tabs. `origin?` is where the string that `text` is a
part of begins in the source, if it stands there. -/
def wordsOf (text : Substring.Raw) (origin? : Option String.Pos.Raw) : Array Word :=
  let words := (text.splitOn " ").flatMap (·.splitOn "\t") |>.filter (!·.isEmpty)
  words.toArray.map fun word =>
    { text := word.toString
      start? := origin?.map fun origin => ⟨origin.byteIdx + word.startPos.byteIdx⟩ }

/-- The text that `words` make, with one space between each two. -/
def joined (words : Array Word) : String :=
  " ".intercalate (words.toList.map (·.text))

/-- Where the position `pos` of `joined words` stands in the source, if its word stands there. -/
private def sourcePosition? (words : Array Word) (pos : String.Pos.Raw) :
    Option String.Pos.Raw := do
  let mut start := 0
  for word in words do
    let stop := start + word.text.utf8ByteSize
    if pos.byteIdx ≤ stop then return ⟨(← word.start?).byteIdx + (pos.byteIdx - start)⟩
    start := stop + 1
  none

/-- The words between `start` and `stop` in `text`. -/
private def wordsBetween (text : String) (start stop : String.Pos.Raw) : List String :=
  ((String.Pos.Raw.extract text start stop).split Char.isWhitespace).toList.map (·.toString)
    |>.filter (!·.isEmpty)

/-- The place in `source` of a token that `text`, the text that `words` make, has at `info`: where the
source writes it. If the source does not write it, or not in one stretch, it is `whole`, the place of
all the words. -/
private def placeIn (source text : String) (words : Array Word) (whole info : SourceInfo) :
    SourceInfo := Id.run do
  let some start := info.getPos? | return info
  let some stop := info.getTailPos? | return info
  let some first := sourcePosition? words start | return whole
  let some last := sourcePosition? words stop | return whole
  unless wordsBetween source first last == wordsBetween text start stop do return whole
  match info with
  | .original .. =>
    let after := (Substring.Raw.mk source last source.rawEndPos).takeWhile Char.isWhitespace
    return .original ⟨source, first, first⟩ first after last
  | .synthetic _ _ canonical => return .synthetic first last canonical
  | .none => return .none

/-- The place of all of `words` in the source, from the first that stands there to the last. -/
private def placeOf (words : Array Word) : SourceInfo :=
  let ends := words.filterMap fun word => word.start?.map fun start =>
    (start.byteIdx, start.byteIdx + word.text.utf8ByteSize)
  match ends[0]? with
  | none => .none
  | some (start, stop) =>
    let (start, stop) := ends.foldl (fun (a, b) (start, stop) => (min a start, max b stop)) (start, stop)
    .synthetic ⟨start⟩ ⟨stop⟩

/-- `stx` with each token at the place that `place` gives for its own. -/
private partial def placed (place : SourceInfo → SourceInfo) : Syntax → Syntax
  | .atom info val => .atom (place info) val
  | .ident info raw val pre => .ident (place info) raw val pre
  | .node info kind args => .node (place info) kind (args.map (placed place))
  | .missing => .missing

/-! ## Every text of a command -/

/-- A text as it was read, before any macro expands it: what `read` leaves in the information that the
command's elaboration records. -/
structure Kept where
  stx : Syntax
  deriving TypeName

/-- A text that a command writes, with the options in force where it was read. -/
structure Text where
  stx : Syntax
  options : Options
  /-- Where the text was read, if the command keeps it as one token of its tree and reads it later. -/
  readIn? : Option ContextInfo := none

/-- Whether the command keeps the text as one token of its tree, so that it was read later. -/
def Text.isLater (text : Text) : Bool := text.readIn?.isSome

/-- Every text of the command `cmd`: its own tree, then, each once, the texts that it keeps as one token
and that were read later. `trees` is what its elaboration recorded. A check of what a text writes asks
each of these. -/
def textsOf (cmd : Syntax) (trees : PersistentArray InfoTree) : CommandElabM (Array Text) := do
  let later := trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found => Id.run do
      let .ofCustomInfo custom := info | return found
      let some { stx } := custom.value.get? Kept | return found
      -- A text is read again with each elaboration of its command's statement.
      if found.any fun text => text.stx.getPos? == stx.getPos? &&
          text.stx.getTailPos? == stx.getTailPos? && text.stx == stx then return found
      return found.push { stx, options := ctx.options, readIn? := some ctx }
  return #[{ stx := cmd, options := ← getOptions }] ++ later

/-! ## Reading -/

/-- What a text was read as, with what Arta refuses in it: where, and the message. Its syntax is had
only through `logged` or `thrown`. -/
structure Reading where
  private mk ::
  private stx : Syntax
  private refusals : Array (Syntax × String)

/-- What was read, with an error logged at each refusal, so that the command goes on. -/
def Reading.logged (reading : Reading) : CommandElabM Syntax := do
  for (ref, why) in reading.refusals do logErrorAt ref why
  return reading.stx

/-- What was read, or its first refusal thrown. -/
def Reading.thrown (reading : Reading) : CoreM Syntax := do
  if let some (ref, why) := reading.refusals[0]? then throwErrorAt ref "{why}"
  return reading.stx

/-- Why a text has no reading, and where: Arta refuses it (`isRefusal`), or it does not parse. -/
private structure Failure where
  ref : Syntax
  why : String
  isRefusal : Bool := false

/-- What a stretch of text is when it is read as a term. -/
inductive Outcome where
  /-- A term, in which Arta refuses nothing. -/
  | read (stx : Syntax)
  /-- No term. -/
  | noTerm
  /-- Neither: Arta refuses something in it, at `ref` in the source, for the reason `why`. -/
  | refused (ref : Syntax) (why : String)

/-- The term that was read, or `none` if the text is no term. A refusal is thrown, where it stands. -/
def Outcome.thrown : Outcome → CoreM (Option Syntax)
  | .read stx => return some stx
  | .noTerm => return none
  | .refused ref why => throwErrorAt ref "{why}"

/-- What the spelling checks refuse in `stx`, in a book or a chunk (`Spelling.refusalsIn` asks the
same of a command's tree). The text is read before it is elaborated, so a Boolean operator is refused
wherever it is, as `Spelling.propositionMeant` fails closed. An option's unknown value is the
linter's to report. -/
private def spellingRefusals (stx : Syntax) : CoreM (Array (Syntax × String)) := do
  unless Spelling.inBook (← getEnv) do return #[]
  let options ← getOptions
  let checks ← #[Spelling.Check.spelling, .types].filterM fun check =>
    return (← Spelling.mode options check stx).toOption != some false
  let rows := Spelling.table.filter fun row => checks.contains row.check
  let tabled := (Spelling.refusals rows stx).map fun r => (r.atom, r.row.message)
  -- A constant's infix spelling binds this text as it binds the rest of a book.
  if checks.contains .spelling then return tabled ++ (← Spelling.infixRefusals stx)
  return tabled

/-- The position-only syntax at `pos`, where an error about the text there is reported. -/
private def atPosition (pos : String.Pos.Raw) : Syntax :=
  .atom (.synthetic pos pos) ""

/-- The one reading of a stretch of Arta text: from `start` to `stop` of `text`, all of it, with `p`,
as the scope reads it, in `env`; then what Arta refuses in it. `place` gives each token its place in the
source, where a refusal or a failure is reported too. What was read is kept for `textsOf`. -/
private def read (env : Environment) (p : Parser) (text : FileMap) (start stop : String.Pos.Raw)
    (place : SourceInfo → SourceInfo) : CoreM (Except Failure Reading) := do
  let input := text.source
  let fileName ← getFileName
  let some ictx := (if valid : stop ≤ input.rawEndPos then
      some ({ inputString := input, fileName, fileMap := text, endPos := stop,
              endPos_valid := valid } : InputContext)
    else none)
    | return .error
        { ref := placed place (atPosition start), why := "the text to read is not in this file" }
  let pmctx : ParserModuleContext :=
    { env, options := withoutCollecting (← getOptions), currNamespace := ← getCurrNamespace,
      openDecls := ← getOpenDecls }
  let s := (andthenFn whitespace p.fn).run ictx pmctx (getTokenTable env)
    ((mkParserState input).setPos start)
  let refusal? := s.allErrors.find? fun (_, _, error) => Points.isRefusal error
  if let some (pos, _, error) := refusal? <|> s.allErrors[0]? then
    return .error { ref := placed place (atPosition pos), why := toString error,
                    isRefusal := refusal?.isSome }
  unless (String.Pos.Raw.extract input s.pos stop).trimAscii.isEmpty do
    return .error
      { ref := placed place (atPosition s.pos), why := "unexpected text: a formula ends here" }
  let stx := s.stxStack.back
  let number := (Layout.bareDecimal? stx).toArray.map fun (pos, written) =>
    (atPosition pos, Layout.bareDecimalMessage written)
  let refusals := (number ++ (← spellingRefusals stx)).map fun (ref, why) => (placed place ref, why)
  let stx := placed place stx
  pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk ({ stx } : Kept) })
  return .ok { stx, refusals }

/-- Read the source from `start` to `stop` with `p`, as this scope reads it, in `env`. The syntax
keeps its source positions. A text that does not read is an error where it fails. -/
def source (env : Environment) (p : Parser) (start stop : String.Pos.Raw) : CoreM Reading := do
  match ← read env p (← getFileMap) start stop id with
  | .ok reading => return reading
  | .error failure => throwErrorAt failure.ref failure.why

/-- Read the text that `words` make as a term, as this scope reads it. Each token of it, and a refusal
in it, stands where its word does in the source; where no word stands in one, as a heading that a
manuscript's reader has by itself, each keeps its place in `joined words`. -/
def term (words : Array Word) : CoreM Outcome := do
  let text := joined words
  let source := (← getFileMap).source
  let place := match placeOf words with
    | .none => id
    | whole => placeIn source text words whole
  match ← read (← getEnv) (categoryParser `term 0) (.ofString text) 0 text.rawEndPos place with
  | .ok { stx, refusals } =>
    return refusals[0]?.elim (.read stx) fun (ref, why) => .refused ref why
  | .error { ref, why, isRefusal } => return if isRefusal then .refused ref why else .noTerm

end Arta.ReadText
