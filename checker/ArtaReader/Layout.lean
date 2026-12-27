import Lean

/-!
# Layout

A reader takes a proof's structure from its layout, and so does ArtaReader: where a sentence
ends, where a formula ends, and where a justification ends are found from the lines of the
source before Lean parses any of them, and Lean's parsers then read only within those bounds
(`ParserContext.setEndPos`). Lean's own term parser ignores layout, so that left to itself it
reads past the end of a formula whenever its notation can continue, as `v ∈ V` followed by a
chain's next link `= 0` is Lean's `v ∈ (V = 0)`.

A line here is a line of code, found by Lean's own lexer: its first token, where that token
begins, and its column. Blank lines, comments (`--` and nested `/- … -/`), and the lines inside
them are not lines of code, and a token that spans lines, such as a string literal, is read
whole, so that no comment or string can be taken for code.
-/

namespace Arta.Layout

open Lean Parser

/-- A line of code: where its first token begins, that token's column, and the text of its
first two tokens (an atom's, or an identifier's name), the second if it is on the same line. -/
structure Line where
  begins : String.Pos.Raw
  column : Nat
  words : List String
  deriving Inhabited

/-- The text of a token, as a sentence's rules compare it with a word or a symbol. -/
def tokenText : Syntax → String
  | .atom _ text => text
  | .ident _ raw _ _ => raw.toString
  | stx => match stx with
    | .node _ _ args => (args.findSome? fun a => if a.isAtom then some a.getAtomVal else none).getD ""
    | _ => ""

/-- Whether the whitespace after `token`, as Lean's lexer recorded it, ends its line. -/
def endsLine (token : Syntax) : Bool :=
  match token.getTailInfo with
  | .original _ _ trailing _ => trailing.contains '\n'
  | _ => false

/-- The first two tokens' text of the line of code that begins at `pos`. -/
def wordsAt (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) : List String :=
  let s := tokenFn [] c (s.setPos pos)
  if s.hasError then [] else
  let first := s.stxStack.back
  if endsLine first || c.atEnd s.pos then [tokenText first] else
  let s := tokenFn [] c s
  if s.hasError then [tokenText first] else [tokenText first, tokenText s.stxStack.back]

/-- Maximum tokens scanned by a layout or boundary scan before failing explicitly. -/
def scanFuel : Nat := 100000

/-- Diagnostic reported when a 100,000-token layout or boundary scan runs out of fuel with input
still pending. -/
def scanFuelMessage : String :=
  "sentence layout scan exceeded the 100,000-token limit"

/-- Diagnostic reported at the exact byte of a leftover final period. -/
def finalPeriodMessage : String :=
  "Delete the final period. A sentence ends by layout."

/-- Diagnostic reported at a period separating two sentences on one line. -/
def sameLinePeriodMessage : String :=
  "Put the next sentence on a new line. A period cannot separate two sentences on one line."

/-- What the refusal of a number with a bare trailing point begins with (`bareDecimalMessage`). To delete the point
comes first, for `2.0` is none of the numbers that a text about ℕ speaks of. -/
def bareDecimalAdvice : String :=
  "Delete the point, or write "

/-- Diagnostic reported where a number written with a bare trailing point begins, `written` being
the number as written, `1.`. -/
def bareDecimalMessage (written : String) : String :=
  s!"{bareDecimalAdvice}{written}0."

/-- The first number in `stx` written with a bare trailing point, as `1.`, which a sentence never
holds: where it begins, and the number as written, which `bareDecimalMessage` refuses. `1.0`, `1` and
`1.e3` do not end in a point. -/
def bareDecimal? (stx : Syntax) : Option (String.Pos.Raw × String) := do
  let endsInPoint (part : Syntax) : Bool :=
    (part.isLit? scientificLitKind).any (·.endsWith ".")
  let number ← stx.find? endsInPoint
  return (← number.getPos?, ← number.isLit? scientificLitKind)

/-- Diagnostic reported when two standalone book commands are joined without a line break. -/
def joinedCommandMessage (opener : String) : String :=
  s!"put each command on its own line; `{opener}` begins a new command here"

/-- Syntax quotation parser for a custom `declare_syntax_cat` category that raises `quotDepth`
(matching `Lean.Parser.Term.dynamicQuot`), so layout boundaries see `c.quotDepth > 0` even when
comments or other trivia immediately follow the quotation bar. -/
@[run_parser_attribute_hooks] def categoryQuot (cat : Name) : Parser :=
  leadingNode `Lean.Parser.Term.quot maxPrec <|
    leadingNode (cat ++ `quot) maxPrec <|
      symbol s!"`({cat}| " >> withoutPosition (incQuotDepth (categoryParser cat 0)) >> symbol ")"

/-- Change in bracket nesting depth contributed by token text `text`. -/
def bracketDelta (text : String) : Int :=
  if text.isEmpty then 0
  else if "([{⟨⦃⟪⌊⌈".contains text.back then 1
  else if ")]}⟩⦄⟫⌋⌉".contains text.front then -1
  else 0

/-- The lines of code that begin after the line of `start`, before `stop` (and before the
context's end), in order, up to and including the first of which `last` holds. Fails explicitly
with `scanFuelMessage` if `fuel` is exhausted while input remains before `stop`. `s` is used only
as a scratch state: nothing it holds after is kept, so that no token read here is cached for
the parse that follows (`withCacheFn` does not key its cache on where the input ends). -/
partial def linesAfterChecked (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (last : Line → Bool := fun _ => false) (fuel : Nat := scanFuel) :
    Except String (Array Line) :=
  go (whitespace c (s.setPos start)) #[] fuel
where
  /-- The lines from the token at `s.pos` on, at most `fuel` tokens more. -/
  go (s : ParserState) (found : Array Line) : Nat → Except String (Array Line)
    | 0 =>
      if !s.hasError && s.pos < stop && !c.atEnd s.pos then .error scanFuelMessage
      else .ok found
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || c.atEnd s.pos then .ok found else
      let read := tokenFn [] c s
      let (next, begins) := if read.hasError then
          -- Not a token Lean knows: go on from the next line, whose first token is a line's.
          match nextLine s.pos with
          | none => (s.setPos c.endPos, false)
          | some after => (whitespace c (s.setPos after), true)
        else (read.popSyntax, endsLine read.stxStack.back)
      if next.hasError || next.pos ≥ stop || c.atEnd next.pos then .ok found
      else if begins then
        let line := lineAt next.pos
        if last line then .ok (found.push line) else go next (found.push line) fuel
      else go next found fuel
  /-- The line of code beginning at `pos`. -/
  lineAt (pos : String.Pos.Raw) : Line :=
    { begins := pos, column := (c.fileMap.toPosition pos).column, words := wordsAt c s pos }
  /-- The position after the next line break after `pos`. -/
  nextLine (pos : String.Pos.Raw) : Option String.Pos.Raw :=
    let rest := String.Pos.Raw.extract c.inputString pos c.endPos
    match rest.splitOn "\n" with
    | first :: _ :: _ => some ⟨pos.byteIdx + first.utf8ByteSize + 1⟩
    | _ => none

/-- The lines of code that begin after the line of `start`, before `stop`, ignoring fuel errors
for callers that only need a best-effort view. Boundary readers use `linesAfterChecked`. -/
def linesAfter (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (last : Line → Bool := fun _ => false) : Array Line :=
  (linesAfterChecked c s start stop last).toOption.getD #[]

/-- The end of the line on which `pos` is: its line break, or the end of the input. -/
def lineEnd (c : ParserContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  let rest := String.Pos.Raw.extract c.inputString pos c.endPos
  match rest.splitOn "\n" with
  | first :: _ :: _ => ⟨pos.byteIdx + first.utf8ByteSize⟩
  | _ => c.endPos

/-- The position after the `count` tokens from `pos`. -/
def afterWords (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) (count : Nat) :
    String.Pos.Raw :=
  (List.range count).foldl (init := whitespace c (s.setPos pos)) (fun s _ =>
    let read := tokenFn [] c s
    if read.hasError then s else read.popSyntax) |>.pos

/-- How many brackets the code from `start` to `stop` leaves open. -/
partial def bracketDepth (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw) :
    Int :=
  go (whitespace c (s.setPos start)) 0 100000
where
  /-- From the token at `s.pos`, inside `depth` brackets, at most `fuel` tokens more. -/
  go (s : ParserState) (depth : Int) : Nat → Int
    | 0 => depth
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || c.atEnd s.pos then depth else
      let read := tokenFn [] c s
      if read.hasError then depth else
      let text := tokenText read.stxStack.back
      let depth := depth + bracketDelta text
      go read.popSyntax depth fuel

/-- The first line of code after the line of `start`, before `stop`, of which `p` holds, failing
explicitly if the 100,000-token scan limit is exhausted with input pending. -/
def firstLineChecked? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (p : Line → Bool) (fuel : Nat := scanFuel) : Except String (Option Line) := do
  let lines ← linesAfterChecked c s start stop p fuel
  return lines.back?.filter p

/-- The first line of code after the line of `start`, before `stop`, of which `p` holds. -/
def firstLine? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (p : Line → Bool) : Option Line :=
  (firstLineChecked? c s start stop p).toOption.join

/-- The byte position of the first non-whitespace character on `pos`'s line (at or before `pos`). -/
def lineIndentPos (c : ParserContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  let lineStart := c.fileMap.lineStart (c.fileMap.toPosition pos).line
  let text := String.Pos.Raw.extract c.inputString lineStart pos
  let indent := text.length - text.trimAsciiStart.toString.length
  ⟨lineStart.byteIdx + indent⟩

/-- The byte position on `linePos`'s line at column `col`, clamped to `lineIndentPos c linePos`
so it never lies to the right of the line's first non-whitespace token. Preserves `c.inputString`,
`c.fileMap`, `c.endPos`, and all source byte offsets. -/
def marginPosOnLine (c : ParserContext) (linePos : String.Pos.Raw) (col : Nat) : String.Pos.Raw :=
  let indentPos := lineIndentPos c linePos
  let indentCol := (c.fileMap.toPosition indentPos).column
  if col ≥ indentCol then indentPos
  else
    let lineStart := c.fileMap.lineStart (c.fileMap.toPosition linePos).line
    advance lineStart col indentPos
where
  advance (pos : String.Pos.Raw) : Nat → String.Pos.Raw → String.Pos.Raw
    | 0, _ => pos
    | n + 1, limit =>
      if pos ≥ limit then limit
      else advance (String.Pos.Raw.next c.inputString pos) n limit

/-- The effective layout margin position for a construct starting at `pos`: `pos`'s own line
indentation (`lineIndentPos c pos`), unless `c.savedPos?` already carries a narrower margin on
the same line (for example, an outer command's margin projected onto a wrapped suffix line by
`isCommandAt`, or a heading's margin inherited by an inline statement on the heading's line).
A construct starting on a later line always uses its own line's indentation. -/
def lineMarginPos (c : ParserContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  let indentPos := lineIndentPos c pos
  match c.savedPos? with
  | some saved =>
    if (c.fileMap.toPosition saved).line == (c.fileMap.toPosition pos).line then
      marginPosOnLine c pos (c.fileMap.toPosition saved).column
    else indentPos
  | none => indentPos

/-- Run `f` with `c.savedPos?` set to `some pos` (preserving `inputString`, `fileMap`, `endPos`,
and all source byte offsets). -/
def withSavedPosFn (pos : String.Pos.Raw) (f : ParserFn) : ParserFn :=
  adaptCacheableContextFn ({ · with savedPos? := some pos }) f

/-- The column of the sentences of the block being read: that of the position the block saved
(`withPosition`), or else that of `pos`'s line's first token. -/
def blockColumn (c : ParserContext) (pos : String.Pos.Raw) : Nat :=
  match c.savedPos? with
  | some saved => (c.fileMap.toPosition saved).column
  | none => (c.fileMap.toPosition (lineIndentPos c pos)).column

/-- Whether a line begins with a documentation comment (a declaration's or a module's), which
Lean's whitespace does not skip, since it belongs to the declaration or section after it, never
to a proof. -/
def beginsDocComment (line : Line) : Bool :=
  line.words.head? == some "/--" || line.words.head? == some "/-!"

/-- Where the sentence that begins at `start` ends, failing explicitly if the 100,000-token scan
limit is exhausted while input remains to scan. -/
def sentenceEndChecked (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) (column : Nat)
    (fuel : Nat := scanFuel) : Except String String.Pos.Raw := do
  let line? ← firstLineChecked? c s start c.endPos
    (fun line => line.column ≤ column || beginsDocComment line) fuel
  return (line?.map (·.begins)).getD c.endPos

/-- Where the layout region starting at `start` ends under the grammar's active bound
(`marginPos?` when supplied, else `c.savedPos?` when set, else `start`'s own line indentation)
within `c.endPos`: before the first later line of code at or left of that bound's column, or
beginning a documentation comment.

Both the grammar and the period / joined-command refusals call this single function:
- for a justification (`Claims.boundedJustificationFn` and `Layout.justificationEndAtChecked`),
  the bound is `:=`'s position and `start` is the first token after `:=`;
- for a wrapped standalone book command (`Binders.statementSentenceFn` and `Layout.isCommandAt`),
  the bound is the command's margin (propagated in `c.savedPos?` from the outer command when
  checking a joined suffix) and `start` is the command's first token;
- for a statement or proof sentence (`Binders.statementSentenceFn`, `Sentence.readSentenceFn`,
  `Preamble.beforeJustificationFn`, `Binders.sentenceBoundChecked`), the bound is the sentence's
  or block's margin.

Fails explicitly with `scanFuelMessage` if the 100,000-token scan limit is exhausted. -/
def boundedEndChecked (c : ParserContext) (s : ParserState) (start : String.Pos.Raw)
    (marginPos? : Option String.Pos.Raw := none) (fuel : Nat := scanFuel) :
    Except String String.Pos.Raw :=
  let col := match marginPos?.orElse fun _ => c.savedPos? with
    | some saved => (c.fileMap.toPosition saved).column
    | none => (c.fileMap.toPosition (lineIndentPos c start)).column
  sentenceEndChecked c s start col fuel

/-- Where the sentence that begins at `start` ends: before the first later line of code at or
left of `column`, the column of its block's sentences, which begins the next sentence or
ends the block, or that begins a documentation comment, however indented, which begins the next
command; or where the input ends. A sentence is its first line and every later line indented
more deeply: its formulas' continuations, a chain's links, its consequences, its
justifications, and a block it opens. -/
def sentenceEnd (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) (column : Nat) :
    String.Pos.Raw :=
  (sentenceEndChecked c s start column).toOption.getD c.endPos

/-- Where the block of the sentence that begins at `start` ends, its sentences being at
`column`: before the first later line of code left of that column, which belongs to an outer
block, or that begins a documentation comment; or where the input ends. A block at the margin
ends at the next line of code at the margin, as a command begins there. -/
def blockEnd (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) (column : Nat) :
    String.Pos.Raw :=
  ((firstLine? c s start c.endPos fun line => line.column < max column 1 ||
      beginsDocComment line).map (·.begins)).getD c.endPos

/-- Bound `c` to `stop` when `stop ≤ c.inputString.rawEndPos`. -/
def contextUpTo (c : ParserContext) (stop : String.Pos.Raw) : ParserContext :=
  if h : stop ≤ c.inputString.rawEndPos then c.setEndPos stop h else c

/-- The end of the last code token from `start` to `stop`, by Lean's own lexer, so that no comment
or trailing whitespace is included. Fails explicitly with `scanFuelMessage` if `fuel` is exhausted
while input remains before `stop`. A character Lean cannot read as a token (such as a symbol a
structure introduces before its notation exists) advances by one character so the sentence is not
cut short at it. -/
partial def lastTokenEndChecked (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (fuel : Nat := scanFuel) : Except String (Option String.Pos.Raw) :=
  let within := contextUpTo c stop
  go within (whitespace within (s.setPos start)) none fuel
where
  go (within : ParserContext) (s : ParserState) (last : Option String.Pos.Raw) :
      Nat → Except String (Option String.Pos.Raw)
    | 0 =>
      if !s.hasError && s.pos < stop && !within.atEnd s.pos then .error scanFuelMessage
      else .ok last
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || within.atEnd s.pos then .ok last else
      let read := tokenFn [] within s
      if read.hasError then
        let next := String.Pos.Raw.next within.inputString s.pos
        go within (whitespace within (s.setPos next)) (some next) fuel
      else
        let tokEnd := read.stxStack.back.getTailPos? (canonicalOnly := false)
        go within read.popSyntax (tokEnd.orElse fun _ => last) fuel

/-- Exact UTF-8 position of a final ASCII `.` ending the last code token in `[start, stop)`, if
present. Inspects the original code bytes before any formula, scientific-literal or raw-wording
parser can absorb `2.`, `x.1.` or a standalone `.`. -/
def finalDotPosChecked (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (fuel : Nat := scanFuel) : Except String (Option String.Pos.Raw) := do
  match ← lastTokenEndChecked c s start stop fuel with
  | none => return none
  | some last =>
    if last > start then
      let prev := String.Pos.Raw.prev c.inputString last
      if prev ≥ start && String.Pos.Raw.get c.inputString prev == '.' then
        return some prev
    return none

/-- Words that unconditionally start a non-formula post-comma clause in a proof claim
(ending, citation, or clause modifier). -/
private def postCommaClauseWords : List String :=
  ["as", "a", "which", "completing", "QED", "using", "by", "where", "with"]

/-- Check whether `formulaParser` parses a complete formula from `formulaStart` within
`[formulaStart, prefixStop)`. When `allowClauses` is true, also accepts valid proof-sentence
post-formula clauses (`for …`, `, as desired`, `, and call this …`, `, and the desired result …`,
`, using …`, `, since <term>`, `, taking <term>`, or comma-separated formula lists such as
`Take f₁, f₂` / `Suppose p₁, and p₂`). -/
partial def isCompleteFormulaPrefix (formulaParser : ParserFn) (c : ParserContext)
    (s : ParserState) (formulaStart prefixStop : String.Pos.Raw)
    (allowClauses : Bool := false) : Bool :=
  let cPre := contextUpTo c prefixStop
  let saved := lineMarginPos cPre formulaStart
  let runAt (p : ParserFn) (pos : String.Pos.Raw) : ParserState :=
    withSavedPosFn saved (withResetCacheFn p) cPre (s.setPos pos)
  let r := runAt formulaParser formulaStart
  if r.hasError then false else
  let r' := whitespace cPre r
  if r'.pos ≥ prefixStop then true
  else if !allowClauses then false
  else
    let tok := tokenFn [] cPre r'
    if tok.hasError then false else
    let first := tokenText tok.stxStack.back
    if first == "for" then
      let next := tokenFn [] cPre tok.popSyntax
      !next.hasError && ["every", "all", "each"].contains (tokenText next.stxStack.back)
    else if first == "," then
      let afterComma := tok.popSyntax
      let next := tokenFn [] cPre afterComma
      if next.hasError then false else
      let w := tokenText next.stxStack.back
      if postCommaClauseWords.contains w then
        true
      else if w == "and" then
        let afterAnd := next.popSyntax
        let next2 := tokenFn [] cPre afterAnd
        if !next2.hasError && ["call", "the"].contains (tokenText next2.stxStack.back) then
          true
        else
          isCompleteFormulaPrefix (termParser 0).fn cPre s afterAnd.pos prefixStop true
      else if w == "since" || w == "taking" then
        isCompleteFormulaPrefix (termParser 0).fn cPre s next.popSyntax.pos prefixStop true
      else
        -- Comma-separated formulas (`Take f₁, f₂` or `Suppose p₁, p₂`).
        isCompleteFormulaPrefix (termParser 0).fn cPre s afterComma.pos prefixStop true
    else false

/-- Check whether `justPos` (pointing at `:=`) begins a valid Lean justification term up to its
grammar-defined layout end (`boundedEndChecked` starting from the first token after `:=`, with
`justPos` saved in `c.savedPos?` just as `Claims.justification` / `Claims.boundedJustificationFn`
do). Returns `some justEnd` if valid, `none` otherwise. Fails explicitly on scan fuel exhaustion. -/
def justificationEndAtChecked (c : ParserContext) (s : ParserState)
    (justPos stop : String.Pos.Raw) (fuel : Nat := scanFuel) :
    Except String (Option String.Pos.Raw) := do
  let within := contextUpTo c stop
  let afterSym := withSavedPosFn justPos (withResetCacheFn (symbol " := ").fn) within (s.setPos justPos)
  if afterSym.hasError || afterSym.pos ≥ stop then return none
  let justEnd ← boundedEndChecked within afterSym afterSym.pos (some justPos) fuel
  let cJust := contextUpTo within justEnd
  let jr := withSavedPosFn justPos (withResetCacheFn (termParser 0).fn) cJust afterSym
  if jr.hasError then return none
  let jr' := whitespace cJust jr
  if jr'.pos ≥ justEnd then return some justEnd else return none

/-- Find the first bracket-depth-0 `:=` in `[start, stop)` that is both preceded by a complete
authored prefix (`prefixOk`, with any single trailing `.` before `:=` stripped so dotted
sentences still locate their justification boundary) and followed by a valid justification
(`justificationEndAtChecked`). Returns `(justPos, justEnd)`. Fails explicitly on scan fuel
exhaustion. -/
partial def findJustificationChecked (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw)
    (prefixOk : ParserContext → ParserState → String.Pos.Raw → Bool)
    (fuel : Nat := scanFuel) : Except String (Option (String.Pos.Raw × String.Pos.Raw)) :=
  let within := contextUpTo c stop
  go within (whitespace within (s.setPos start)) 0 fuel
where
  go (within : ParserContext) (cur : ParserState) (depth : Int) :
      Nat → Except String (Option (String.Pos.Raw × String.Pos.Raw))
    | 0 =>
      if !cur.hasError && cur.pos < stop && !within.atEnd cur.pos then .error scanFuelMessage
      else .ok none
    | rem + 1 => do
      if cur.hasError || cur.pos ≥ stop || within.atEnd cur.pos then return none
      let tokPos := cur.pos
      let read := tokenFn [] within cur
      if read.hasError then
        let next := String.Pos.Raw.next within.inputString cur.pos
        go within (whitespace within (cur.setPos next)) depth rem
      else
        let text := tokenText read.stxStack.back
        let nextState := read.popSyntax
        if depth ≤ 0 && text == ":=" && tokPos > start then
          if let some justEnd ← justificationEndAtChecked within s tokPos stop fuel then
            let prefixStop ← match ← finalDotPosChecked within s start tokPos fuel with
              | some dotPos => pure dotPos
              | none => pure tokPos
            if prefixOk within s prefixStop then
              return some (tokPos, justEnd)
        go within nextState (depth + bracketDelta text) rem

/-- The words that begin a consequence on its own line (`Claims.beginsPart`). -/
def consequenceLeads : List String :=
  ["which implies", "which shows", "which proves", "showing", "so", "thus", "hence",
    "and hence", "and thus"]

/-- Collect `(pos, text)` for every token in `[start, stop)` (ignoring bracket depth so an
unbalanced bracket inside raw wording cannot hide a joined command). Fails explicitly on scan
fuel exhaustion. -/
partial def tokensInChecked (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw) (fuel : Nat := scanFuel) :
    Except String (Array (String.Pos.Raw × String)) :=
  let within := contextUpTo c stop
  go within (whitespace within (s.setPos start)) #[] fuel
where
  go (within : ParserContext) (cur : ParserState) (acc : Array (String.Pos.Raw × String)) :
      Nat → Except String (Array (String.Pos.Raw × String))
    | 0 =>
      if !cur.hasError && cur.pos < stop && !within.atEnd cur.pos then .error scanFuelMessage
      else .ok acc
    | rem + 1 =>
      if cur.hasError || cur.pos ≥ stop || within.atEnd cur.pos then .ok acc else
      let tokPos := cur.pos
      let read := tokenFn [] within cur
      if read.hasError then
        let next := String.Pos.Raw.next within.inputString cur.pos
        go within (whitespace within (cur.setPos next)) acc rem
      else
        let text := tokenText read.stxStack.back
        go within read.popSyntax (acc.push (tokPos, text)) rem

/-- Whether `[pos, stop)` parses as a complete Lean/Arta command in context `c` (projecting `c`'s
saved margin in `c.savedPos?` onto `pos`'s line so wrapped suffix commands, headings, and any
inline statement starting on that line use the original command's margin while keeping exact
source byte offsets and each later line's own indentation), or fails solely because a further
command is joined inside `[pos, stop)`. -/
def isCommandAt (c : ParserContext) (s : ParserState) (pos stop : String.Pos.Raw) : Bool :=
  let cStop := contextUpTo c stop
  let runFn : ParserFn := match cStop.savedPos? with
    | some saved =>
      let margin := marginPosOnLine cStop pos (cStop.fileMap.toPosition saved).column
      withSavedPosFn margin (withResetCacheFn commandParser.fn)
    | none => withResetCacheFn commandParser.fn
  let r := runFn cStop (s.setPos pos)
  if !r.hasError then
    (whitespace cStop r).pos ≥ stop
  else
    match r.errorMsg with
    | some err => ((toString err).splitOn "put each command on its own line;").length > 1
    | none => false

/-- Find the first token position `splitPos` in `(start, stop)` where the prefix `[start, splitPos)`
is complete in context (`prefixOk`) and `[splitPos, stop)` parses as an actual command in context
(`isCommandAt`). Fails explicitly on scan fuel exhaustion. -/
def findJoinedCommandChecked (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw)
    (prefixOk : ParserContext → ParserState → Array (String.Pos.Raw × String) → Nat → Bool)
    (fuel : Nat := scanFuel) : Except String (Option (String.Pos.Raw × String)) := do
  let cStop := contextUpTo c stop
  let toks ← tokensInChecked cStop s start stop fuel
  for i in [1:toks.size] do
    let (splitPos, openerWord) := toks[i]!
    if prefixOk cStop s toks i && isCommandAt cStop s splitPos stop then
      return some (splitPos, openerWord)
  return none

/-- Find the first split index `i` produced by `candidateSplits cStop toks` (with `0 < i < toks.size`)
where `[toks[i].1, stop)` parses as an actual command in context (`isCommandAt`). Avoids quadratic
prefix rebuilding when valid prefix lengths are known up front. Fails explicitly on scan fuel
exhaustion. -/
def findJoinedCommandSplitsChecked (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw)
    (candidateSplits : ParserContext → Array (String.Pos.Raw × String) → Array Nat)
    (fuel : Nat := scanFuel) : Except String (Option (String.Pos.Raw × String)) := do
  let cStop := contextUpTo c stop
  let toks ← tokensInChecked cStop s start stop fuel
  for i in candidateSplits cStop toks do
    if h : 0 < i ∧ i < toks.size then
      let (splitPos, openerWord) := toks[i]
      if isCommandAt cStop s splitPos stop then
        return some (splitPos, openerWord)
  return none

end Arta.Layout
