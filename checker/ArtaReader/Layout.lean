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

/-- The lines of code that begin after the line of `start`, before `stop` (and before the
context's end), in order, up to and including the first of which `last` holds. `s` is used only
as a scratch state: nothing it holds after is kept, so that no token read here is cached for
the parse that follows (`withCacheFn` does not key its cache on where the input ends). -/
partial def linesAfter (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (last : Line → Bool := fun _ => false) : Array Line :=
  go (whitespace c (s.setPos start)) #[] 100000
where
  /-- The lines from the token at `s.pos` on, at most `fuel` tokens more. -/
  go (s : ParserState) (found : Array Line) : Nat → Array Line
    | 0 => found
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || c.atEnd s.pos then found else
      let read := tokenFn [] c s
      let (next, begins) := if read.hasError then
          -- Not a token Lean knows: go on from the next line, whose first token is a line's.
          match nextLine s.pos with
          | none => (s.setPos c.endPos, false)
          | some after => (whitespace c (s.setPos after), true)
        else (read.popSyntax, endsLine read.stxStack.back)
      if next.hasError || next.pos ≥ stop || c.atEnd next.pos then found
      else if begins then
        let line := lineAt next.pos
        if last line then found.push line else go next (found.push line) fuel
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
      let depth := if !text.isEmpty && "([{⟨⦃⟪⌊⌈".contains text.back then depth + 1
        else if !text.isEmpty && ")]}⟩⦄⟫⌋⌉".contains text.front then depth - 1 else depth
      go read.popSyntax depth fuel

/-- The first line of code after the line of `start`, before `stop`, of which `p` holds. -/
def firstLine? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (p : Line → Bool) : Option Line :=
  (linesAfter c s start stop p).back?.filter p

/-- The column of the sentences of the block being read: that of the position the block saved
(`withPosition`), or else that of `pos`'s line's first token. -/
def blockColumn (c : ParserContext) (pos : String.Pos.Raw) : Nat :=
  match c.savedPos? with
  | some saved => (c.fileMap.toPosition saved).column
  | none =>
    let lineStart := c.fileMap.lineStart (c.fileMap.toPosition pos).line
    let text := String.Pos.Raw.extract c.inputString lineStart pos
    text.length - text.trimAsciiStart.toString.length

/-- Whether a line begins with a documentation comment (a declaration's or a module's), which
Lean's whitespace does not skip, since it belongs to the declaration or section after it, never
to a proof. -/
def beginsDocComment (line : Line) : Bool :=
  line.words.head? == some "/--" || line.words.head? == some "/-!"

/-- Where the sentence that begins at `start` ends: before the first later line of code at or
left of `column`, the column of its block's sentences, which begins the next sentence or
ends the block, or that begins a documentation comment, however indented, which begins the next
command; or where the input ends. A sentence is its first line and every later line indented
more deeply: its formulas' continuations, a chain's links, its consequences, its
justifications, and a block it opens. -/
def sentenceEnd (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) (column : Nat) :
    String.Pos.Raw :=
  ((firstLine? c s start c.endPos fun line => line.column ≤ column || beginsDocComment line).map
    (·.begins)).getD c.endPos

/-- Where the block of the sentence that begins at `start` ends, its sentences being at
`column`: before the first later line of code left of that column, which belongs to an outer
block, or that begins a documentation comment; or where the input ends. A block at the margin
ends at the next line of code at the margin, as a command begins there. -/
def blockEnd (c : ParserContext) (s : ParserState) (start : String.Pos.Raw) (column : Nat) :
    String.Pos.Raw :=
  ((firstLine? c s start c.endPos fun line => line.column < max column 1 ||
      beginsDocComment line).map (·.begins)).getD c.endPos

end Arta.Layout
