import ArtaReader.Preamble

/-!
# Reading text as written

A definition's left side, a labelled item's text, a structure's pattern: text that names what does
not exist yet when its command is parsed (`E(` is no token, `is a greedy denominator` no phrase), so
it is read as written, one atom, up to the first of its stop words outside brackets, and parsed by
its user at elaboration (`ArtaReader.Definitions`, `ArtaReader.LabelledLists`, `ArtaReader.Structures`).
Brief B6 wrote these readers for definitions' left sides; they moved here with the labelled list
whose items they read, and `ArtaReader.Definitions` exports them under its own names.
-/

namespace Arta.AsWritten

open Lean Parser


/-- A text that ends a left side or a labelled item: a word, as `iff`, which must stand alone; a
symbol written with whitespace around it, as `=`; or a symbol that may touch the text around it,
as `;`. -/
structure Stop where
  text : String
  /-- Whether whitespace must come before the text, and, for a symbol, after it. -/
  spaced : Bool := true
  deriving Inhabited

/-- Whether `c` continues a word or a name. -/
def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || isLetterLike c || isSubScriptAlnum c

/-- Opening brackets, inside which no stop is read. -/
def opening : List Char := ['(', '[', '{', '⟨', '⟪', '⦃']

/-- Closing brackets. -/
def closing : List Char := [')', ']', '}', '⟩', '⟫', '⦄']

/-- Whether `stop` is written at `pos` of `input`, before `bound`, standing as the stop requires
after it: a word not followed by a name character, a spaced symbol followed by whitespace. -/
def stopsAt (input : String) (pos bound : String.Pos.Raw) (stop : Stop) : Bool :=
  let stopEnd : String.Pos.Raw := ⟨pos.byteIdx + stop.text.utf8ByteSize⟩
  if stopEnd > bound then false
  else if String.Pos.Raw.extract input pos stopEnd != stop.text then false
  else if stopEnd == bound then true
  else
    let next := String.Pos.Raw.get input stopEnd
    if stop.text.all isNameChar then !isNameChar next
    else if stop.spaced then next.isWhitespace
    else true

/-- The first position, from `start` to `bound`, where one of `stops` is written outside
brackets, if there is one. -/
partial def findStop (input : String) (start bound : String.Pos.Raw) (stops : List Stop) :
    Option String.Pos.Raw :=
  go start 0 true
where
  /-- From `pos`, at bracket depth `depth`, whitespace or the start just before if `spaced`. -/
  go (pos : String.Pos.Raw) (depth : Nat) (spaced : Bool) : Option String.Pos.Raw :=
    if pos ≥ bound then none else
    let c := String.Pos.Raw.get input pos
    let stopsHere (stop : Stop) : Bool := (spaced || !stop.spaced) && stopsAt input pos bound stop
    if depth == 0 && stops.any stopsHere then some pos
    else
      let depth := if opening.contains c then depth + 1
        else if closing.contains c then depth - 1 else depth
      go (String.Pos.Raw.next input pos) depth c.isWhitespace

/-- The end of the text from `start` to `stop` without its trailing whitespace. -/
def trimmedEnd (input : String) (start stop : String.Pos.Raw) : String.Pos.Raw :=
  let text := String.Pos.Raw.extract input start stop
  let kept := text.trimAsciiEnd.toString
  ⟨start.byteIdx + kept.utf8ByteSize⟩

/-- Advance over the text of a left side or labelled item, up to the first of `stops` outside
brackets before the end of its sentence (`Preamble.sentenceBoundChecked`), or, with `toEnd`, to
that end. Excludes trailing comments and whitespace from the captured text. -/
def textUntilFn (stops : List Stop) (toEnd : Bool) (what : String) : ParserFn := fun c s =>
  let start := s.pos
  match Preamble.sentenceBoundChecked c s start with
  | .error msg => s.mkUnexpectedErrorAt msg start
  | .ok bound =>
    let found := findStop c.inputString start bound stops
    match found <|> (if toEnd then some bound else none) with
    | none => s.mkErrorAt s!"{what}, then {" or ".intercalate (stops.map (s!"`{·.text}`"))}" start
    | some rawStop =>
      match Layout.lastTokenEndChecked c s start rawStop with
      | .error msg => s.mkUnexpectedErrorAt msg start
      | .ok last? =>
        let stop := match last? with
          | some last => trimmedEnd c.inputString start last
          | none => trimmedEnd c.inputString start rawStop
        if stop ≤ start then s.mkErrorAt what start else s.setPos stop

/-- The text of a left side or labelled item, as one atom, never parsed (`textUntilFn`). -/
def textUntil (stops : List Stop) (toEnd : Bool) (what : String) : Parser :=
  { fn := rawFn (textUntilFn stops toEnd what) (trailingWs := true) }

end Arta.AsWritten
