module
public import ArtaEngine.Modules.ChapterReading

public section
/-! # Chapter command scanner

Split raw chapter text into indentation-grouped top-level `Command`s (column 0 starts a command;
indented lines attach to its `body`) while preserving each line's UTF-8 byte span for `ArtaReader`.
`clean` strips `--` and nested `/- ... -/` comments outside strings and `«...»` identifiers,
carrying a multi-line block comment's opening indentation flag across its span so closing a comment
mid-line does not start a spurious top-level command. -/
namespace ArtaEngine.Modules.SourceScan

/-- One non-empty comment-stripped line with its raw UTF-8 span in the chapter source. -/
structure Line where
  span : Span
  text : String
  indented : Bool
  deriving Repr

/-- A top-level chapter command: one unindented header line followed by its indented body lines. -/
structure Command where
  first : Line
  body : Array Line
  deriving Repr

/-- Original UTF-8 byte range covering the entire command from its header through its last line. -/
def Command.span (c : Command) : Span :=
  ⟨c.first.span.startByte, (c.body.back?.getD c.first).span.endByte⟩

/-- Lexer state carried across characters and lines when stripping comments. -/
private inductive State where
  | code | block (depth : Nat) (leadingIndent : Option Bool) | quotedName | literal | escaped

/-- A comment separates tokens. Comment delimiters inside strings or quoted
identifiers are ordinary text. Block comments can nest and span lines. -/
private def clean (leading : Option Bool) : State → String → List Char → String × State
  | state, out, [] => (out, match state with | .escaped => .literal | s => s)
  | .code, out, '-' :: '-' :: _ => (out, .code)
  | .code, out, '/' :: '-' :: tail => clean leading (.block 0 leading) (out.push ' ') tail
  | .block n indent, out, '/' :: '-' :: tail => clean leading (.block (n+1) indent) out tail
  | .block 0 _, out, '-' :: '/' :: tail => clean leading .code out tail
  | .block (n+1) indent, out, '-' :: '/' :: tail => clean leading (.block n indent) out tail
  | .block n indent, out, _ :: tail => clean leading (.block n indent) out tail
  | .code, out, '«' :: tail => clean none .quotedName (out.push '«') tail
  | .quotedName, out, '»' :: tail => clean none .code (out.push '»') tail
  | .code, out, '"' :: tail => clean none .literal (out.push '"') tail
  | .literal, out, '"' :: tail => clean none .code (out.push '"') tail
  | .literal, out, '\\' :: tail => clean none .escaped (out.push '\\') tail
  | .escaped, out, c :: tail => clean none .literal (out.push c) tail
  | .code, out, c :: tail =>
    clean (if c == ' ' || c == '\t' then leading else none) .code (out.push c) tail
  | .quotedName, out, c :: tail => clean none .quotedName (out.push c) tail
  | .literal, out, c :: tail => clean none .literal (out.push c) tail

/-- Split a chapter snapshot into top-level commands, rejecting unterminated comments or quotes
and any indented line before the first command. -/
def commands (source : SourceSnapshot) : Except String (Array Command) := do
  let mut state := State.code
  let mut offset := 0
  let mut result := #[]
  let mut pending : Option Command := none
  for raw in source.text.splitOn "\n" do
    let span := (⟨offset, offset + raw.utf8ByteSize⟩ : Span)
    offset := span.endByte + 1
    let whitespace := fun (s : String) => s.startsWith " " || s.startsWith "\t"
    -- Carry whether the line began with whitespace across block comments so code resuming after
    -- `-/` keeps the indentation status of the line where the comment opened.
    let leading := match state with
      | .code => some (whitespace raw)
      | .block _ atOpen => atOpen
      | .quotedName | .literal | .escaped => none
    -- Lines continuing an open string literal or quoted identifier always attach to the command.
    let continued := state matches .quotedName | .literal | .escaped
    let (cleaned, next) := clean leading state "" raw.toList
    state := next
    let trimmed := cleaned.trimAscii.toString
    if trimmed.isEmpty then continue
    let line : Line := ⟨span, trimmed, continued || leading.getD (whitespace cleaned)⟩
    if line.indented then
      let some p := pending | throw "indented text precedes the first chapter command"
      pending := some {p with body := p.body.push line}
    else
      if let some p := pending then result := result.push p
      pending := some ⟨line, #[]⟩
  match state with
  | .code => pure ()
  | .block .. => throw "unterminated block comment in chapter source"
  | .quotedName | .literal | .escaped => throw "unterminated quoted token in chapter source"
  if let some p := pending then result := result.push p
  return result

end ArtaEngine.Modules.SourceScan
