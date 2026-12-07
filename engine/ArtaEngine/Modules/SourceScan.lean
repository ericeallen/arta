module
public import ArtaEngine.Modules.ChapterReading

public section
/-! Scan chapter commands and their original UTF-8 ranges. The formula text of a
heading remains input to the fixed formula reader. -/
namespace ArtaEngine.Modules.SourceScan

structure Line where
  span : Span
  text : String
  indented : Bool
  deriving Repr

structure Command where
  first : Line
  body : Array Line
  deriving Repr

def Command.span (c : Command) : Span :=
  ⟨c.first.span.startByte, (c.body.back?.getD c.first).span.endByte⟩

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

def commands (source : SourceSnapshot) : Except String (Array Command) := do
  let mut state := State.code
  let mut offset := 0
  let mut result := #[]
  let mut pending : Option Command := none
  for raw in source.text.splitOn "\n" do
    let span := (⟨offset, offset + raw.utf8ByteSize⟩ : Span)
    offset := span.endByte + 1
    let whitespace := fun (s : String) => s.startsWith " " || s.startsWith "\t"
    let leading := match state with
      | .code => some (whitespace raw)
      | .block _ atOpen => atOpen
      | .quotedName | .literal | .escaped => none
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
