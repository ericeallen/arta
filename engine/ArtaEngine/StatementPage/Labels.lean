module
public import ArtaEngine.Core.Types
public import ArtaEngine.Modules.ChapterReading
public import Lean.Data.Json.FromToJson
public import Lean.Data.Json.Parser

public section
/-! The visible spelling of declaration names and the author labels of a displayed declaration.
Reading a page's text can only refuse, since what is wrong is the text. Marking labels in a
declaration the engine displays can only fail to be available, since the engine could not display
what it shaped. -/
namespace ArtaEngine.StatementPage
open Lean Modules
open ArtaEngine.Core (Refusal Limit)

/-- A library parser's failure, as the page reader's refusal. -/
private def refusing {α : Type} (read : Except String α) : Except Refusal α :=
  read.mapError (⟨·⟩)

private def components : Name → Array Json
  | .anonymous => #[]
  | .str parent s => (components parent).push (.str s)
  | .num parent i => (components parent).push (toJson i)

/-- A declaration name as the page spells it: dotted where that spelling reads back as the same
name, and otherwise the JSON array of its components, so that a string component containing a
period stays distinct from two components. -/
def objectName (name : Name) : String :=
  if !name.isAnonymous && name.toString.toName == name then name.toString
  else (Json.arr (components name)).compress

def readObjectName (s : String) : Except Refusal Name := do
  let n ← if s.startsWith "[" then do
      let parts ← refusing (Json.parse s >>= Json.getArr?)
      parts.foldlM (init := .anonymous) fun parent part => do
        match part with
        | .str c => return Name.str parent c
        | _ => return Name.num parent (← refusing part.getNat?)
    else pure s.toName
  unless !n.isAnonymous && objectName n == s do throw ⟨"invalid declaration name"⟩
  return n

inductive LabelRole where
  | number | title | phrase (row : Name)
  deriving BEq, Repr

structure Label where
  span : Span
  role : LabelRole
  deriving BEq, Repr

structure LabeledText where
  text : String
  /-- Ranges in the displayed UTF-8 text. A formula encloser has no label range. -/
  labels : List Label

private def opening := "⟦author "
private def closing := "⟧"

private def slice (bytes : ByteArray) (a b : Nat) : Except String String := do
  unless a ≤ b && b ≤ bytes.size do throw "label range outside its declaration"
  let some s := String.fromUTF8? (bytes.extract a b) | throw "label splits a code point"
  return s

/-- The chapter reader validates the item, title or phrase grammar. This codec also requires each
indicated field to be a single visible label in either edition. -/
private def field (s : String) : Except String String := do
  if s.isEmpty || s.any (fun c => c.isWhitespace && c != ' ' ||
      ['<', '>', '&', '⟦', '⟧'].contains c) then throw "invalid author label"
  return opening ++ s ++ closing

/-- Mark the author's labels in a declaration the engine displays. The spans are the engine's own,
so a failure is the engine's: no verdict, with the reason. -/
def markLabels (source : String) (labels : List Label) : Except Limit LabeledText :=
  (go source.toUTF8).mapError .engine
where
  go (bytes : ByteArray) : Except String LabeledText := do
    let mut written := ""
    let mut pos := 0
    let mut spans := #[]
    for label in labels do
      written := written ++ (← slice bytes pos label.span.startByte)
      let token ← slice bytes label.span.startByte label.span.endByte
      let start := written.utf8ByteSize
      written := written ++ (← field token)
      spans := spans.push { label with span := ⟨start, written.utf8ByteSize⟩ }
      pos := label.span.endByte
    return ⟨written ++ (← slice bytes pos bytes.size), spans.toList⟩

/-- Decode only the fields claimed by this edition's visible source map. The page reader checks
the recovered roles and their positions against the fresh parse. -/
def unmarkLabels (display : LabeledText) : Except Refusal String := refusing do
  let bytes := display.text.toUTF8
  let mut source := ""
  let mut pos := 0
  for label in display.labels do
    source := source ++ (← slice bytes pos label.span.startByte)
    let tagged ← slice bytes label.span.startByte label.span.endByte
    unless tagged.startsWith opening && tagged.endsWith closing do throw "missing author label tag"
    let token := ((tagged.drop opening.length).dropEnd closing.length).toString
    unless (← field token) == tagged do throw "malformed author label"
    source := source ++ token
    pos := label.span.endByte
  return source ++ (← slice bytes pos bytes.size)

private def LabelRole.text : LabelRole → String
  | .number => "number"
  | .title => "title"
  | .phrase row => "phrase " ++ objectName row

/-- The map is visible in both editions. Byte offsets are local to this declaration. -/
def labelMap (labels : List Label) : String :=
  "\n".intercalate (labels.map fun l => s!"{l.span.startByte} {l.span.endByte} {l.role.text}")

def readLabelMap (mapText : String) : Except Refusal (List Label) := do
  if mapText.isEmpty then return []
  let labels ← (mapText.splitOn "\n").mapM fun line => do
    let start :: stop :: roleParts := line.splitOn " " | throw ⟨"malformed author label map"⟩
    let some a := start.toNat? | throw ⟨"invalid label start"⟩
    let some b := stop.toNat? | throw ⟨"invalid label end"⟩
    let role ← match roleParts with
      | ["number"] => pure LabelRole.number
      | ["title"] => pure LabelRole.title
      | "phrase" :: parts => .phrase <$> readObjectName (" ".intercalate parts)
      | _ => throw ⟨"unknown author label role"⟩
    return { span := ⟨a, b⟩, role : Label }
  unless labelMap labels == mapText do throw ⟨"noncanonical author label map"⟩
  return labels

end ArtaEngine.StatementPage
