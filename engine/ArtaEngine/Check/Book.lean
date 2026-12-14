module
public import ArtaEngine.Check.Driver
public import ArtaEngine.Modules.Interface
public import ArtaReader.Export

public section
/-! Registered standalone Axler pages. The manifest binds each reading context and canonical
interface to an offline challenge. No proof input participates in this lookup. -/
namespace ArtaEngine.Check.Book
open Lean System Modules StatementPage
open ArtaEngine.Core (Result)

/-- The reviewed manifest is part of the installation, including the association of the file
digests with the target. A replacement manifest cannot authorize replacement files. -/
def manifestPin := "bf21c80f4f1172340367a19a5473a54323e3cb7698c501807862ae3e1bdac45d"

private def pinned (path : FilePath) (digest : String) : IO Snapshot := do
  let observed ← snapshotFile path
  unless observed.hash.hex == digest do throw (IO.userError s!"installed {path.fileName.getD path.toString} SHA-256 differs")
  return observed

private def displayTitle : Option String → String
  | some t => s!"({t})"
  | none => "<untitled>"

/-- Validate a registered entry's mandatory book-printed heading digest. Whether a submitted page is
reworded is decided from the page's lines against `printed.arta`, not from a manifest flag. -/
def parsePrintedField (target : Name) (row : Json) : Except String String := do
  if (row.getObjVal? "reworded").isOk then
    throw s!"registered page {target} must not carry a reworded manifest flag"
  match row.getObjVal? "printed" with
  | .error _ | .ok .null => throw s!"registered page {target} is missing its printed form"
  | .ok (.str digest) =>
    if digest.trimAscii.isEmpty then throw s!"registered page {target} is missing its printed form"
    else pure digest
  | .ok _ => throw s!"invalid registered printed digest for {target}"

/-- Validate the book-printed heading accompanying a registration: non-empty UTF-8 whose
first line names the same theorem with the same title and has at least one statement body line. -/
def checkPrintedHeading (target namespaceRoot : Name) (title : Option String)
    (bytes : ByteArray) : Except String String := do
  let some raw := String.fromUTF8? bytes | throw s!"invalid installed printed form for {target}"
  let text := raw.trimAsciiEnd.toString
  if text.trimAscii.isEmpty then
    throw s!"registered page {target} has an empty printed form"
  let first :: rest := text.splitOn "\n" | throw s!"registered page {target} has an empty printed form"
  let parsed ← ArtaReader.parseHeadingName first.trimAscii.toString
  unless parsed.id.inNamespace namespaceRoot == target do
    throw s!"printed form names {parsed.id.inNamespace namespaceRoot}, expected {target}"
  unless parsed.title == title do
    throw s!"printed form title differs for {target}: expected {displayTitle title}, got {displayTitle parsed.title}"
  unless rest.any (fun l => !l.trimAscii.isEmpty) do
    throw s!"registered page {target} printed form has no statement body"
  return text

/-- Emit the rewording notice and book-printed form exactly when the submitted heading's lines
differ from the pinned printed heading's lines. -/
def rewordingBlocks (publishedSource : Name) (chapter : ChapterId) (printed : String)
    (submittedLines : List String) : List Block :=
  let printedLines := (printed.splitOn "\n").map (fun l => l.trimAscii.toString)
    |>.filter (!·.isEmpty)
  if printedLines == submittedLines then []
  else [
    ⟨.rewordedHeading, s!"This heading is reworded from {publishedSource} ({chapter.book} · {chapter.chapter}); the kernel checked the reworded statement equal to the registered theorem."⟩,
    ⟨.printedHeading, printed⟩]

private structure Entry where
  target : Name
  title : Option String
  printedHeading : String
  base : ShapingBase
  interfaceBytes : ByteArray
  headings : ByteArray
  challengePath : FilePath
  challengePin : String

private def loadEntry (root : FilePath) (row : Json) : IO Entry := do
  let field := fun key => IO.ofExcept (row.getObjValAs? String key)
  let short ← field "name"
  unless (FilePath.mk short).fileName == some short do throw (IO.userError "invalid registered page directory")
  let chapter ← field "chapter"
  let title : Option String ← match row.getObjVal? "title" with
    | .ok .null => pure none
    | .ok (.str s) => pure (some s)
    | .ok _ => throw (IO.userError "invalid registered title")
    | .error _ => throw (IO.userError "missing registered title")
  let dir := root / short
  let signatures ← pinned (dir / "signatures.ndjson") (← field "signatures")
  let host ← IO.ofExcept (ArtaReader.readSignatures signatures.bytes)
  let ns := `Corpus.Axler
  let target := ns.str short
  if host.contains target then throw (IO.userError s!"installed reading signatures already contain {target}")
  let visible ← IO.ofExcept (row.getObjValAs? (Array String) "visible")
  let bookRows ← match row.getObjVal? "rows" with
    | .error _ | .ok .null => pure ShapingRows.empty
    | .ok (.str digest) => do
      let rowsSnap ← pinned (dir / "rows.json") digest
      let some rowsText := String.fromUTF8? rowsSnap.bytes | throw (IO.userError "invalid installed book rows")
      IO.ofExcept (ShapingRows.read rowsText)
    | .ok _ => throw (IO.userError "invalid registered rows digest")
  let base : ShapingBase := {
    chapter := ⟨`Axler, chapter.toName⟩, namespaceRoot := ns, publishedSource := `Axler2024, host,
    visible := Std.HashSet.ofList (visible.toList.map String.toName),
    bookRows,
    nouns := #[.ofType "ℝ or ℂ" ArtaReader.scalarChoice,
      .carrierOver "an inner product space" ArtaReader.innerClass,
      .carrierOver "a vector space" ArtaReader.vectorClass] }
  let printedDigest ← IO.ofExcept (parsePrintedField target row)
  let printedSnap ← pinned (dir / "printed.arta") printedDigest
  let printedHeading ← IO.ofExcept (checkPrintedHeading target ns title printedSnap.bytes)
  let iface ← pinned (dir / "interface.bin") (← field "interface")
  let headings ← pinned (dir / "headings.json") (← field "headings")
  let inventory := Json.arr #[Json.mkObj [("theorem", .arr (ArtaReader.nameParts target))],
    Json.mkObj [("reserve", .arr (ArtaReader.nameParts ns))]]
  let some json := String.fromUTF8? headings.bytes | throw (IO.userError "invalid installed headings")
  unless (← IO.ofExcept (Json.parse json)) == inventory do
    throw (IO.userError s!"installed heading inventory does not designate {target}")
  return ⟨target, title, printedHeading, base, iface.bytes, headings.bytes, dir / "challenge.ndjson", ← field "challenge"⟩

/-- Each edition is checked against the interface and target we designated before opening the proof. -/
structure Fixed where
  private mk ::
  private entry : Entry
  private source : ChapterShape

private def designate (entry : Entry) (shape : ChapterShape) : Except AdmissionError Fixed := do
  let selected ← (shape.select (some entry.target)).mapError .refused
  unless selected.title == entry.title do
    throw (.refused s!"registered title differs for {entry.target}: expected {displayTitle entry.title}, got {displayTitle selected.title}")
  unless (← Encoding.interface shape) == entry.interfaceBytes do
    throw (.refused s!"registered interface differs: {entry.target}")
  unless shape.imports.isEmpty && shape.declarations.all (fun d =>
      d.dependencies.holes.isEmpty && d.dependencies.conjectures.isEmpty) do
    throw (.unavailable "registered page requires linked assumptions")
  return ⟨entry, shape⟩

/-- The shaper already validated the first line. Locate its optional number and parenthesized
title on the comment-free line so both remain visibly attributed to the author. -/
private def labelHeading (line : String) (body : Array SourceScan.Line) : Except ArtaEngine.Core.Limit LabeledText := do
  let parsed ← (ArtaReader.parseHeadingName line).mapError .engine
  let wordChar := fun (c : Char) => !c.isWhitespace
  let next := fun (s : String.Slice) => (s.dropWhile wordChar).trimAsciiStart
  let start := next line.toSlice
  let (labels, named) : List Label × String.Slice := if parsed.item.isSome then
      let token := start.takeWhile wordChar
      let pos := line.utf8ByteSize - start.toString.utf8ByteSize
      ([⟨⟨pos, pos + token.toString.utf8ByteSize⟩, .number⟩], next start)
    else ([], start)
  let title := next named
  let labels := if title.isEmpty then labels else
    labels ++ [⟨⟨line.utf8ByteSize - title.toString.utf8ByteSize + 1, line.utf8ByteSize - 1⟩, .title⟩]
  markLabels ("\n".intercalate (line :: body.toList.map (fun l => "  " ++ l.text))) labels

private def blocks (fixed : Fixed) : Result (List Block) :=
  match page with
  | .ok bs => .ok bs
  | .error why => .unavailable why
where
  page : Except ArtaEngine.Core.Limit (List Block) := do
    let s := fixed.source
    let d ← (s.select (some fixed.entry.target)).mapError .engine
    let commands ← (SourceScan.commands s.source).mapError .engine
    let mut formal : Array Block := #[]
    let mut statement := none
    let mut submittedLines : List String := []
    for cmd in commands do
      if cmd.span == d.origin.span then
        let marked ← labelHeading cmd.first.text cmd.body
        statement := some marked.text
        submittedLines := cmd.first.text :: cmd.body.toList.map (·.text)
        formal := formal ++ #[⟨.declaration, marked.text⟩, ⟨.authorLabels, labelMap marked.labels⟩]
      else
        if !cmd.body.isEmpty then throw (.engine "unsupported standalone scope display")
        formal := formal ++ #[⟨.scopeChange, cmd.first.text⟩, ⟨.authorLabels, ""⟩]
    let some heading := statement | throw (.engine "missing displayed heading")
    let reworded := rewordingBlocks s.publishedSource s.id fixed.entry.printedHeading submittedLines
    return [⟨.statement, heading⟩] ++ reworded ++
      [⟨.scope, s!"{s.id.book} · {s.id.chapter}\nNamespace {s.scopes[d.scope].namespaceName}"⟩,
       ⟨.reference, objectName d.name⟩, ⟨.object, objectName d.name⟩] ++ formal.toList ++ [⟨.holes, "[]"⟩]

/-- With no explicit selector, use the written heading name only to locate a reading context.
Target selection and interface comparison below both use the shaper's actual declaration. -/
private def readPage (first : Entry) (rest : List Entry) (requested : Option Name)
    (source : SourceSnapshot) : Except AdmissionError ChapterShape := do
  let entries := first :: rest
  if let some e := entries.find? (fun e => requested == some e.target) then
    return ← shapeChapter e.base source
  if let .ok commands := SourceScan.commands source then
    for cmd in commands do
      if let .ok h := ArtaReader.parseHeadingName cmd.first.text then
        if let some e := entries.find? (fun e => h.id.inNamespace e.base.namespaceRoot == e.target) then
          return ← shapeChapter e.base source
  -- An unregistered heading has no designated base. Any reading can supply its name
  -- for selection to refuse. Judge a reading failure only if every base agrees.
  match shapeChapter first.base source with
  | .ok shape => return shape
  | .error why =>
    let mut agree := true
    for e in rest do
      match shapeChapter e.base source with
      | .ok shape => return shape
      | .error other => agree := agree && other == why
    if agree then throw why
    throw (.unavailable "no unique registered context for this statement")

def load (bin : FilePath) (requested : Option Name) : IO (Backend Fixed) := do
  let manifest ← pinned (bin / "book.json") manifestPin
  let some text := String.fromUTF8? manifest.bytes | throw (IO.userError "invalid installed book manifest")
  let rows ← IO.ofExcept (Json.parse text >>= Json.getArr?)
  let entries ← rows.toList.mapM (loadEntry (bin / ".." / "public-check-book"))
  let first :: rest := entries | throw (IO.userError "empty installed book")
  let names := entries.map (·.target)
  unless names.eraseDups == names do throw (IO.userError "duplicate theorem in installed book")
  let lookup := fun name => entries.find? (fun e => e.target == name)
  return {
    shape := fun input => pure do
      let source ← (SourceSnapshot.freeze input.bytes input.hash).mapError .refused
      readPage first rest requested source
    select := fun s name => Id.run do
      if let some n := name then
        if (lookup n).isNone then return .refused ⟨s!"unregistered theorem: {n}"⟩
      match s.select name with
      | .error why => return .refused ⟨why⟩
      | .ok d =>
        if (lookup d.name).isNone then return .refused ⟨s!"unregistered theorem: {d.name}"⟩
        return .ok d
    designate := fun s d => pure <| match lookup d.name with
      | some e => admission (designate e s)
      | none => .unavailable (.engine "selected registration disappeared")
    exports := fun fixed => do
      let e := fixed.entry
      let challenge ← pinned e.challengePath e.challengePin
      return .ok ⟨e.headings, challenge.bytes, none⟩
    assumptions := fun _ => ⟨#[], #[], #[]⟩
    supportingInputs := fun _ => #[]
    display := blocks
    readback := fun fixed bytes => verify bytes
      (fun source => admission (shapeDisplayed fixed.entry.base source >>= designate fixed.entry))
      (fun fresh => match blocks fixed, blocks fresh with
        | .ok a, .ok b => if a == b then .ok () else .refused ⟨"display differs from the frozen statement"⟩
        | .unavailable why, _ | _, .unavailable why => .unavailable why
        | .refused why, _ | _, .refused why => .refused why)
      blocks
    proofText := fun _ _ => pure (.unavailable (.engine "proof-text assembly is unavailable")) }

end ArtaEngine.Check.Book
