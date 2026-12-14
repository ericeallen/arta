import ArtaEngine.Check.FinalRecord

open Lean ArtaEngine ArtaEngine.Check ArtaEngine.Modules ArtaEngine.StatementPage
open ArtaEngine.Core (Limit Result)

/-! The statement page's controls: both editions, the fresh reading, label roles, the class of
each failure, atomic publication, and the final record's public labels and exits. The test
installation is deliberately the synthetic fixture, `ChapterShape.fixture`. -/

private def pilotLabels : List Label := [⟨⟨8, 11⟩, .number⟩, ⟨⟨12, 20⟩, .title⟩]

/-- What the fixture shaper reads back from a page. A page whose statement differs from the
registered source is refused: what is wrong is the text. -/
private def readPilot (bytes : ByteArray) : Result ChapterShape :=
  match ChapterShape.fixture with
  | .error why => .unavailable (.engine why)
  | .ok pilot =>
    if pilot.source.bytes == bytes then .ok pilot
    else .refused ⟨"displayed statement differs from the pilot source"⟩

private def blocksOf (labels : List Label) (shape : ChapterShape) : Except Limit (List Block) := do
  let target ← (shape.select none).mapError .engine
  let source ← (target.origin.span.text shape.source).mapError .engine
  let marked ← markLabels source labels
  return [⟨.statement, marked.text⟩, ⟨.scope, s!"Chapter {shape.id.chapter}\nNamespace {shape.namespaceRoot}"⟩,
    ⟨.reference, objectName target.name⟩, ⟨.object, objectName target.name⟩,
    ⟨.declaration, marked.text⟩, ⟨.authorLabels, labelMap marked.labels⟩,
    ⟨.holes, "[]"⟩, ⟨.commentary, "Author labels identify the number and title supplied by the author."⟩]

/-- The engine's display of its own reading: a failure to display is the engine's. -/
private def drawWith (labels : List Label) (shape : ChapterShape) : Result (List Block) :=
  match blocksOf labels shape with
  | .ok blocks => .ok blocks
  | .error why => .unavailable why

private def draw := drawWith pilotLabels

private def comparePilot (original fresh : ChapterShape) : Result Unit :=
  match original.select none, fresh.select none with
  | .ok a, .ok b => if a.name == b.name && a.type == b.type then .ok () else .refused ⟨"target differs"⟩
  | _, _ => .unavailable (.engine "missing pilot target")

private def checkPilot (pilot : ChapterShape) (bytes : Editions) : Result (CheckedEditions bytes) :=
  verify bytes readPilot (comparePilot pilot) draw

private def accepts {α : Type} (attempt : Result α) (what : String) : Except String α :=
  match attempt with
  | .ok a => pure a
  | .refused why => throw s!"{what} was refused: {why.message}"
  | .unavailable why => throw s!"{what} had no verdict: {repr why}"

/-- The attempt must be refused, for the given reason. No verdict is not a refusal. -/
private def refuses {α : Type} (attempt : Result α) (reason : String) : Except String Unit :=
  match attempt with
  | .refused why => unless why.message.contains reason do throw s!"expected {reason.quote} in {why.message.quote}"
  | .unavailable why => throw s!"no verdict where {reason.quote} should be refused: {repr why}"
  | .ok _ => throw s!"accepted a case requiring {reason.quote}"

/-- The attempt must have no verdict, and refuse nothing. -/
private def withholds {α : Type} (attempt : Result α) (expected : Limit → Bool) (what : String) :
    Except String Unit :=
  match attempt with
  | .unavailable why => unless expected why do throw s!"{what}: wrong limit {repr why}"
  | .refused why => throw s!"{what} was refused, not withheld: {why.message}"
  | .ok _ => throw s!"{what} was accepted"

private def ofReading {α : Type} : Except ArtaEngine.Core.Refusal α → Result α
  | .ok a => .ok a
  | .error why => .refused why

private def edit (bytes : ByteArray) (a b : String) : ByteArray :=
  ((String.fromUTF8? bytes).getD "").replace a b |>.toUTF8

private def engineLimit (reason : String) : Limit → Bool
  | .engine why => why.contains reason
  | .exhausted | .source _ | .process _ => false

/-- Each failure keeps the class its producer gave it. A label the engine cannot mark in its own
display is no verdict; a label map in the page text that does not read is refused. -/
private def classes : Except String Unit := do
  let pilot ← ChapterShape.fixture
  let blocks ← accepts (draw pilot) "the pilot display"
  let pages := render blocks
  let check := checkPilot pilot
  unless (markLabels "Theorem 1.1" [⟨⟨8, 40⟩, .number⟩]) matches .error (.engine _) do
    throw "an unmarkable label in the engine's display was not the engine's limit"
  withholds (verify pages readPilot (comparePilot pilot) (drawWith [⟨⟨8, 400⟩, .number⟩]))
    (engineLimit "label range") "a display the engine cannot draw"
  for broken in ["8 11 number\n12 20", "8 11 numeral\n12 20 title", "08 11 number\n12 20 title", "x y title"] do
    unless readLabelMap broken matches .error _ do throw s!"read the malformed label map {broken.quote}"
    refuses (check (render (blocks.map fun b =>
      if b.role == .authorLabels then { b with content := broken } else b))) "label"
  withholds (verify pages (fun _ => .unavailable .exhausted) (comparePilot pilot) draw)
    (· == .exhausted) "a fresh reading out of allowance"
  withholds (verify pages readPilot (fun _ => .unavailable (.process "comparator stopped")) draw)
    (· == .process "comparator stopped") "a comparison that could not finish"
  refuses (verify pages readPilot (fun _ => .refused ⟨"target differs"⟩) draw) "target differs"

private def checks : Except String Unit := do
  let pilot ← ChapterShape.fixture
  let blocks ← accepts (draw pilot) "the pilot display"
  let pages := render blocks
  let check := checkPilot pilot
  discard <| accepts (check pages) "the pilot page"
  unless (String.fromUTF8? pages.html).any (·.contains "<a href=\"#") do
    throw "the statement has no link to its displayed declaration"
  refuses (check { pages with html := edit pages.html "href=\"#" "href=\"/" }) "HTML"
  refuses (check (render (blocks.filter (·.role != .object)))) "missing destination"
  refuses (check (render (blocks ++ [⟨.object, "Pilot.identity"⟩]))) "duplicate destination"
  refuses (check (render (blocks.map (fun b =>
    if b.role == .object || b.role == .reference then { b with content := "Other.target" } else b)))) "display"
  let numeric := objectName (.num `X 1)
  let string := objectName (.str `X "1")
  refuses (readback (render [⟨.reference, numeric⟩, ⟨.object, string⟩]) fun _ => .ok ()) "missing destination"
  let row := Name.str `Test "row».part"
  let labels : List Label := [⟨⟨0, 1⟩, .phrase row⟩]
  match readLabelMap (labelMap labels) with
  | .ok read => unless read == labels do throw "phrase row lost its name components"
  | .error why => throw s!"phrase row map was refused: {why.message}"
  let both := render (blocks.map fun b => { b with content := b.content.replace "P → P" "P ∧ P" })
  refuses (check both) "displayed statement"
  refuses (check { pages with html := edit pages.html "P → P" "P ∧ P" }) "displayed statement"
  refuses (check (render (blocks.filter (·.role != .scope)))) "display"
  refuses (check (render (blocks.filter (·.role != .holes)))) "display"
  refuses (check (render (blocks.filter (·.role != .declaration)))) "orphaned"
  let standing := "Throughout, let V be an inner product space over F."
  let phrase := "inner product space"
  let rowPrefix := "Definition 6.4 InnerProductSpace (inner product space)\n  Let F : outParam RealOrComplex.\n  An "
  let rowText := rowPrefix ++ phrase ++ " over F is a vector space V over F together with\n" ++
    "    an inner product, written ⟪u, v⟫ ∈ F, for u, v ∈ V,\n  such that\n" ++
    "    (inner product laws) (fun u v ↦ ⟪u, v⟫) is an inner product on V."
  let before := "Throughout, let V be an "
  let span : Span := ⟨before.utf8ByteSize, (before ++ phrase).utf8ByteSize⟩
  let phraseRole := LabelRole.phrase `Test.InnerProductSpace
  let some use := (markLabels standing [⟨span, phraseRole⟩]).toOption | throw "scoped phrase not marked"
  let some definition :=
      (markLabels rowText [⟨⟨rowPrefix.utf8ByteSize, (rowPrefix ++ phrase).utf8ByteSize⟩, phraseRole⟩]).toOption
    | throw "row phrase not marked"
  let context : List Block := [⟨.rowDeclaration, definition.text⟩, ⟨.authorLabels, labelMap definition.labels⟩,
    ⟨.scopeChange, use.text⟩, ⟨.authorLabels, labelMap use.labels⟩]
  let heading := "Theorem inner_definite\n  Let v ∈ V.\n  Then ⟪v, v⟫ = 0 ↔ v = 0."
  let chapter := include_str "../../../Corpus/Axler/Ch6A.lean"
  unless [rowText, standing, heading].all (fun source => chapter.contains source) do
    throw "transcribed page fragments changed"
  let sourceBlocks := context ++ [⟨.declaration, heading⟩, ⟨.authorLabels, ""⟩]
  accepts (readback (render sourceBlocks) fun decoded =>
    match bundleBytes decoded with
    | .ok bytes => if bytes == (rowText ++ "\n" ++ standing ++ "\n" ++ heading ++ "\n").toUTF8 then .ok ()
      else .refused ⟨"lost formal row, scoped phrase or declaration order"⟩
    | .error why => .refused why) "the row, scope change and declaration"
  refuses (ofReading (bundleBytes context)) "missing formal declarations"
  refuses (check (render (blocks ++ [⟨.commentary, "extra words"⟩]))) "extra display"
  refuses (check { pages with html := edit pages.html "<pre " "<article><pre " }) "HTML"
  refuses (check { pages with plain := pages.plain.push 0xff }) "UTF-8"
  let collision := "title and ⟦author x⟧"
  let some marked := (markLabels collision [⟨⟨0, 5⟩, .title⟩]).toOption | throw "collision not marked"
  let restored := (readLabelMap (labelMap marked.labels)).bind fun read => unmarkLabels ⟨marked.text, read⟩
  unless marked.text == "⟦author title⟧ and ⟦author x⟧" && restored.toOption == some collision do
    throw "a formula encloser changed role"
  refuses (check (render (blocks.map fun b =>
    if b.role == .authorLabels then { b with content := b.content.replace "title" "number" } else b))) "display"
  let entity := render [⟨.reading, "A < B & C > D; literal &lt; and ⟦author x⟧"⟩]
  accepts (readback entity fun decoded =>
    if decoded == [⟨.reading, "A < B & C > D; literal &lt; and ⟦author x⟧"⟩] then .ok ()
    else .refused ⟨"visible text changed during HTML decoding"⟩) "the entity page"
  refuses (readback (render [⟨.reading, "visible‮override"⟩]) fun _ => .ok ()) "invisible"
  -- A reworded statement page must carry both a rewording notice and the book's printed form.
  let notice := ⟨.rewordedHeading, "This heading is reworded from Axler2024; checked kernel-equal to the registered theorem."⟩
  let printed := ⟨.printedHeading, "Theorem 1.1 identity (identity)\n  For all P : Prop, P → P."⟩
  let rewordedBlocks := match blocks with
    | head :: tail => head :: notice :: printed :: tail
    | [] => [notice, printed]
  let drawReworded (shape : ChapterShape) : Result (List Block) :=
    match draw shape with
    | .ok (head :: tail) => .ok (head :: notice :: printed :: tail)
    | other => other
  let checkReworded (bytes : Editions) : Result (CheckedEditions bytes) :=
    verify bytes readPilot (comparePilot pilot) drawReworded
  let rewordedPages := render rewordedBlocks
  discard <| accepts (checkReworded rewordedPages) "a reworded statement page with its printed form"
  refuses (checkReworded (render (rewordedBlocks.filter (·.role != .printedHeading))))
    "reworded page is missing the printed form"
  refuses (readback (render (rewordedBlocks.filter (·.role != .printedHeading))) fun _ => .ok ())
    "reworded page is missing the printed form"
  refuses (checkReworded (render (rewordedBlocks.map fun b =>
    if b.role == .printedHeading then { b with content := "   " } else b)))
    "empty printed form"
  refuses (checkReworded (render (rewordedBlocks.filter (·.role != .rewordedHeading))))
    "printed form without a reworded heading notice"
  refuses (checkReworded (render (rewordedBlocks ++ [printed])))
    "duplicate reworded heading or printed form block"
  refuses (checkReworded (render blocks)) "display"
  refuses (checkReworded (render (rewordedBlocks.map fun b =>
    if b.role == .printedHeading then { b with content := b.content.replace "P → P" "P ∧ P" } else b)))
    "Printed heading"

/-- The record of a stage that failed. -/
private def stoppedAt (stage : Stage) (soFar : Evidence) (why : Result Empty)
    (occurrence : Option Occurrence := none) : Except String FinalRecord :=
  match FinalRecord.stopped stage soFar occurrence why with
  | .error record => pure record
  | .ok impossible => nomatch impossible

/-- Exercise each stage, failure class and occurrence through the public record and schema. -/
private def stoppedRecords : Except String (List FinalRecord) := do
  let kinds : List FileKind := [.statement, .exported, .written, .imported, .solution, .evidentChoices, .html, .plain]
  let positions : List ArtaEngine.Check.Position := [{ line := 1, column := 1 }, { line := 2^40, column := 7 }]
  let occurrences := [none, some (.declaration `T)] ++ kinds.flatMap fun kind =>
    positions.map fun p => some (Occurrence.input kind p)
  let failures : List (Result Empty) := [.refused ⟨"refusal"⟩, .unavailable .exhausted,
    .unavailable (.source "source"), .unavailable (.process "process"), .unavailable (.engine "engine")]
  let mut records := []
  for stage in Stage.all do
    for why in failures do
      for occurrence in occurrences do
        let record ← stoppedAt stage {} why occurrence
        if let some (.input _ p) := occurrence then
          let loc ← record.json.getObjVal? "occurrence"
          unless (← loc.getObjValAs? Nat "line") == p.line && (← loc.getObjValAs? Nat "column") == p.column do
            throw "recorded input position changed"
        records := record :: records
  return records

/-- Each ending's public label, verdict and exit, and a stopped record's target name. -/
private def recordControls (pages : Published) (solutionExport : SolutionExport) :
    Except String (List FinalRecord) := do
  let row := Name.str `Test "row».part"
  let named ← stoppedAt .kernel { selection := some ⟨row, .ordinary⟩ } (.unavailable (.process "not replayed"))
  unless (named.json.getObjValAs? String "target").toOption == some (objectName row) do
    throw "reported target lost its name components"
  let read (file : System.FilePath) (kind : FileKind) : Observed := ⟨file, kind, Digest.ofBytes file.toString.toUTF8⟩
  let completion (book : BookKind) (holes : Array Json) (kernel : Verdict) (requested : Tier) : Completion :=
    { selected := ⟨`Test.heading, book⟩, linked := ⟨holes, #[], #[]⟩, statement := read "statement.arta" .statement,
      proof := .exported "solution.ndjson" (Digest.ofBytes "solution.ndjson".toUTF8),
      supportingInputs := #[read "imported.arta" .imported],
      challenge := Digest.ofBytes "challenge".toUTF8, solutionExport, kernel,
      installation := [("name", "test installation")], pages, requested }
  let accepted (book : BookKind) (holes : Array Json) (tier : Tier) (strict : Bool) :=
    FinalRecord.completed (completion book holes .accepted tier) tier strict
  let residual := #[Json.mkObj [("source", "Test"), ("item", "P")]]
  let digest := Digest.ofBytes "proof text".toUTF8
  let .ok passed := Audit.pass.toResult digest | throw "a passing audit did not provide its evidence"
  let written := { completion .ordinary #[] .accepted .replay with proof := .written "proof.arta" digest passed }
  let cases : List (FinalRecord × String × Verdict) := [
    (FinalRecord.completed written .replay false, "accepted", .accepted),
    (accepted .ordinary #[] .replay true, "accepted", .accepted),
    (accepted .ordinary residual .replay false, "accepted, relative to these holes", .accepted),
    (accepted .statementBook residual .replay false, "accepted (statement book)", .accepted),
    (accepted .ordinary #[] .modular false, "accepted (modular), pending replay", .accepted),
    (accepted .ordinary residual .replay true, "refused", .refused),
    (accepted .ordinary #[] .modular true, "refused", .refused),
    (FinalRecord.completed (completion .ordinary #[] .refused .replay) .replay false, "no verdict", .noVerdict),
    (← stoppedAt .kernel {} (.unavailable (.process "checker interrupted")), "no verdict", .noVerdict)]
  for (record, label, verdict) in cases do
    unless record.verdict == verdict && (record.json.getObjValAs? String "verdict").toOption == some label &&
        (record.json.getObjValAs? Nat "exitCode").toOption == some verdict.exit.toNat do
      throw s!"wrong verdict, label or exit for {label}"
  return named :: cases.map (·.1) ++ (← stoppedRecords)

private def publication : IO Published := do
  let pilot ← IO.ofExcept ChapterShape.fixture
  let some blocks := (blocksOf pilotLabels pilot).toOption | throw (IO.userError "pilot display failed")
  let pages := render blocks
  IO.FS.withTempDir fun dir => do
    let .ok published ← publish dir pages (checkPilot pilot)
      | throw (IO.userError "the pilot page was not published")
    unless (Digest.ofBytes (← IO.FS.readBinFile published.html)) == published.htmlHash &&
           (Digest.ofBytes (← IO.FS.readBinFile published.plain)) == published.plainHash do
      throw (IO.userError "published bytes differ from the verified pair")
    -- The engine rendered these editions itself, so their refusal is the engine's failure.
    let broken := { pages with plain := edit pages.plain "P → P" "P ∧ P" }
    match ← publish dir broken (checkPilot pilot) with
    | .unavailable (.engine why) =>
      unless why.contains "displayed statement" do throw (IO.userError s!"wrong reason {why.quote}")
    | .unavailable why => throw (IO.userError s!"wrong limit for a refused page: {repr why}")
    | .refused why => throw (IO.userError s!"the engine's own page was refused: {why.message}")
    | .ok _ => throw (IO.userError "invalid page was published")
    unless (← dir.readDir).size == 1 do throw (IO.userError "failed publication left a directory")
    return published

/-- The kept solution: one directory of its own in the run's directory, no staging
directory left, a path relative to the run, and the digest of exactly the bytes kept there. -/
private def retention : IO SolutionExport := do
  let bytes := "{\"thm\":1}\n".toUTF8
  IO.FS.withTempDir fun dir => do
    let kept ← retain dir bytes
    let entries ← dir.readDir
    unless entries.size == 1 && entries.all (·.fileName.startsWith "arta-solution-") do
      throw (IO.userError s!"retention left {entries.map (·.fileName)}")
    unless kept.file.isRelative && kept.file.fileName == some "solution.ndjson" do
      throw (IO.userError s!"retained solution path is not relative to the run: {kept.file}")
    unless (← IO.FS.readBinFile (dir / kept.file)) == bytes && kept.digest == Digest.ofBytes bytes do
      throw (IO.userError "retained solution differs from the bytes its digest names")
    return kept

/-- With a path, also write each record the controls made, one per line, for the schema checks. -/
def main (args : List String) : IO Unit := do
  IO.ofExcept classes
  IO.ofExcept checks
  let records ← IO.ofExcept (recordControls (← publication) (← retention))
  match args with
  | [] => pure ()
  | [path] => IO.FS.writeFile path (String.join (records.map FinalRecord.line))
  | _ => throw (IO.userError "expected at most one record fixture output file")
  IO.println "Both editions, fresh source, label roles, failure classes, records, atomic publication and the kept solution passed."
