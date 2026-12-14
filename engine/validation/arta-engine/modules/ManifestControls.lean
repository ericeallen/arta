import ArtaEngine.Modules.Replacement
import ArtaEngine.Modules.Subject
import Lean.Data.Json.Printer

open Lean ArtaEngine.Modules

/-- A closed root through the reader's one decoder, on an allowance of its own. -/
private def closedRoot (e : Lean.Expr) : ArtaReader.Read ArtaReader.ClosedExpr :=
  (ArtaReader.Search.evaluate (ArtaReader.ClosedExpr.fromWire e)).mapError toString

/-- `Template.ofHead` on an allowance of its own, its failures as text. -/
private def templateOfHead (sigs : ArtaReader.Signatures) (head : Name) (type : ArtaReader.ClosedExpr)
    (sources : List (ArtaReader.ParamSource n)) : Except String (ArtaReader.Template n) :=
  (ArtaReader.Search.evaluate (ArtaReader.Template.ofHead sigs head type sources)).mapError toString

/-- `Template.ofBody` on an allowance of its own, its failures as text. -/
private def templateOfBody (sig : ArtaReader.Signature) (sigs : ArtaReader.Signatures) (owner : Name)
    (type body : ArtaReader.ClosedExpr) (sources : List (ArtaReader.ParamSource n)) :
    Except String (ArtaReader.Template n) :=
  (ArtaReader.Search.evaluate (ArtaReader.Template.ofBody sig sigs owner type body sources)).mapError toString

private def refuse {α : Type} (r : Except AdmissionError α) (why : String) : Except String Unit :=
  match r with
  | .error (.refused msg) => unless msg.contains why do throw msg
  | _ => throw s!"expected refusal containing {why}"

private def n (s : String) := Json.arr #[Json.str s]
private def item (name : String) (source : Digest) (pins : List Json := []) :=
  Json.arr #[n name, Json.str source.hex, Json.arr pins.toArray]
private def bk (b : String) (chapters : List Json) :=
  Json.arr #[n b, n b, n "Published", "ordinary", Json.arr chapters.toArray]
private def pin (b c : String) (d : Digest) := Json.arr #[n b, n c, Json.str d.hex]
private def read (books : List Json) := Manifest.read (Json.arr #["arta-book-manifest-1", Json.arr books.toArray]).compress.toUTF8

private def finished {α : Type} (r : Except AdmissionError α) : Except String α :=
  r.mapError AdmissionError.message

private def importedTemplates : Except String Unit := do
  let nat := Expr.const `Nat []
  let u := Level.succ .zero
  let type ← closedRoot (.forallE `x nat nat .default)
  let idBody ← closedRoot (.lam `x nat (.bvar 0) .default)
  let field : List (ArtaReader.ParamSource 1) := [.field ⟨0, by decide⟩]
  let defn := fun (n : Name) t v => KernelExport.definition ⟨⟨n, [], t⟩, v, .regular 1, .safe, [n]⟩
  let raw (e : ArtaReader.ClosedExpr) : Except String Expr := e.raw.evaluate.mapError toString
  let signature (e : Expr) : Except String ArtaReader.Signature := do
    return {levels := [], type := ← closedRoot e}
  let host := ({} : ArtaReader.Signatures).insert `Nat (← signature (.sort u))
    |>.insert `Lean.Syntax.missing (← signature (.const `Lean.Syntax []))
    |>.insert `Nat.succ (← signature (.forallE `n nat nat .default))
  let base : ShapingBase := {
    chapter := ⟨`Book, `Later⟩, namespaceRoot := `Book, publishedSource := `Published,
    host, visible := {}, nouns := #[] }
  let imported ← finished (base.withExports #[defn `Book.op (← raw type) (← raw idBody),
    defn `Book.row._template (← raw type) (← raw idBody)])
  let lookup := fun (b : ShapingBase) n => ArtaReader.signatureAt b.host n []
  discard <| templateOfHead imported.host `Book.op type field
  let template := ← lookup imported `Book.row._template
  discard <| templateOfBody template imported.host `Book.row type idBody field
  -- Each parameter loop ends with its telescope (the census rows for ofHead and ofBody): a notation
  -- with more parameters than its head's type has binders, and a body that abstracts fewer than its type.
  let outrun : List (ArtaReader.ParamSource 1) := [.field ⟨0, by decide⟩, .infer]
  unless templateOfHead imported.host `Book.op type outrun
      matches .error "template has fewer parameters than its notation" do
    throw "the parameter loop did not stop where the head's telescope ends"
  let pairType ← closedRoot (.forallE `x nat (.forallE `y nat nat .default) .default)
  let shortBody ← closedRoot (.lam `x nat (.const `Nat.succ []) .default)
  let short ← finished (imported.withExport (defn `Book.short._template (← raw pairType) (← raw shortBody)))
  let pair : List (ArtaReader.ParamSource 2) := [.field ⟨0, by decide⟩, .field ⟨1, by decide⟩]
  unless templateOfBody (← lookup short `Book.short._template) short.host `Book.short pairType shortBody
      pair matches .error "the template does not abstract every parameter" do
    throw "the body loop did not stop where a body that abstracts one of two parameters runs out"
  let other ← closedRoot (.lam `x nat (.app (.const `Nat.succ []) (.bvar 0)) .default)
  let stale := templateOfBody {template with templateBody := some other}
    imported.host `Book.row type other field
  unless stale matches .error "checked template differs from the current signature: Book.row._template" do
    throw "a different definition of the same name authorized the imported template"
  for (marker, defaultValue) in [(`autoParam, Expr.const `Lean.Syntax.missing []), (`optParam, .lit (.natVal 0))] do
    let alias := defn `Book.domain (.sort u) (mkApp2 (.const marker [u]) nat defaultValue)
    let markedType ← closedRoot (.forallE `x (.const `Book.domain []) nat .default)
    let op := defn `Book.marked (← raw markedType) (← raw idBody)
    let wrapped ← closedRoot (.lam `x nat (.app (.const `Book.marked []) (.bvar 0)) .default)
    -- The reference precedes its declaration in the import block. A later
    -- template sees the completed import through a reference in its value.
    let earlier ← finished (imported.withExports #[op, alias])
    let later ← finished (earlier.withExport (defn `Book.wrapper._template (← raw type) (← raw wrapped)))
    let head := templateOfHead earlier.host `Book.marked markedType field
    let body := templateOfBody (← lookup later `Book.wrapper._template) later.host `Book.wrapper type wrapped field
    unless head matches .error "forbidden autoParam or optParam in the type of Book.marked" do
      throw s!"{marker} did not reach the imported head's type"
    unless body matches .error "forbidden autoParam or optParam in the value of Book.wrapper._template" do
      throw s!"{marker} did not reach the imported template's value"
    refuse (imported.withExport op) "declaration reference absent from the signature prefix: Book.domain"

private def shapeFor (base : ChapterShape) (b c : String) (edges : Array ImportPin) :
    Except String ChapterShape := do
  let root := Name.mkSimple b
  let id := Name.str root c
  let t := (← base.select none).type
  let d : DeclarationReading := {
    record := .theoremHeader ⟨id, [], t⟩ [id]
    kind := .theoremHeading, parameterCount := 0
    origin := .written ⟨0, base.source.text.utf8ByteSize - 1⟩ }
  finished <| ChapterShape.ofReadings ⟨root, Name.mkSimple c⟩ root `Published .ordinary base.source edges
    #[⟨0, root, #[], #[], #[]⟩] #[d]

private def freshSourceChecks : Except String Unit := do
  let source (owner chapter : Name) (imports : String := "") (body : String := "") : ChapterSource :=
    ⟨⟨owner, chapter⟩, (imports ++ s!"namespace {owner}\ncompass_book source Published\n" ++ body ++
      s!"end {owner}\n").toUTF8⟩
  let entry (c : ChapterSource) (edges : List Json := []) :=
    item c.id.chapter.toString (Digest.ofBytes c.bytes) edges
  let graphFor (books : List Json) := do finished ((← read books).graph `Book)
  let checkedPin (c : ChapterSource) (imports : Array ImportPin) : Except String ImportPin := do
    let base : ShapingBase := {
      chapter := c.id, namespaceRoot := c.id.book, publishedSource := `Published,
      host := {}, visible := {}, nouns := #[], imports := imports.map fun p => (p.id.chapter, p) }
    let snapshot ← SourceSnapshot.freeze c.bytes (Digest.ofBytes c.bytes)
    let iface ← finished <| ChapterInterface.extract (← finished (shapeChapter base snapshot))
    return ⟨c.id, iface.hash⟩
  let edge (p : ImportPin) := pin p.id.book.toString p.id.chapter.toString p.interfaceHash
  let common := source `Lib `Lib.Foundation
  let shared ← checkedPin common #[]
  let moduleName := Json.arr #[Json.str "Lib", Json.str "Foundation"]
  let lib := bk "Lib" [Json.arr #[moduleName, Json.str (Digest.ofBytes common.bytes).hex, Json.arr #[]]]
  let commonPin := Json.arr #[n "Lib", moduleName, Json.str shared.interfaceHash.hex]
  let left := source `Book `Left "import Lib.Foundation\n"
  let right := source `Book `Right "import Lib.Foundation\n"
  let spare := source `Book `Unused
  let top := source `Book `Top "import Right\nimport Left\n"
  let parents := [edge (← checkedPin left #[shared]), edge (← checkedPin right #[shared])]
  let graph ← graphFor [bk "Book" [entry left [commonPin], entry right [commonPin],
    entry spare, entry top parents], lib]
  let inputs := #[top, spare, right, common, left]
  let fresh ← finished (graph.freshInterfaces {} {} #[] inputs)
  unless fresh.chapters.size == inputs.size && inputs.all (fun s =>
      fresh.chapters.any (fun c => c.shape.id == s.id && c.shape.source.bytes == s.bytes)) do
    throw "fresh reading lost or duplicated a chapter in the import diamond"
  for missing in [spare, common] do
    unless graph.freshInterfaces {} {} #[] (inputs.filter (·.id != missing.id))
        matches .error (.unavailable _) do throw "missing source received a fresh reading"
  unless graph.freshInterfaces {} {} #[] (inputs.push common)
      matches .error (.unavailable _) do throw "ambiguous source received a fresh reading"
  refuse (graph.freshInterfaces {} {} #[] (inputs.set! 0 {top with bytes := top.bytes.push 32})) "SHA-256"

  let short := source `Book `Left "import Foundation\n"
  let badImport ← graphFor [bk "Book" [entry short [commonPin]], lib]
  refuse (badImport.freshInterfaces {} {} #[] #[short, common]) "pinned import: Foundation"

  -- A cached reading can describe this digest. Reading the registered bytes must fail.
  let broken := {spare with bytes := spare.bytes ++ "/-".toUTF8}
  let badGraph ← graphFor [bk "Book" [entry broken]]
  let frozen ← SourceSnapshot.freeze broken.bytes (Digest.ofBytes broken.bytes)
  let cached ← finished <| ChapterShape.ofReadings broken.id `Book `Published .ordinary frozen #[]
    #[⟨0, `Book, #[], #[], #[]⟩] #[]
  discard <| finished (badGraph.checkInterfaces #[cached])
  refuse (badGraph.freshInterfaces {} {} #[] #[broken]) "unterminated block comment"

  -- A name owned by another manifest book cannot enter through the host signature table.
  let borrower := source `Book `Borrower "" "Throughout, let X be a registered type.\n"
  let one ← graphFor [bk "Book" [entry borrower], bk "Hidden" []]
  let type ← closedRoot (.sort (.succ .zero))
  let signature : ArtaReader.Signature := {levels := [], type}
  let witnessType ← closedRoot (.const `Host.T [])
  let witness : ArtaReader.Signature := {levels := [], type := witnessType}
  let host : ArtaReader.Signatures := ({} : ArtaReader.Signatures).insert `Hidden.T signature
    |>.insert `Host.T signature |>.insert `Host.x witness
  let visible := Std.HashSet.ofList [`Hidden.T, `Host.T]
  let readNoun := fun t => one.freshInterfaces host visible #[.ofType "a registered type" t] #[borrower]
  discard <| finished (readNoun `Host.T)
  refuse (readNoun `Host.x) "expected a type"
  refuse (readNoun `Hidden.T) "absent from inert export: Hidden.T"

  -- The same earlier header is available through a transitive import and absent from a sibling.
  let eqType := Expr.forallE `α (.sort (.param `u))
    (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit
  let primitives := ({} : ArtaReader.Signatures).insert `Nat signature
    |>.insert `Eq {levels := [`u], type := ← closedRoot eqType}
  let owner := source `Book `Owner "" "Theorem origin\n  Let n : ℕ.\n  Then n = n.\n"
  let isolated ← graphFor [bk "Book" [entry owner]]
  let checked ← finished (isolated.freshInterfaces primitives {} #[] #[owner])
  let incompleteRow ← ShapingRows.read r#"[{"owner":["Book","row"]}]"#
  unless isolated.freshInterfaces primitives {} #[] #[owner] incompleteRow
      matches .error (.unavailable "bookRows[0]: unexpected notation declaration fields") do
    throw "an incomplete supplied notation row gave a verdict on the chapter"
  let #[original] := checked.chapters | throw "expected the one freshly read owner"
  let ownerPin : ImportPin := ⟨owner.id, original.hash⟩
  let bridge := source `Book `Bridge "import Owner\n"
  let viaBridge := edge (← checkedPin bridge #[ownerPin])
  let entries := [entry owner, entry bridge [edge ownerPin]]
  let noun := NounRule.ofType "the cited result" `Book.origin
  for (edges, imports, reason) in [
      ([viaBridge], "import Bridge\n", "expected a type"),
      ([], "", "absent from inert export: Book.origin")] do
    let use := source `Book `Use imports "Throughout, let X be the cited result.\n"
    let registry ← graphFor [bk "Book" (entries ++ [entry use edges])]
    refuse (registry.freshInterfaces primitives {} #[noun] #[owner, bridge, use]) reason

private def definitionHash (base : ChapterShape) (value : Nat) (hint : ReducibilityHints)
    (bi : BinderInfo := .default) : Except String Digest := do
  let owner := `Pilot.shift
  let nat := Expr.const `Nat []
  let cv : ConstantVal := ⟨owner, [], .forallE `n nat nat bi⟩
  let record : DefinitionVal := ⟨cv, .lam `n nat (.lit (.natVal value)) bi, hint, .safe, [owner]⟩
  let d : DeclarationReading := {
    record := .definition record, kind := .definition, parameterCount := 1
    origin := .written ⟨0, base.source.bytes.size⟩ }
  let s ← finished <| ChapterShape.ofReadings base.id base.namespaceRoot base.publishedSource base.bookKind
    base.source base.imports base.scopes #[d]
  return (← finished (ChapterInterface.extract s)).hash

private def checks : Except String Unit := do
  let base ← ChapterShape.fixture
  let reference ← definitionHash base 0 (.regular 1)
  unless (← definitionHash base 0 (.regular 99)) == reference do throw "height entered the interface"
  if (← definitionHash base 0 .opaque) == reference then throw "hint kind disappeared"
  if (← definitionHash base 1 (.regular 1)) == reference then throw "unused definition value disappeared"
  if (← definitionHash base 0 (.regular 1) .implicit) == reference then throw "binder convention disappeared"
  let h := base.source.sha256
  let dep ← shapeFor base "Lib" "Foundation" #[]
  let dh := (← finished (ChapterInterface.extract dep)).hash
  let id := fun b c => (⟨Name.mkSimple b,Name.mkSimple c⟩ : ChapterId)
  let left ← shapeFor base "Book" "Left" #[⟨dep.id,dh⟩]
  let right ← shapeFor base "Book" "Right" #[⟨dep.id,dh⟩]
  let lh := (← finished (ChapterInterface.extract left)).hash
  let rh := (← finished (ChapterInterface.extract right)).hash
  let top ← shapeFor base "Book" "Top" #[⟨left.id,lh⟩,⟨right.id,rh⟩]
  let unused ← shapeFor base "Book" "Unused" #[]
  let reverseTop ← shapeFor base "Book" "Top" #[⟨right.id,rh⟩,⟨left.id,lh⟩]
  unless (← finished (ChapterInterface.extract top)).hash == (← finished (ChapterInterface.extract reverseTop)).hash do
    throw "direct import order changed the interface hash"
  let libBook := bk "Lib" [item "Foundation" h]
  let book := fun other => bk "Book" [item "Left" h [pin "Lib" "Foundation" dh],
    item "Right" h [pin "Lib" "Foundation" other], item "Top" h [pin "Book" "Right" rh, pin "Book" "Left" lh],
    item "Unused" h]
  let m ← read [book dh, libBook]
  let graph ← finished (m.graph `Book)
  let supplied := #[unused, right, top, dep, left]
  let bound ← finished (graph.checkInterfaces supplied)
  unless bound.chapters.size == 5 && bound.chapters[0]?.any (fun i => i.shape.id == dep.id) do
    throw "diamond or disconnected chapter accounted for incorrectly"
  let untouched ← finished (bound.replaceOwner bound dep.id)
  unless bound.chapters[untouched.oldOwner].shape.id == dep.id do throw "wrong replacement owner"
  let edit := base.source.text ++ "-- a different checked proof\n"
  let editSource ← SourceSnapshot.freeze edit.toUTF8 (Digest.ofBytes edit.toUTF8)
  let editDep ← finished <| ChapterShape.ofReadings dep.id dep.namespaceRoot dep.publishedSource dep.bookKind
    editSource dep.imports dep.scopes (dep.declarations.map (·.toDeclarationReading))
  let editedLib := bk "Lib" [item "Foundation" editSource.sha256]
  let editedGraph ← finished ((← read [book dh, editedLib]).graph `Book)
  let revised ← finished (editedGraph.checkInterfaces #[unused,right,top,editDep,left])
  discard <| finished (bound.replaceOwner revised dep.id)
  refuse (bound.replaceOwner revised left.id) "changes a second chapter"
  let old ← dep.select none
  let changed := {old.toDeclarationReading with record := .theoremHeader ⟨old.name, [], .const `True []⟩ [old.name]}
  let badDep ← finished <| ChapterShape.ofReadings dep.id dep.namespaceRoot dep.publishedSource dep.bookKind
    editSource dep.imports dep.scopes #[changed]
  let only ← finished ((← read [editedLib]).graph `Lib)
  let beforeOnly ← finished ((← read [libBook]).graph `Lib)
  let a ← finished (beforeOnly.checkInterfaces #[dep])
  let b ← finished (only.checkInterfaces #[badDep])
  refuse (a.replaceOwner b dep.id) "changes the interface"
  let listed := bound.chapters.toList.flatMap (fun ch => ch.shape.declarations.toList.map (·.name))
  let #[d0,d1,d2,d3,d4] := listed.toArray | throw "fixture must contain five actual exports"
  let links : Vector (SelectedSite 6) 6 := #v[.declaration d0 false #[], .declaration d1 false #[],
    .declaration d2 false #[], .declaration d3 false #[], .declaration d4 false #[],
    .hole (.obligation `Published `Lib.unusedDomain) #[] none]
  let trace ← finished (DependencyReport.trace links)
  let pending ← finished (bound.requirements trace)
  unless pending.internal == [5] do throw "an uncalled published domain did not affect completeness"
  let ordinary := (⟨`Book,`Published,.ordinary⟩ : RequestedBook)
  let ordinaryRows ← finished (checkSubject bound trace ordinary)
  unless ordinaryRows.completeness matches .incomplete _ do throw "ordinary book lost its in-book domain hole"
  unless ordinaryRows.byDeclaration.size == 4 do throw "subject report omitted a declaration or borrowed an imported one"
  refuse (checkSubject bound trace {ordinary with publishedSource := `Wrong}) "published source"
  refuse (checkSubject bound trace {ordinary with kind := .statementBook}) "not designated"
  let statementJson := Json.arr #[n "Book", n "Book", n "Published", "statement",Json.arr #[item "Unused" h]]
  let statementGraph ← finished ((← read [statementJson]).graph `Book)
  let statementShape ← finished <| ChapterShape.ofReadings unused.id unused.namespaceRoot unused.publishedSource .statementBook
    base.source unused.imports unused.scopes (unused.declarations.map (·.toDeclarationReading))
  let statements ← finished (statementGraph.checkInterfaces #[statementShape])
  let withHoles ← finished (DependencyReport.trace #v[.declaration `Book.Unused false #[1],
    .hole (.obligation `Published `Book.Unused._domain_1) #[] none])
  let ordinaryOnStatements ← finished (checkSubject statements withHoles ordinary)
  unless ordinaryOnStatements.completeness matches .incomplete _ do throw "manifest flag bypassed the request"
  let explicit ← finished (checkSubject statements withHoles {ordinary with kind := .statementBook})
  unless explicit.completeness matches .statementBook _ do throw "lost the explicit statement-book designation"
  unless explicit.requirements.internal == [1] && explicit.byDeclaration.toList.map (·.2.residuals) == [[1]] do
    throw "statement-book request lost the hole or its affected theorem"
  let externalOnly ← finished (DependencyReport.trace #v[.declaration `Book.Unused false #[1],
    .hole (.obligation `External `Elsewhere.t) #[] none])
  let relative ← finished (checkSubject statements externalOnly ordinary)
  unless relative.completeness matches .complete _ do throw "external assumption made the ordinary book incomplete"
  unless relative.requirements.external == [1] do throw "external premise was lost"
  refuse (checkSubject bound trace {ordinary with book := `Other}) "requested book"
  let misreported ← finished (DependencyReport.trace (links.set 0 (.declaration d0 true #[])))
  unless (checkSubject bound misreported ordinary) matches .error (.unavailable _) do
    throw "link inventory overrode the source conjecture status"
  let missingLink ← finished (DependencyReport.trace (links.set 4 (.declaration d0 false #[])))
  unless (bound.requirements missingLink) matches .error (.unavailable _) do throw "missing original site had a report"
  let bad := (← read [book h, libBook]).graph `Book
  refuse bad "paths disagree"
  let unsupported := (← read [book dh]).graph `Book
  unless unsupported matches .error (.unavailable _) do throw "missing unused dependency was treated as available"
  let cycle ← read [bk "One" [item "A" h [pin "Two" "B" h]], bk "Two" [item "B" h [pin "One" "A" h]]]
  refuse (cycle.graph `One) "cycle"
  let stale ← finished ((← read [bk "Book" [item "Left" h [pin "Lib" "Foundation" h]],libBook]).graph `Book)
  let staleLeft ← shapeFor base "Book" "Left" #[⟨id "Lib" "Foundation",h⟩]
  refuse (stale.checkInterfaces #[dep,staleLeft]) "source-derived import interface differs"
  unless (read [bk "B" [item "X" h [pin "B" "Y" h],item "Y" h]]).isOk == false do
    throw "accepted forward import"
  -- The same book twice also overlaps its own namespace root, which the next guard refuses. Only the
  -- exact refusal shows that the duplicate-identity guard is there.
  match read [libBook,libBook] with
  | .error "duplicate book identity" => pure ()
  | .error why => throw s!"duplicate book refused for another reason: {why}"
  | .ok _ => throw "duplicate book was admitted"
  let secondOwner := bk "Book" [item "Foundation" h, item "Main" h [pin "Lib" "Foundation" dh]]
  for owners in [[libBook, secondOwner], [secondOwner, libBook]] do
    match read owners with
    | .error why => unless why.contains "chapter module" do throw why
    | .ok _ => throw "two books own the same importable chapter module"
  let nested := Json.arr #[n "Nested", Json.arr #[Json.str "Lib", Json.str "Inside"], n "Published",
    "ordinary", Json.arr #[]]
  if (read [libBook,nested]).isOk then throw "overlapping namespace roots were admitted"
  let sourceChanged ← finished ((← read [bk "Lib" [item "Foundation" dh]]).graph `Lib)
  refuse (sourceChanged.checkInterfaces #[dep]) "differs from its manifest"
  unless (graph.checkInterfaces #[right,top,dep,left]) matches .error (.unavailable _) do
    throw "accepted an absent disconnected chapter"

/-- A chapter's records decode through the reader's one decoder, within the depth cap and the
allowance `formulaReading` gives each `withExport` call, `Search.defaultFuel` = 1,048,576 steps: a
heading type of 1,023 binders reads and one of 1,024 gets no verdict, as does a type of 2,097,151
occurrences shared by 20 doubling applications. -/
private def recordAllowance : Except String Unit := do
  let base : ShapingBase := {
    chapter := ⟨`Book, `Later⟩, namespaceRoot := `Book, publishedSource := `Published,
    host := {}, visible := {}, nouns := #[] }
  let heading (type : Expr) := base.withExport (.theoremHeader ⟨`Book.claim, [], type⟩ [`Book.claim])
  let spine (n : Nat) := (List.range n).foldl (init := Expr.sort .zero) fun body _ =>
    .forallE `x (.sort .zero) body .default
  let wide (k : Nat) := (List.range k).foldl (init := Expr.sort .zero) fun e _ => .app e e
  let noVerdict : Except AdmissionError ShapingBase → Bool
    | .error (.unavailable why) => why == ArtaReader.Search.exhaustedReason
    | _ => false
  unless heading (spine 1023) matches .ok _ do throw "a heading type of 1,023 binders did not read"
  unless noVerdict (heading (spine 1024)) do throw "a heading type of 1,024 binders decoded past the depth cap"
  unless noVerdict (heading (wide 20)) do throw "a heading type of 2,097,151 occurrences decoded past its allowance"

def main : IO Unit := do
  IO.ofExcept checks
  IO.ofExcept freshSourceChecks
  IO.ofExcept recordAllowance
  IO.println "A chapter's heading types decode within the depth cap and their allowance."
  IO.ofExcept importedTemplates
  IO.println "Imported notation heads and bodies passed. Both parameter markers were refused through types and values."
  IO.println "Manifest controls passed for fresh sources, import scope, ownership, replacement and requested book completeness."
