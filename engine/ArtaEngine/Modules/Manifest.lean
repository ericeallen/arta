module
public import Lean.Data.Json.Parser
public import ArtaEngine.Modules.Interface

public section
/-! An inert book manifest and its pinned import graph. The graph admits every chapter
of the requested book, including disconnected chapters and imports unused by its proofs. -/
namespace ArtaEngine.Modules
open Lean

structure ChapterEntry where
  id : ChapterId
  sourceHash : Digest
  imports : Array ImportPin

structure BookEntry where
  key : Name
  namespaceRoot : Name
  publishedSource : Name
  kind : BookKind
  chapters : Array ChapterEntry

structure Manifest where
  private mk ::
  sha256 : Digest
  books : Array BookEntry

private def named (j : Json) : Except String Name := do
  let parts ← j.getArr?
  if parts.isEmpty then throw "missing structured name"
  parts.foldlM (init := .anonymous) fun n p => do
    match p with
    | .str s => if s.isEmpty then throw "empty name component" else return Name.str n s
    | _ => return Name.num n (← p.getNat?)

private def readPin (j : Json) : Except String ImportPin := do
  let #[book, chapter, digest] ← j.getArr? | throw "expected a qualified import and its hash"
  return ⟨⟨← named book, ← named chapter⟩, ← Digest.parse (← digest.getStr?)⟩

private def readBook (j : Json) : Except String BookEntry := do
  let #[book, root, published, kind, chapterRows] ← j.getArr?
    | throw "expected book identity, namespace, published source, book kind and chapters"
  let key ← named book
  let bookKind ← match ← kind.getStr? with
    | "ordinary" => pure BookKind.ordinary
    | "statement" => pure BookKind.statementBook
    | _ => throw "unknown book kind"
  let mut chapters := #[]
  let mut prior : NameSet := {}
  for row in ← chapterRows.getArr? do
    let #[chapter, digest, edges] ← row.getArr? | throw "invalid manifest chapter"
    let c ← named chapter
    let imports ← (← edges.getArr?).mapM readPin
    let ids := imports.toList.map (·.id)
    unless ids.eraseDups == ids do throw "duplicate direct import"
    for pin in imports do
      if pin.id.book == key && !prior.contains pin.id.chapter then
        throw "import of a chapter that does not precede this one in its book"
    chapters := chapters.push ⟨⟨key,c⟩, ← Digest.parse (← digest.getStr?), imports⟩
    prior := prior.insert c
  return ⟨key, ← named root, ← named published, bookKind, chapters⟩

/-- Validate the original bytes and the ownership declarations before graph traversal. -/
def Manifest.read (bytes : ByteArray) : Except String Manifest := do
  let some s := String.fromUTF8? bytes | throw "manifest is not UTF-8"
  let #[.str "arta-book-manifest-1", entries] ← (← Json.parse s).getArr? | throw "unknown manifest format"
  let books ← (← entries.getArr?).mapM readBook
  let mut seen : Array BookEntry := #[]
  let mut modules : NameSet := {}
  for b in books do
    if seen.any (·.key == b.key) then throw "duplicate book identity"
    if seen.any (fun other => other.namespaceRoot.isPrefixOf b.namespaceRoot ||
        b.namespaceRoot.isPrefixOf other.namespaceRoot) then throw "overlapping owner of a namespace root"
    for chapter in b.chapters do
      let n := chapter.id.chapter
      if modules.contains n then throw s!"duplicate chapter module: {n}"
      modules := modules.insert n
    seen := seen.push b
  return ⟨Digest.ofBytes bytes, books⟩

private def Manifest.entry (m : Manifest) (id : ChapterId) : Except AdmissionError (BookEntry × ChapterEntry) := do
  let some b := m.books.find? (·.key == id.book) | throw (.unavailable s!"missing book {id.book}")
  let some c := b.chapters.find? (·.id == id) | throw (.unavailable s!"missing chapter {id.book}.{id.chapter}")
  return (b,c)

/-- Dependency order and direct pins are kept as indices into the already established prefix. -/
structure ImportEdge (before : Nat) where
  owner : Fin before
  hash : Digest

structure PlacedChapter (before : Nat) where
  book : BookEntry
  entry : ChapterEntry
  edges : Array (ImportEdge before)

inductive ChapterOrder : Nat → Type where
  | empty : ChapterOrder 0
  | append {n : Nat} (previous : ChapterOrder n) (chapter : PlacedChapter n) : ChapterOrder (n+1)

structure BookGraph where
  private mk ::
  manifest : Manifest
  subject : BookEntry
  size : Nat
  order : ChapterOrder size

private structure Visit where
  ids : Array ChapterId := #[]
  pins : Array (ChapterId × Digest) := #[]
  order : ChapterOrder ids.size

private def visit (m : Manifest) : Nat → List ChapterId → ChapterId → Visit → Except AdmissionError Visit
  | 0, _, _, _ => throw (.refused "cycle in chapter imports")
  | fuel+1, path, id, st => do
    if st.ids.contains id then return st
    if path.contains id then throw (.refused "cycle in chapter imports")
    let (b,c) ← m.entry id
    let mut st := st
    for pin in c.imports do
      if let some (_, existing) := st.pins.find? (fun p => p.1 == pin.id) then
        unless existing == pin.interfaceHash do throw (.refused "paths disagree about an import pin")
      else st := {st with pins := st.pins.push (pin.id, pin.interfaceHash)}
      st ← visit m fuel (id :: path) pin.id st
    let edges ← c.imports.mapM fun pin => do
      let some i := (Array.finRange st.ids.size).find? (fun i => st.ids[i] == pin.id)
        | throw (.unavailable "missing ordered import")
      return (⟨i, pin.interfaceHash⟩ : ImportEdge st.ids.size)
    return ⟨st.ids.push id, st.pins, by simpa only [Array.size_push] using (ChapterOrder.append st.order ⟨b,c,edges⟩)⟩

def Manifest.graph (m : Manifest) (book : Name) : Except AdmissionError BookGraph := do
  let some b := m.books.find? (·.key == book) | throw (.unavailable s!"missing requested book {book}")
  let fuel := 1 + m.books.foldl (fun n k => n + k.chapters.size) 0
  let st ← b.chapters.foldlM (fun st c => visit m fuel [] c.id st) ⟨#[], #[], .empty⟩
  return ⟨m,b,st.ids.size,st.order⟩

structure CheckedInterfaces where
  private mk ::
  graph : BookGraph
  chapters : Array ChapterInterface

private abbrev ReadChapter := {n : Nat} → PlacedChapter n → Vector ChapterInterface n →
  Except AdmissionError ChapterShape

private def admitOrder (read : ReadChapter) {n : Nat} :
    ChapterOrder n → Except AdmissionError (Vector ChapterInterface n)
  | .empty => return #v[]
  | .append before p => do
    let prev ← admitOrder read before
    for edge in p.edges do
      unless prev[edge.owner].hash == edge.hash do throw (.refused "source-derived import interface differs")
    let s ← read p prev
    unless s.id == p.entry.id && s.source.sha256 == p.entry.sourceHash &&
        s.namespaceRoot == p.book.namespaceRoot &&
        s.publishedSource == p.book.publishedSource && s.bookKind == p.book.kind &&
        s.imports.toList.mergeSort (fun a b => Encoding.chapterBefore a.id b.id) ==
          p.entry.imports.toList.mergeSort (fun a b => Encoding.chapterBefore a.id b.id) do
      throw (.refused "chapter reading differs from its manifest")
    for d in s.declarations do
      if prev.toArray.any (fun other => other.shape.declarations.any (·.name == d.name)) then
        throw (.refused s!"multiple owners of declaration {d.name}")
    let exported ← ChapterInterface.extract s
    return prev.push exported

def BookGraph.checkInterfaces (g : BookGraph) (available : Array ChapterShape) : Except AdmissionError CheckedInterfaces := do
  let chapters ← admitOrder (fun p _ => do
    let #[shape] := available.filter (·.id == p.entry.id)
      | throw (.unavailable s!"expected one reading for {p.entry.id.book}.{p.entry.id.chapter}")
    return shape) g.order
  return ⟨g, chapters.toArray⟩

/-- The command supplies each chapter's immutable input under its manifest identity. -/
structure ChapterSource where
  id : ChapterId
  bytes : ByteArray

/-- Publication can require fresh readings of the complete manifest closure. -/
structure FreshInterfaces extends CheckedInterfaces where
  private mk ::

private def PlacedChapter.imported {n : Nat} (p : PlacedChapter n) (earlier : Vector ChapterInterface n) :
    Array ChapterInterface := Id.run do
  let mut needed := Std.HashSet.ofList (p.edges.toList.map fun edge => earlier[edge.owner].shape.id)
  for i in (List.finRange n).reverse do
    let chapter := earlier[i].shape
    if needed.contains chapter.id then
      for pin in chapter.imports do needed := needed.insert pin.id
  return earlier.toArray.filter (fun ch => needed.contains ch.shape.id)

/-- Start each chapter at the installation and precisely its already checked imports.
The manifest's chapter name is the structured module name written after `import`.
A source, including an unused import, is frozen against its own pin before it is read. -/
def BookGraph.freshInterfaces (g : BookGraph) (host : ArtaReader.Signatures)
    (visible : Std.HashSet Name) (nouns : Array NounRule) (sources : Array ChapterSource)
    (installedRows : ShapingRows := .empty) :
    Except AdmissionError FreshInterfaces := do
  let owned := fun (name : Name) => g.manifest.books.any (fun b => b.namespaceRoot.isPrefixOf name)
  let installed := host.filter (fun name _ => !owned name)
  let exposed := visible.filter (fun name => !owned name)
  let chapters ← admitOrder (fun p earlier => do
    let #[input] := sources.filter (·.id == p.entry.id)
      | throw (.unavailable s!"expected one source for {p.entry.id.book}.{p.entry.id.chapter}")
    let snapshot ← (SourceSnapshot.freeze input.bytes p.entry.sourceHash).mapError AdmissionError.refused
    match p.book.kind with
    | .ordinary => pure ()
    | .statementBook => throw (.unavailable "source shaping requires the statement-book obligation inventory")
    let mut base : ShapingBase := {
      chapter := p.entry.id, namespaceRoot := p.book.namespaceRoot, publishedSource := p.book.publishedSource,
      host := installed, visible := exposed, nouns, bookRows := installedRows,
      imports := p.entry.imports.map fun pin => (pin.id.chapter, pin) }
    for chapter in p.imported earlier do
      base ← base.withExports (chapter.shape.declarations.map (·.record))
    shapeChapter base snapshot) g.order
  return ⟨⟨g, chapters.toArray⟩⟩

end ArtaEngine.Modules
