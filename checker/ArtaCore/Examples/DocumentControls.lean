import ArtaRender.Document
import ArtaEngine.Modules.Digest

/-! Read the render document of each published manuscript back from disk, as the formatter will.
The closed decoder accepts it, it partitions exactly the manuscript's bytes, and it holds one
result whose every part was read: none is shown as raw source.

The arguments are the manuscripts and their documents, in pairs. -/
open Lean ArtaRender

/-- The parts that show source the writer did not read as the prose it is. -/
private partial def unreadParts (parts : Array ResultPart) : Array ResultPart :=
  parts.flatMap fun part => match part with
    | .rawProof .. | .refusedSentence .. => #[part]
    | .proofStep _ _ _ _ _ _ children => unreadParts children
    | _ => #[]

private def readBack (manuscript : ByteArray) (written : String) : Except String Unit := do
  let document : Document ← fromJson? (← Json.parse written)
  Document.verifyPartition manuscript (ArtaEngine.Modules.Digest.ofBytes manuscript).hex document
  let results := document.elements.filterMap fun
    | .result _ _ metadata _ parts => some (metadata, parts)
    | _ => none
  let #[(metadata, parts)] := results | throw s!"expected one result, found {results.size}"
  let unread := unreadParts parts
  unless unread.isEmpty do throw s!"{metadata.fullName}: raw source at {repr (unread.map (·.span))}"

def main : List String → IO Unit
  | [] => return
  | manuscript :: document :: others => do
    match readBack (← IO.FS.readBinFile manuscript) (← IO.FS.readFile document) with
    | .ok () => IO.println s!"Read back {document}"
    | .error error => throw <| IO.userError s!"{document}: {error}"
    main others
  | [manuscript] => throw <| IO.userError s!"no document is named for {manuscript}"
