import ArtaEngine.Core.Source
import ArtaEngine.Modules.Interface
import ArtaReader.Input

/-! An author's text gives one chapter however it was saved (the whitespace rule's source boundary
for byte-order marks and line endings).

A chapter is shaped from the bytes its source holds. Saved with a byte-order mark, with CR LF
line endings, or with both, the chapter's interface is the one its plain form gives, from a file
and from a stream. A second mark, a mark inside the text, and a carriage return that no newline
follows are refused at their byte offset. `Source.load` and `Source.receive` strip the leading
byte-order mark so the chapter scanner never reads it as part of the first keyword. -/
open ArtaEngine.Core ArtaEngine.Modules

private def plain :=
  "namespace Corpus.Axler\ncompass_book source Axler2024\nTheorem t\n  Then 0 = 0.\nend Corpus.Axler\n"

private def chapter (base : ShapingBase) (bytes : ByteArray) : Except AdmissionError ByteArray := do
  Encoding.interface (← shapeDisplayed base bytes)

private def throughSource (base : ShapingBase) :
    Result (Source × Nat) → Except AdmissionError ByteArray
  | .ok (source, _) => chapter base source.bytes
  | .refused why => .error (.refused why.message)
  | .unavailable why => .error (.unavailable (reprStr why))

def main : IO UInt32 := do
  let host ← IO.ofExcept <| ArtaReader.readSignatures (← IO.FS.readBinFile
    "validation/arta-engine/modules/parallelogram/signatures.ndjson")
  let base : ShapingBase := {
    chapter := ⟨`Axler, `Ch6A⟩, namespaceRoot := `Corpus.Axler,
    publishedSource := `Axler2024, host, visible := {}, nouns := #[]}
  let bom := String.singleton (Char.ofNat 0xfeff)
  let marked := bom ++ plain
  let expected ← IO.ofExcept ((chapter base plain.toUTF8).mapError AdmissionError.message)
  let cases : List (String × String × Option String) := [
    ("plain LF", plain, none), ("CRLF", plain.replace "\n" "\r\n", none),
    ("initial-bom", marked, none), ("BOM with CRLF", marked.replace "\n" "\r\n", none),
    ("two initial marks", bom ++ marked, some "byte 3: misplaced byte-order mark"),
    ("interior mark", "n" ++ bom ++ (plain.drop 1).toString, some "byte 1: misplaced byte-order mark"),
    ("bare CR", "n\r" ++ (plain.drop 1).toString, some "byte 1: bare carriage return")]
  let mut failures := 0
  for (label, text, refusal) in cases do
    let bytes := text.toUTF8
    let file ← IO.FS.withTempFile fun handle path => do
      handle.write bytes
      handle.flush
      Source.load path 1000000
    let stream ← Source.drive 1000000 (← Source.receive bytes)
    for (entry, result) in [("Source.load", file), ("Source.receive", stream)] do
      -- source.bytes is the view handed to the reader. Check that view before the chapter runs.
      let leakedMark := match result, refusal with
        | .ok (source, _), none => source.bytes.extract 0 3 == bom.toUTF8
        | _, _ => false
      let (ok, detail) := match throughSource base result, refusal with
        | .ok interface, none => (interface == expected, "read")
        | .ok _, some _ => (false, "read")
        | .error (.refused why), wanted => (wanted.any (why.contains ·), s!"refused ({why})")
        | .error (.unavailable why), _ => (false, s!"no verdict ({why})")
      let passed := ok && !leakedMark
      let boundary := if leakedMark then " (mark still present at reader entry)" else ""
      IO.println s!"{if passed then "PASS" else "FAIL"} {entry} / {label} — {detail}{boundary}"
      unless passed do failures := failures + 1
  return if failures == 0 then 0 else 1
