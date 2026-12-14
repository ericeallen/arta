import ArtaEngine.Modules.ChapterShape

open ArtaEngine.Modules

example : ShapingBase → ByteArray → Except AdmissionError ChapterShape := shapeDisplayed

example (base : ShapingBase) (bytes : ByteArray) : shapeDisplayed base bytes = (do
    let source ← (SourceSnapshot.freeze bytes (Digest.ofBytes bytes)).mapError .refused
    shapeChapter base source) := rfl

private def frozen (text : String) : Except String SourceSnapshot :=
  SourceSnapshot.freeze text.toUTF8 (Digest.ofBytes text.toUTF8)

private def checks (s : SourceSnapshot) : Except String Unit := do
  let chapter ← SourceScan.commands s
  let theorems := chapter.filter fun c => c.first.text.startsWith "Theorem "
  let definitions := chapter.filter fun c => c.first.text.startsWith "Definition "
  unless theorems.size == 23 && definitions.size == 5 do throw "incomplete count of Ch6A headings"
  let some p := theorems.find? (fun c => c.first.text.startsWith "Theorem 6.21 ")
    | throw "missing parallelogram heading"
  unless p.body.size == 2 && (← p.span.text s) ==
      "Theorem 6.21 parallelogram (parallelogram equality)\n  Let u, v ∈ V.\n  Then ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 ⋅ (‖u‖ ^ 2 + ‖v‖ ^ 2)." do
    throw "source bytes or end boundary for the real heading differ"
  let sample ← frozen ("-- Theorem hidden\n/- one /- nested -/\nTheorem concealed -/\n" ++
    "Theorem α (a)\r\n  Let «a--b» ∈ ℕ. -- « -- ignored\r\n  Then α = α.\n" ++
    "label \"a /-\nTheorem concealed by a literal\nend of -- literal\"\nTheorem β (b)\n  Then β = β.")
  let parsed ← SourceScan.commands sample
  let #[a, literal, b] := parsed | throw "comment or literal produced an extra command"
  unless a.first.text == "Theorem α (a)" && a.body[0]?.map (·.text) == some "Let «a--b» ∈ ℕ." &&
      literal.body.size == 2 && b.first.text == "Theorem β (b)" &&
      (← b.span.text sample).endsWith "Then β = β." do throw "escaped token or final UTF-8 span differs"
  for comment in ["/- note -/ ", "/- outer /- nested -/\n  -/ "] do
    let text := "Theorem 1.1 a\n  Then 1 = 1.\n" ++ comment ++ "Theorem 1.2 b\n  " ++
      comment ++ "Then 2 = 2.\n" ++ comment ++ "end Book"
    let source ← frozen text
    let #[first, second, ending] ← SourceScan.commands source
      | throw "a leading block comment changed the number of commands"
    unless first.body.size == 1 && second.first.text == "Theorem 1.2 b" &&
        second.body.toList.map (·.text) == ["Then 2 = 2."] && ending.first.text == "end Book" &&
        (← second.span.text source).endsWith "Then 2 = 2." do throw "lost indentation or original range"
  let separated ← SourceScan.commands (← frozen "end/- separator -/Book")
  unless separated[0]?.map (·.first.text) == some "end Book" do throw "comment fused adjacent tokens"
  let #[trailing] ← SourceScan.commands (← frozen "Theorem a /- trailing\n-/  Then 1 = 1.")
    | throw "a trailing comment terminated the heading"
  unless trailing.body.toList.map (·.text) == ["Then 1 = 1."] do throw "lost the indented continuation"
  for (text, why) in [("/- never closed", "unterminated block"), ("label \"missing", "unterminated quoted"),
                    ("  Then orphan.", "precedes the first")] do
    match SourceScan.commands (← frozen text) with
    | .error actual => unless actual.contains why do throw actual
    | .ok _ => throw s!"admitted invalid source: {why}"

/-- FA2-3: shaping screens the whole chapter, refusing a format or bidi control inside a comment at
its byte offset while admitting the identical visible chapter. -/
private def invisibleInComments : Except String Unit := do
  let base : ShapingBase := {chapter := ⟨`FA23, `One⟩, namespaceRoot := `FA23, publishedSource := `FA23Source,
                             host := {}, visible := {}, nouns := #[]}
  let before := "namespace FA23\ncompass_book source FA23Source\n/- a"
  let after := " comment -/\nend FA23\n"
  match shapeDisplayed base (before ++ after).toUTF8 with
  | .ok _ => pure ()
  | .error e => throw s!"FA2-3: refused the clean chapter: {e.message}"
  for (c, why) in [(Char.ofNat 0x200b, "default-ignorable Unicode character"), (Char.ofNat 0x202e, "bidi control")] do
    match shapeDisplayed base (before ++ String.singleton c ++ after).toUTF8 with
    | .error (.refused actual) =>
      unless actual == s!"byte {before.utf8ByteSize}: {why}" do throw s!"FA2-3: {actual}"
    | .error (.unavailable why) => throw s!"FA2-3: no verdict: {why}"
    | .ok _ => throw s!"FA2-3: admitted U+{(String.ofList (Nat.toDigits 16 c.toNat)).toUpper} in a comment"

def main : IO Unit := do
  let raw ← IO.FS.readBinFile "Corpus/Axler/Ch6A.lean"
  IO.ofExcept <| (SourceSnapshot.freeze raw (Digest.ofBytes raw)) >>= checks
  IO.println "Ch6A: 23 theorems and five definitions. Exact UTF-8 bytes, comments, quotes and malformed input checked."
  IO.ofExcept invisibleInComments
  IO.println "PASS FA2-3 refused U+200B and U+202E inside a comment at their bytes; the visible twin passed"
