import ArtaRender.Document
import ArtaCli.RenderDocument
import ArtaCore.Input.Parser

/-!
# Render Document Writer Controls

Compile-time and runtime controls for `ArtaRender.Document`, `verifyPartition`,
`ArtaCli.RenderDocument.ofHeadingKind`, `SnippetMap` (LF/CRLF/CRCRLF), `classifySnapshot`,
`ofCommand`, and closed-object JSON round-trip / negative controls.
-/

namespace ArtaCore.Input.RenderDocumentControls

open Lean ArtaRender ArtaCli.RenderDocument

private def requireTrue (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw <| IO.userError s!"RenderDocumentControls failed: {label}"

private def requireOk {α : Type} (label : String) (res : Except String α) : IO α := do
  match res with
  | .ok v => return v
  | .error e => throw <| IO.userError s!"RenderDocumentControls expected ok ({label}), got error: {e}"

private def requireErr {α : Type} (label : String) (res : Except String α) : IO Unit := do
  match res with
  | .ok _ => throw <| IO.userError s!"RenderDocumentControls expected error ({label}), got ok"
  | .error _ => return ()

/-- The worked example of a document, 171 bytes with CRLF line ends. -/
private def workedSource : String :=
  "import ArtaReader\r\nnamespace B\r\narta_book\r\n@[/- ref 9.99 -/ ref 1.23]\r\nTheorem demo\r\n  0 = 0\r\nProof\r\n  Then 0 = 0, as desired\r\n    := h\r\nwhere\r\n  h : 0 = 0 := rfl\r\nend B\r\n"

private def workedSha : String :=
  "a9c20efc7e135fdb2f4357c17661cb757d5a88895f14c7d8989ddf41826c5f8b"

private def workedJsonText : String :=
  "{\"schema\":\"arta-render-doc/1\",\"module\":\"B\",\"namespace\":\"B\",\"sourceLabel\":\"B.lean\",\"sourceBytes\":171,\"sourceSha256\":\"a9c20efc7e135fdb2f4357c17661cb757d5a88895f14c7d8989ddf41826c5f8b\",\"elements\":[{\"kind\":\"headerItem\",\"span\":{\"start\":0,\"end\":17},\"text\":\"import ArtaReader\",\"line\":1},{\"kind\":\"whitespace\",\"span\":{\"start\":17,\"end\":19},\"text\":\"\\r\\n\"},{\"kind\":\"setup\",\"span\":{\"start\":19,\"end\":30},\"text\":\"namespace B\",\"line\":2,\"disclosures\":[]},{\"kind\":\"whitespace\",\"span\":{\"start\":30,\"end\":32},\"text\":\"\\r\\n\"},{\"kind\":\"setup\",\"span\":{\"start\":32,\"end\":41},\"text\":\"arta_book\",\"line\":3,\"disclosures\":[]},{\"kind\":\"whitespace\",\"span\":{\"start\":41,\"end\":43},\"text\":\"\\r\\n\"},{\"kind\":\"result\",\"span\":{\"start\":43,\"end\":162},\"text\":\"@[/- ref 9.99 -/ ref 1.23]\\r\\nTheorem demo\\r\\n  0 = 0\\r\\nProof\\r\\n  Then 0 = 0, as desired\\r\\n    := h\\r\\nwhere\\r\\n  h : 0 = 0 := rfl\",\"metadata\":{\"declKind\":\"theorem\",\"fullName\":\"B.demo\",\"shortName\":\"demo\",\"module\":\"B\",\"ref\":\"1.23\",\"title\":null,\"conventions\":[],\"selectors\":[\"B.demo\",\"demo\",\"1.23\"],\"citedPremise\":null,\"anchor\":\"B-demo\",\"line\":4},\"disclosures\":[],\"parts\":[{\"kind\":\"attributes\",\"span\":{\"start\":43,\"end\":69}},{\"kind\":\"whitespace\",\"span\":{\"start\":69,\"end\":71}},{\"kind\":\"heading\",\"span\":{\"start\":71,\"end\":83},\"lead\":\"Theorem\",\"inline\":[{\"kind\":\"prose\",\"span\":{\"start\":71,\"end\":83}}]},{\"kind\":\"whitespace\",\"span\":{\"start\":83,\"end\":87}},{\"kind\":\"statementClause\",\"span\":{\"start\":87,\"end\":92},\"clauseKind\":\"conclusion\",\"indent\":2,\"label\":null,\"isListItem\":false,\"inline\":[{\"kind\":\"formula\",\"span\":{\"start\":87,\"end\":92},\"role\":\"term\",\"display\":null,\"tree\":{\"kind\":\"node\",\"nodeKind\":\"infix\",\"op\":\"=\",\"prec\":50,\"span\":{\"start\":87,\"end\":92},\"children\":[{\"kind\":\"num\",\"span\":{\"start\":87,\"end\":88}},{\"kind\":\"whitespace\",\"span\":{\"start\":88,\"end\":89}},{\"kind\":\"symbol\",\"span\":{\"start\":89,\"end\":90},\"role\":\"infixRel\",\"prec\":50},{\"kind\":\"whitespace\",\"span\":{\"start\":90,\"end\":91}},{\"kind\":\"num\",\"span\":{\"start\":91,\"end\":92}}]}}],\"justification\":null},{\"kind\":\"whitespace\",\"span\":{\"start\":92,\"end\":94}},{\"kind\":\"proofHeader\",\"span\":{\"start\":94,\"end\":99},\"headerKind\":\"proof\",\"indent\":0,\"inline\":[{\"kind\":\"prose\",\"span\":{\"start\":94,\"end\":99}}]},{\"kind\":\"whitespace\",\"span\":{\"start\":99,\"end\":103}},{\"kind\":\"proofStep\",\"span\":{\"start\":103,\"end\":135},\"indent\":2,\"aligned\":false,\"relation\":null,\"inline\":[{\"kind\":\"prose\",\"span\":{\"start\":103,\"end\":108}},{\"kind\":\"formula\",\"span\":{\"start\":108,\"end\":113},\"role\":\"term\",\"display\":null,\"tree\":{\"kind\":\"node\",\"nodeKind\":\"infix\",\"op\":\"=\",\"prec\":50,\"span\":{\"start\":108,\"end\":113},\"children\":[{\"kind\":\"num\",\"span\":{\"start\":108,\"end\":109}},{\"kind\":\"whitespace\",\"span\":{\"start\":109,\"end\":110}},{\"kind\":\"symbol\",\"span\":{\"start\":110,\"end\":111},\"role\":\"infixRel\",\"prec\":50},{\"kind\":\"whitespace\",\"span\":{\"start\":111,\"end\":112}},{\"kind\":\"num\",\"span\":{\"start\":112,\"end\":113}}]}},{\"kind\":\"prose\",\"span\":{\"start\":113,\"end\":125}},{\"kind\":\"whitespace\",\"span\":{\"start\":125,\"end\":131}}],\"justification\":{\"span\":{\"start\":131,\"end\":135},\"indent\":4,\"isTactic\":false},\"children\":[]},{\"kind\":\"whitespace\",\"span\":{\"start\":135,\"end\":137}},{\"kind\":\"proofSuffix\",\"span\":{\"start\":137,\"end\":162}}]},{\"kind\":\"whitespace\",\"span\":{\"start\":162,\"end\":164},\"text\":\"\\r\\n\"},{\"kind\":\"setup\",\"span\":{\"start\":164,\"end\":169},\"text\":\"end B\",\"line\":12,\"disclosures\":[]},{\"kind\":\"whitespace\",\"span\":{\"start\":169,\"end\":171},\"text\":\"\\r\\n\"}]}"

/-- Locals require exact `none`, decls require non-empty `some`. -/
private def test_empty_local_module : IO Unit := do
  let raw := "By h.".toUTF8
  let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
  let cases : Array (TargetKind × Option String × Bool) := #[
    (.decl, none, false),
    (.decl, some "", false),
    (.decl, some "B", true),
    (.localHyp, none, true),
    (.localHyp, some "", false),
    (.localHyp, some "B", false),
    (.localDisplay, none, true),
    (.localDisplay, some "", false),
    (.localDisplay, some "B", false)
  ]
  for (kind, mod?, expected) in cases do
    let target : ResolvedTarget := { kind, name := "h", module? := mod? }
    requireTrue s!"ResolvedTarget.isValid ({repr kind}, {repr mod?}) == {expected}"
      (target.isValid == expected)
    let doc : Document := {
      module := "Test"
      namespace? := none
      sourceLabel := "Test.lean"
      sourceBytes := raw.size
      sourceSha256 := sha
      elements := #[
        .standing ⟨0, 5⟩ "By h." 1 #[] #[
          .prose ⟨0, 3⟩,
          .citation ⟨3, 4⟩ #[target],
          .prose ⟨4, 5⟩
        ]
      ]
    }
    if expected then
      requireOk s!"verifyPartition accepts ({repr kind}, {repr mod?})"
        (Document.verifyPartition raw sha doc)
    else
      requireErr s!"verifyPartition rejects ({repr kind}, {repr mod?})"
        (Document.verifyPartition raw sha doc)

/-- `notationSpan` requires matching backticks; `pattern` allows unfenced `V / U`. -/
private def test_unfenced_pattern_vs_notationSpan : IO Unit := do
  let raw := "V / U".toUTF8
  let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
  let tree : FormulaNode := .node ⟨0, 5⟩ .infix (some "/") (some 70) #[
    .ident ⟨0, 1⟩ "V" false false,
    .whitespace ⟨1, 2⟩,
    .symbol ⟨2, 3⟩ .infixOp (some 70),
    .whitespace ⟨3, 4⟩,
    .ident ⟨4, 5⟩ "U" false false
  ]
  let mkDoc (role : FormulaRole) : Document := {
    module := "Quot"
    namespace? := none
    sourceLabel := "Quot.lean"
    sourceBytes := raw.size
    sourceSha256 := sha
    elements := #[
      .standing ⟨0, 5⟩ "V / U" 1 #[] #[
        .formula ⟨0, 5⟩ role none tree
      ]
    ]
  }
  requireErr "notationSpan rejects unfenced V / U"
    (Document.verifyPartition raw sha (mkDoc .notationSpan))
  requireOk "pattern accepts unfenced V / U"
    (Document.verifyPartition raw sha (mkDoc .pattern))

/-- `SnippetMap` preserves exact UTF-8 byte range of `α`
under LF, CRLF, and CRCRLF without double-normalization drift. -/
private def test_comment_crcrlf_unit : IO Unit := do
  let cases : Array (String × String × Nat × Nat) := #[
    ("LF", "x +\n α", 5, 7),
    ("CRLF", "x +\r\n α", 6, 8),
    ("CRCRLF", "x +\r\r\n α", 7, 9)
  ]
  for (label, rawInner, expectStart, expectStop) in cases do
    let sm := SnippetMap.ofRaw rawInner
    requireTrue s!"{label}: clean has no CR" (!sm.clean.contains '\r')
    requireTrue s!"{label}: clean equals LF form" (sm.clean == "x +\n α")
    let mappedStart := sm.rawOffset 5
    let mappedStop := sm.rawOffset 7
    requireTrue s!"{label}: start={mappedStart} expected {expectStart}" (mappedStart == expectStart)
    requireTrue s!"{label}: stop={mappedStop} expected {expectStop}" (mappedStop == expectStop)
    let sliced := rawInner.toUTF8.extract mappedStart mappedStop
    requireTrue s!"{label}: extracted bytes equal α" (sliced == "α".toUTF8)

/-- The worked example's round trip, the closed schema, and the faults of a partition. -/
private def test_worked_fixture_and_partition_faults : IO Unit := do
  let raw := workedSource.toUTF8
  requireTrue "worked source is 171 bytes" (raw.size == 171)
  let digest := (ArtaEngine.Modules.Digest.ofBytes raw).hex
  requireTrue s!"worked digest matches ({digest})" (digest == workedSha)
  let j ← requireOk "parse worked JSON" (Json.parse workedJsonText)
  let doc : Document ← requireOk "decode worked Document" (fromJson? j)
  requireOk "verifyPartition on worked fixture" (Document.verifyPartition raw workedSha doc)
  -- Round-trip through ToJson and FromJson
  let encoded := toJson doc
  let doc2 : Document ← requireOk "round-trip FromJson" (fromJson? encoded)
  requireOk "verifyPartition on round-tripped fixture" (Document.verifyPartition raw workedSha doc2)
  -- Closed-object rejection: extra key at top level
  let withExtra := j.setObjVal! "unexpectedKey" (toJson true)
  requireErr "FromJson rejects extra top-level key" (fromJson? (α := Document) withExtra)
  -- Forbidden nested "text" key on FormulaNode / Inline / ResultPart
  let nestedTextJson ← requireOk "parse nested text sample"
    (Json.parse "{\"kind\":\"num\",\"span\":{\"start\":0,\"end\":1},\"text\":\"0\"}")
  requireErr "FromJson rejects nested text on FormulaNode"
    (fromJson? (α := FormulaNode) nestedTextJson)
  -- Partition fault: wrong digest
  let badSha := "0000000000000000000000000000000000000000000000000000000000000000"
  requireErr "verifyPartition rejects wrong sha256"
    (Document.verifyPartition raw badSha doc)
  -- Partition fault: wrong schema
  requireErr "verifyPartition rejects wrong schema"
    (Document.verifyPartition raw workedSha { doc with schema := "arta-render-doc/99" })
  -- Partition fault: gap between elements
  requireErr "verifyPartition rejects gap"
    (Document.verifyPartition raw workedSha { doc with elements := doc.elements.pop })
  -- Partition fault: two overlapping, individually valid sibling elements
  let overlapRaw := "abcde".toUTF8
  let overlapSha := (ArtaEngine.Modules.Digest.ofBytes overlapRaw).hex
  let overlapElemsDoc : Document := {
    module := "Overlap"
    namespace? := none
    sourceLabel := "Overlap.lean"
    sourceBytes := overlapRaw.size
    sourceSha256 := overlapSha
    elements := #[
      .setup ⟨0, 3⟩ "abc" 1 #[],
      .setup ⟨2, 5⟩ "cde" 1 #[]
    ]
  }
  requireErr "verifyPartition rejects overlapping individually valid sibling elements"
    (Document.verifyPartition overlapRaw overlapSha overlapElemsDoc)
  -- Partition fault: two overlapping, individually valid sibling Inlines
  let overlapInlinesDoc : Document := {
    module := "Overlap"
    namespace? := none
    sourceLabel := "Overlap.lean"
    sourceBytes := overlapRaw.size
    sourceSha256 := overlapSha
    elements := #[
      .standing ⟨0, 5⟩ "abcde" 1 #[] #[
        .prose ⟨0, 3⟩,
        .prose ⟨2, 5⟩
      ]
    ]
  }
  requireErr "verifyPartition rejects overlapping individually valid sibling Inlines"
    (Document.verifyPartition overlapRaw overlapSha overlapInlinesDoc)
  -- Partition fault: two overlapping, individually valid FormulaNode children (incl. choice-like identical overlap)
  let overlapFormulaDoc : Document := {
    module := "Overlap"
    namespace? := none
    sourceLabel := "Overlap.lean"
    sourceBytes := overlapRaw.size
    sourceSha256 := overlapSha
    elements := #[
      .standing ⟨0, 5⟩ "abcde" 1 #[] #[
        .formula ⟨0, 5⟩ .term none
          (.node ⟨0, 5⟩ .group none none #[
            .ident ⟨0, 3⟩ "abc" false false,
            .ident ⟨2, 5⟩ "cde" false false
          ])
      ]
    ]
  }
  requireErr "verifyPartition rejects overlapping individually valid FormulaNode children"
    (Document.verifyPartition overlapRaw overlapSha overlapFormulaDoc)
  let dupChoiceRaw := "{p}".toUTF8
  let dupChoiceSha := (ArtaEngine.Modules.Digest.ofBytes dupChoiceRaw).hex
  let dupChoiceDoc : Document := {
    module := "Overlap"
    namespace? := none
    sourceLabel := "Overlap.lean"
    sourceBytes := dupChoiceRaw.size
    sourceSha256 := dupChoiceSha
    elements := #[
      .standing ⟨0, 3⟩ "{p}" 1 #[] #[
        .formula ⟨0, 3⟩ .term none
          (.node ⟨0, 3⟩ .group none none #[
            .symbol ⟨0, 3⟩ .other none,
            .symbol ⟨0, 3⟩ .other none
          ])
      ]
    ]
  }
  requireErr "verifyPartition rejects identical-span overlapping FormulaNode siblings"
    (Document.verifyPartition dupChoiceRaw dupChoiceSha dupChoiceDoc)
  -- Partition fault: two overlapping, individually valid sibling ResultParts
  let overlapPartsDoc : Document := {
    module := "Overlap"
    namespace? := none
    sourceLabel := "Overlap.lean"
    sourceBytes := overlapRaw.size
    sourceSha256 := overlapSha
    elements := #[
      .result ⟨0, 5⟩ "abcde" {
        declKind := .theorem
        fullName := "Overlap.t"
        shortName := "t"
        module := "Overlap"
        ref? := none
        title? := none
        conventions := #[]
        selectors := #["Overlap.t", "t"]
        citedPremise? := none
        anchor := "Overlap-t"
        line := 1
      } #[] #[
        .rawProof ⟨0, 3⟩,
        .rawProof ⟨2, 5⟩
      ]
    ]
  }
  requireErr "verifyPartition rejects overlapping individually valid sibling ResultParts"
    (Document.verifyPartition overlapRaw overlapSha overlapPartsDoc)
  -- `ResultPart.refusedSentence` closed-object JSON round-trip and negative control
  let refusedPart : ResultPart :=
    .refusedSentence ⟨0, 5⟩ 2 "Arta.unreadSentence" "coreUnread" "this sentence does not parse"
  let refusedJson := toJson refusedPart
  match (fromJson? refusedJson : Except String ResultPart) with
  | .ok (.refusedSentence ⟨0, 5⟩ 2 "Arta.unreadSentence" "coreUnread" "this sentence does not parse") =>
    pure ()
  | .ok other => throw <| IO.userError s!"refusedSentence round-trip mismatch: {repr other}"
  | .error e => throw <| IO.userError s!"refusedSentence round-trip failed: {e}"
  let badRefusedDoc : Document := {
    module := "BadRef"
    namespace? := none
    sourceLabel := "BadRef.lean"
    sourceBytes := overlapRaw.size
    sourceSha256 := overlapSha
    elements := #[
      .result ⟨0, 5⟩ "abcde" {
        declKind := .theorem
        fullName := "BadRef.t"
        shortName := "t"
        module := "BadRef"
        ref? := none
        title? := none
        conventions := #[]
        selectors := #["BadRef.t", "t"]
        citedPremise? := none
        anchor := "BadRef-t"
        line := 1
      } #[] #[.refusedSentence ⟨0, 5⟩ 0 "Arta.unreadSentence" "" ""]
    ]
  }
  requireErr "verifyPartition rejects refusedSentence with empty reason/message"
    (Document.verifyPartition overlapRaw overlapSha badRefusedDoc)
  -- Partition fault: splitting multi-byte UTF-8 character α (0xce 0xb1)
  let utf8Raw := "α".toUTF8
  let utf8Sha := (ArtaEngine.Modules.Digest.ofBytes utf8Raw).hex
  let badUtf8Doc : Document := {
    module := "U"
    namespace? := none
    sourceLabel := "U.lean"
    sourceBytes := 2
    sourceSha256 := utf8Sha
    elements := #[
      .standing ⟨0, 2⟩ "α" 1 #[] #[
        .prose ⟨0, 1⟩,
        .prose ⟨1, 2⟩
      ]
    ]
  }
  requireErr "verifyPartition rejects mid-UTF-8 byte split"
    (Document.verifyPartition utf8Raw utf8Sha badUtf8Doc)
  -- Partition fault: disclosure outside element span
  let outOfBoundsNote : OptOutNote := {
    span := ⟨0, 5⟩
    line := 1
    optKind := .setOption
    tag := "opt-out"
    name := "arta.formula.proofs"
    disclosure := "set_option arta.formula.proofs false"
  }
  let badDiscDoc : Document := {
    module := "D"
    namespace? := none
    sourceLabel := "D.lean"
    sourceBytes := 5
    sourceSha256 := (ArtaEngine.Modules.Digest.ofBytes "  end".toUTF8).hex
    elements := #[
      .whitespace ⟨0, 2⟩ "  ",
      .setup ⟨2, 5⟩ "end" 1 #[outOfBoundsNote]
    ]
  }
  requireErr "verifyPartition rejects disclosure outside enclosing element"
    (Document.verifyPartition "  end".toUTF8 badDiscDoc.sourceSha256 badDiscDoc)

/-- Compile-time exhaustive `ofHeadingKind` across all 8 `Arta.Theorems.HeadingKind` constructors. -/
private def test_heading_kind_exhaustive : IO Unit := do
  let pairs : Array (Arta.Theorems.HeadingKind × ResultKind) := #[
    (.theorem, .theorem),
    (.lemma, .lemma),
    (.proposition, .proposition),
    (.corollary, .corollary),
    (.example, .example),
    (.exercise, .exercise),
    (.conjecture, .conjecture),
    (.definition, .definition)
  ]
  for (hk, rk) in pairs do
    requireTrue s!"ofHeadingKind {repr hk} == {repr rk}" (ofHeadingKind hk == rk)

/-- Classifier controls: pure aggregator vs substantive vs malformed header vs empty. -/
private def test_classify_snapshot : IO Unit := do
  let aggSnap := ArtaCli.SourceSnapshot.ofString "import Corpus.Axler.Ch3E\n\n-- note\n"
  match ← classifySnapshot (System.FilePath.mk "Agg.lean") aggSnap with
  | .pureAggregator imps =>
    requireTrue "aggregator imports Ch3E" (imps == #[`Corpus.Axler.Ch3E])
  | .substantive .. => throw <| IO.userError "expected pureAggregator"
  let badSnap := ArtaCli.SourceSnapshot.ofString "import\n"
  match ← classifySnapshot (System.FilePath.mk "Bad.lean") badSnap with
  | .substantive .. => pure ()
  | .pureAggregator .. => throw <| IO.userError "malformed header must not classify as pureAggregator"
  let emptySnap := ArtaCli.SourceSnapshot.ofString ""
  match ← classifySnapshot (System.FilePath.mk "Empty.lean") emptySnap with
  | .substantive .. => pure ()
  | .pureAggregator .. => throw <| IO.userError "empty file must not classify as pureAggregator"
  let straySnap := ArtaCli.SourceSnapshot.ofString "import Corpus.Axler.Ch3E\nstray\n"
  match ← classifySnapshot (System.FilePath.mk "Stray.lean") straySnap with
  | .substantive .. => pure ()
  | .pureAggregator .. => throw <| IO.userError "stray tokens must not classify as pureAggregator"

-- `ArtaCore.Input.Parser.parseProof` already restores raw byte offsets on
-- `ParsedProof.syntaxTree`, so `ofCommand` must accept both LF and CRLF manuscripts (including
-- with a UTF-8 BOM) with exact raw byte spans and no out-of-bounds panic or offset drift.
run_cmd Elab.Command.liftTermElabM do
  let lf := "Theorem ordinary\n  Then (0 : Nat) = 0\nProof\n  Then (0 : Nat) = 0 := rfl\n"
  let crlf := "Theorem ordinary\r\n  Then (0 : Nat) = 0\r\nProof\r\n  Then (0 : Nat) = 0 := rfl\r\n"
  let bomCrlf := "\uFEFF" ++ crlf
  let env ← getEnv
  for (label, src) in [("LF", lf), ("CRLF", crlf), ("BOM+CRLF", bomCrlf)] do
    let parsed ← ArtaCore.Input.Parser.parseProof src
    let raw := src.toUTF8
    let doc ← match ← ofCommand env raw "Manuscript" s!"{label}.arta.lean" parsed.syntaxTree with
      | .ok d => pure d
      | .error e => throwError "{label}: ofCommand failed: {e}"
    let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
    match Document.verifyPartition raw sha doc with
    | .ok () => pure ()
    | .error e => throwError "{label}: verifyPartition failed: {e}"
    let results := doc.elements.filter fun e => match e with | .result .. => true | _ => false
    unless results.size == 1 do
      throwError "{label}: expected 1 result element, got {results.size}"
    let .result span text meta_ _ parts := results[0]! | throwError "unreachable"
    unless meta_.shortName == "ordinary" && meta_.declKind == .theorem do
      throwError "{label}: unexpected metadata {repr meta_}"
    unless raw.extract span.start span.stop == text.toUTF8 do
      throwError "{label}: element text does not match raw bytes"
    let slice (s : ByteSpan) : String := String.fromUTF8! (raw.extract s.start s.stop)
    let headings := parts.filterMap fun p => match p with | .heading s _ _ => some (slice s) | _ => none
    let proofHeaders := parts.filterMap fun p => match p with | .proofHeader s _ _ _ => some (slice s) | _ => none
    let justifications := parts.filterMap fun p =>
      match p with | .proofStep _ _ _ _ _ (some j) _ => some (slice j.span) | _ => none
    unless headings == #["Theorem ordinary"] do
      throwError "{label}: heading slice mismatch: {repr headings}"
    unless proofHeaders == #["Proof"] do
      throwError "{label}: proofHeader slice mismatch: {repr proofHeaders}"
    unless justifications == #[":= rfl"] do
      throwError "{label}: justification slice mismatch: {repr justifications}"

/-- `FormulaNode.rawSource` round-trips cleanly through closed JSON and
    satisfies `verifyPartition` (both direct formula and fenced `notationSpan`). -/
private def test_raw_source_formula_node : IO Unit := do
  let raw := "a ^ b".toUTF8
  let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
  let node : FormulaNode := .rawSource ⟨0, 5⟩
  let j := toJson node
  let decoded ← requireOk "rawSource fromJson" (fromJson? j : Except String FormulaNode)
  requireTrue "rawSource span round-trips" (decoded.span == ⟨0, 5⟩)
  requireErr "rawSource closed object rejects extra field"
    (fromJson? (Json.mkObj [("kind", "rawSource"), ("span", toJson (⟨0, 5⟩ : ByteSpan)), ("extra", 1)]) :
      Except String FormulaNode)
  let doc : Document := {
    module := "RawSrc"
    namespace? := none
    sourceLabel := "RawSrc.lean"
    sourceBytes := raw.size
    sourceSha256 := sha
    elements := #[
      .standing ⟨0, 5⟩ "a ^ b" 1 #[] #[
        .formula ⟨0, 5⟩ .term none node
      ]
    ]
  }
  requireOk "verifyPartition accepts rawSource formula" (Document.verifyPartition raw sha doc)
  -- Fenced notationSpan with rawSource interior
  let rawBt := "`a ^ b`".toUTF8
  let shaBt := (ArtaEngine.Modules.Digest.ofBytes rawBt).hex
  let docBt : Document := {
    module := "RawSrc"
    namespace? := none
    sourceLabel := "RawSrc.lean"
    sourceBytes := rawBt.size
    sourceSha256 := shaBt
    elements := #[
      .standing ⟨0, 7⟩ "`a ^ b`" 1 #[] #[
        .formula ⟨0, 7⟩ .notationSpan none (.rawSource ⟨1, 6⟩)
      ]
    ]
  }
  requireOk "verifyPartition accepts fenced notationSpan rawSource"
    (Document.verifyPartition rawBt shaBt docBt)

/-- The verifier's word on a document of one result, `source`, with these parts. -/
private def verifyResult (source : String) (citedPremise? : Option PremiseKey) (parts : Array ResultPart) :
    Except String Unit :=
  let raw := source.toUTF8
  let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
  Document.verifyPartition raw sha {
    module := "T", namespace? := none, sourceLabel := "T.lean", sourceBytes := raw.size, sourceSha256 := sha
    elements := #[.result ⟨0, raw.size⟩ source {
      declKind := .theorem, fullName := "T.t", shortName := "t", module := "T", ref? := none, title? := none
      conventions := #[], selectors := #["T.t", "t"], citedPremise?, anchor := "T-t", line := 1 } #[] parts] }

/-- A heading's citation is a part of its own. Its codec is closed, and its inlines
    partition its span as a heading's do. -/
private def test_heading_citation : IO Unit := do
  let span (lo hi : Nat) : Json := toJson (⟨lo, hi⟩ : ByteSpan)
  let prose (lo hi : Nat) : Json := Json.mkObj [("kind", "prose"), ("span", span lo hi)]
  let citation (hi : Nat) : Json := Json.mkObj
    [("kind", "headingCitation"), ("span", span 8 27), ("inline", Json.arr #[prose 8 hi])]
  let decode (label : String) (j : Json) : IO ResultPart :=
    requireOk label (fromJson? j : Except String ResultPart)
  let part ← decode "headingCitation fromJson" (citation 27)
  requireTrue "headingCitation round-trips" (toJson part == citation 27)
  requireErr "headingCitation is a closed object"
    (fromJson? ((citation 27).setObjVal! "source" "B") : Except String ResultPart)
  let source := "Lemma a (cited: B, Lemma 2) 0 = 0"
  let heading : Array ResultPart := #[.heading ⟨0, 7⟩ "Lemma" #[.prose ⟨0, 7⟩], .whitespace ⟨7, 8⟩]
  let cited (hi : Nat) : IO (Array ResultPart) := return #[← decode "headingCitation" (citation hi)]
  let claim : Array ResultPart := #[.whitespace ⟨27, 28⟩, .rawProof ⟨28, 33⟩]
  let premise? := some ⟨"B", "Lemma 2"⟩
  requireOk "verifyPartition accepts a heading citation"
    (verifyResult source premise? (heading ++ (← cited 27) ++ claim))
  requireErr "verifyPartition rejects a citation whose inlines stop short"
    (verifyResult source premise? (heading ++ (← cited 26) ++ claim))
  requireErr "verifyPartition rejects a citation where the metadata names no premise"
    (verifyResult source none (heading ++ (← cited 27) ++ claim))
  requireErr "verifyPartition rejects a cited result without its citation"
    (verifyResult source premise? (heading ++ #[.rawProof ⟨8, 27⟩] ++ claim))
  requireErr "verifyPartition rejects a citation that does not follow the heading"
    (verifyResult source premise? (#[.rawProof ⟨0, 7⟩, .whitespace ⟨7, 8⟩] ++ (← cited 27) ++ claim))

/-- The relation of a step is a sign of its own formulas, and only a chain's first claim has one. -/
private def test_chain_relation : IO Unit := do
  let source := "a = b := h"
  let tree : FormulaNode := .node ⟨0, 5⟩ .infix (some "=") (some 50) #[
    .ident ⟨0, 1⟩ "a" false false, .whitespace ⟨1, 2⟩, .symbol ⟨2, 3⟩ .infixRel (some 50),
    .whitespace ⟨3, 4⟩, .ident ⟨4, 5⟩ "b" false false]
  let step (aligned : Bool) (relation? : Option ByteSpan) : Array ResultPart := #[
    .proofStep ⟨0, 10⟩ 0 aligned relation? #[.formula ⟨0, 5⟩ .term none tree, .whitespace ⟨5, 6⟩]
      (some ⟨⟨6, 10⟩, 0, false⟩) #[]]
  requireOk "verifyPartition accepts a chain's first claim with its relation"
    (verifyResult source none (step false (some ⟨2, 3⟩)))
  let faults : List (String × Bool × ByteSpan) := [("on a link", true, ⟨2, 3⟩), ("on an operand", false, ⟨0, 1⟩),
    ("on a blank and a sign", false, ⟨1, 3⟩), ("in the justification", false, ⟨6, 8⟩), ("outside the file", false, ⟨20, 21⟩)]
  for (label, aligned, relation) in faults do
    requireErr s!"verifyPartition rejects a relation {label}" (verifyResult source none (step aligned (some relation)))

/-- A big operator is its sign, a range, one comma and one body, at the level of its sign. -/
private def test_big_operator : IO Unit := do
  let verdict (sign : String) (level? : Option Nat) (tokens : List String) : Except String Unit := do
    let (source, children) := tokens.foldl (init := ("", #[])) fun (source, nodes) token =>
      let span : ByteSpan := ⟨source.utf8ByteSize, (source ++ token).utf8ByteSize⟩
      (source ++ token, nodes.push <| if token == " " then .whitespace span
        else if token.all Char.isAlpha && (bigOperatorPrec? token).isNone then .ident span token false false
        else .symbol span .other none)
    let whole : ByteSpan := ⟨0, source.utf8ByteSize⟩
    let node : FormulaNode := .node whole .bigOperator (some sign) level? children
    let sha := (ArtaEngine.Modules.Digest.ofBytes source.toUTF8).hex
    let document : Document := {
      module := "T", namespace? := none, sourceLabel := "T.lean", sourceBytes := source.utf8ByteSize, sourceSha256 := sha
      elements := #[.standing whole source 1 #[] #[.formula whole .term none node]] }
    Document.verifyPartition source.toUTF8 sha (← fromJson? (toJson document))
  let sum := ["∑", " ", "i", " ", "∈", " ", "S", ",", " ", "f"]
  requireOk "verifyPartition accepts a sum" (verdict "∑" (some 65) sum)
  requireOk "verifyPartition accepts a limit" (verdict "lim" (some 65) ["lim", " ", "n", " ", "→", " ", "∞", ",", " ", "f"])
  let faults : List (String × String × Option Nat × List String) := [
    ("another sign", "∏", some 70, sum), ("another level", "∑", some 70, sum), ("no level", "∑", none, sum),
    ("a sign that is not in the list", "Σ", some 65, ["Σ", " ", "i", ",", " ", "f"]),
    ("no range", "∑", some 65, ["∑", ",", " ", "f"]), ("no comma", "∑", some 65, ["∑", " ", "f", " ", "S"]),
    ("two commas", "∑", some 65, ["∑", " ", "i", ",", " ", "j", ",", " ", "f"]),
    ("two bodies", "∑", some 65, sum ++ [" ", "g"]), ("no body", "∑", some 65, ["∑", " ", "i", ","]),
    ("a word before the sign", "∑", some 65, ["the", " "] ++ sum), ("a blank after the body", "∑", some 65, sum ++ [" "])]
  for (label, sign, level?, tokens) in faults do
    requireErr s!"verifyPartition rejects a big operator with {label}" (verdict sign level? tokens)

/-- Whatever a document calls whitespace is blank: a page shows none of it. -/
private def test_whitespace_is_blank : IO Unit := do
  for (blank, source) in [(true, "a "), (false, "ab")] do
    let raw := source.toUTF8
    let last : ByteSpan := ⟨1, 2⟩
    let node : FormulaNode := .node ⟨0, 2⟩ .group none none #[.ident ⟨0, 1⟩ "a" false false, .whitespace last]
    let sha := (ArtaEngine.Modules.Digest.ofBytes raw).hex
    let document (elements : Array Element) : Document := {
      module := "T", namespace? := none, sourceLabel := "T.lean", sourceBytes := 2, sourceSha256 := sha, elements }
    let verify (elements : Array Element) := Document.verifyPartition raw sha (document elements)
    let standing (inline : Array Inline) := verify #[.standing ⟨0, 2⟩ source 1 #[] inline]
    let places : List (String × Except String Unit) := [
      ("an element", verify #[.setup ⟨0, 1⟩ "a" 1 #[], .whitespace last (source.drop 1).toString]),
      ("a part", verifyResult source none #[.rawProof ⟨0, 1⟩, .whitespace last]),
      ("a part of a declaration", verify #[.otherDecl ⟨0, 2⟩ source 1 "def" "a" none #[] #[.body ⟨0, 1⟩, .whitespace last]]),
      ("an inline", standing #[.prose ⟨0, 1⟩, .whitespace last]),
      ("a formula's node", standing #[.formula ⟨0, 2⟩ .term none node])]
    for (label, verdict) in places do
      if blank then requireOk s!"verifyPartition accepts a blank as {label}" verdict
      else requireErr s!"verifyPartition rejects written text as whitespace, {label}" verdict

#eval show IO Unit from do
  test_empty_local_module
  test_unfenced_pattern_vs_notationSpan
  test_comment_crcrlf_unit
  test_worked_fixture_and_partition_faults
  test_heading_kind_exhaustive
  test_classify_snapshot
  test_raw_source_formula_node
  test_heading_citation
  test_chain_relation
  test_big_operator
  test_whitespace_is_blank
  IO.println "RenderDocumentControls: all checks passed"

end ArtaCore.Input.RenderDocumentControls
