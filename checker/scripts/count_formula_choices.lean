import Lean
import ArtaCli
import ArtaCli.RenderDocument
import ArtaRender.Document

/-!
# Formula `choiceKind` counter

Counts every `Lean.choiceKind` node inside formulas rendered by `ArtaCli.RenderDocument`
(statements, definitions, structures, carriers, binders, patterns, proof sentences, standing,
conventions, discharges, and comment backtick notation spans), classifies whether each choice
node's branches conflict under `ArtaCli.RenderDocument.choiceBranchesConflict`, and counts
`FormulaNode.rawSource` nodes emitted in the resulting `ArtaRender.Document`.
-/

open Lean Elab Command ArtaRender ArtaCli.RenderDocument

private structure ChoiceRecord where
  start : Nat
  stop : Nat
  inFormula : Bool
  conflicts : Bool
  snippet : String
  altKinds : Array String
  altTags : Array String
  deriving Repr

private def rawSnippet (raw : ByteArray) (lo hi : Nat) : String :=
  if lo < hi && hi ≤ raw.size then
    let s := String.fromUTF8! (raw.extract lo (min hi (lo + 120)))
    s.replace "\n" "\\n"
  else ""

private partial def collectFormulaSpansFromInline (inl : Inline) (out : Array (Nat × Nat × Bool)) :
    Array (Nat × Nat × Bool) :=
  match inl with
  | .formula sp _ _ tree =>
    let isRaw := match tree with | .rawSource _ => true | _ => false
    out.push (sp.start, sp.stop, isRaw)
  | .comment _ _ inner => inner.foldl (init := out) fun acc x => collectFormulaSpansFromInline x acc
  | _ => out

private partial def collectFormulaSpansFromResultPart (part : ResultPart)
    (out : Array (Nat × Nat × Bool)) : Array (Nat × Nat × Bool) :=
  match part with
  | .docComment _ inl | .heading _ _ inl | .headingCitation _ inl | .proofHeader _ _ _ inl
  | .statementClause _ _ _ _ _ inl _ | .comment _ _ inl =>
    inl.foldl (init := out) fun acc x => collectFormulaSpansFromInline x acc
  | .proofStep _ _ _ _ inl _ children =>
    let out := inl.foldl (init := out) fun acc x => collectFormulaSpansFromInline x acc
    children.foldl (init := out) fun acc c => collectFormulaSpansFromResultPart c acc
  | _ => out

private def collectFormulaSpansFromDoc (doc : Document) : Array (Nat × Nat × Bool) := Id.run do
  let mut out : Array (Nat × Nat × Bool) := #[]
  for el in doc.elements do
    match el with
    | .comment _ _ _ _ inl | .moduleDoc _ _ inl | .standing _ _ _ _ inl
    | .convention _ _ _ _ inl | .discharge _ _ _ _ _ _ _ inl =>
      out := inl.foldl (init := out) fun acc x => collectFormulaSpansFromInline x acc
    | .result _ _ _ _ parts =>
      out := parts.foldl (init := out) fun acc p => collectFormulaSpansFromResultPart p acc
    | .otherDecl _ _ _ _ _ _ _ parts =>
      for p in parts do
        match p with
        | .docComment _ inl | .comment _ _ inl =>
          out := inl.foldl (init := out) fun acc x => collectFormulaSpansFromInline x acc
        | _ => pure ()
    | _ => pure ()
  return out

/-- Every comment notation formula in the document: its tree. -/
private partial def commentFormulasOfInline (inl : Inline) (out : Array FormulaNode) : Array FormulaNode :=
  match inl with
  | .formula _ .notationSpan _ tree => out.push tree
  | .comment _ _ inner => inner.foldl (init := out) fun acc x => commentFormulasOfInline x acc
  | _ => out

private partial def commentFormulasOfResultPart (part : ResultPart) (out : Array FormulaNode) :
    Array FormulaNode :=
  match part with
  | .docComment _ inl | .heading _ _ inl | .headingCitation _ inl | .proofHeader _ _ _ inl
  | .statementClause _ _ _ _ _ inl _ | .comment _ _ inl =>
    inl.foldl (init := out) fun acc x => commentFormulasOfInline x acc
  | .proofStep _ _ _ _ inl _ children =>
    let out := inl.foldl (init := out) fun acc x => commentFormulasOfInline x acc
    children.foldl (init := out) fun acc c => commentFormulasOfResultPart c acc
  | _ => out

private def commentFormulasOfDoc (doc : Document) : Array FormulaNode := Id.run do
  let mut out : Array FormulaNode := #[]
  for el in doc.elements do
    match el with
    | .comment _ _ _ _ inl | .moduleDoc _ _ inl | .standing _ _ _ _ inl
    | .convention _ _ _ _ inl | .discharge _ _ _ _ _ _ _ inl =>
      out := inl.foldl (init := out) fun acc x => commentFormulasOfInline x acc
    | .result _ _ _ _ parts =>
      out := parts.foldl (init := out) fun acc p => commentFormulasOfResultPart p acc
    | .otherDecl _ _ _ _ _ _ _ parts =>
      for p in parts do
        match p with
        | .docComment _ inl | .comment _ _ inl =>
          out := inl.foldl (init := out) fun acc x => commentFormulasOfInline x acc
        | _ => pure ()
    | _ => pure ()
  return out

private partial def walkChoices (env : Environment) (raw : ByteArray) (mapPos : Nat → Nat)
    (formulaSpans : Array (Nat × Nat × Bool)) (stx : Syntax)
    (seen : Array (Nat × Nat × Array String)) (out : Array ChoiceRecord) :
    Array (Nat × Nat × Array String) × Array ChoiceRecord :=
  match stx with
  | .node _ kind args =>
    let (seen, out) :=
      if kind == choiceKind then
        let (lo, hi) := match origBounds? stx with
          | some (p, e) => (mapPos p, mapPos e)
          | none => (0, 0)
        let altKinds := args.map (·.getKind.toString)
        let key := (lo, hi, altKinds)
        if lo < hi && !seen.contains key then
          let inFormula := formulaSpans.any fun (fs, fe, _) => fs ≤ lo && hi ≤ fe
          let conflicts := choiceBranchesConflict env args
          let altTags := args.map fun a => reprStr (sensitiveTagOf env a)
          let rec_ : ChoiceRecord := {
            start := lo, stop := hi, inFormula, conflicts,
            snippet := rawSnippet raw lo hi, altKinds, altTags
          }
          (seen.push key, out.push rec_)
        else (seen, out)
      else (seen, out)
    args.foldl (init := (seen, out)) fun (s, o) child =>
      walkChoices env raw mapPos formulaSpans child s o
  | _ => (seen, out)

/-- Exact `(lo, hi, localEnv, fallbackEnv?)` intervals used by `ArtaCli.RenderDocument.buildDocument`
    when lowering comment notation (`parseCommentInline` → `commentFormula?`). -/
private def commentEnvRegions (rawSize : Nat) (header : TSyntax ``Lean.Parser.Module.header)
    (snaps : Array ArtaCli.CommandSnapshot) (finalEnv modEnv : Environment)
    (mapPos : Nat → Nat) : Array (Nat × Nat × Environment × Option Environment) := Id.run do
  let mut regions : Array (Nat × Nat × Environment × Option Environment) := #[]
  let mut cur := 0
  let initialEnv := if h : 0 < snaps.size then snaps[0].postEnv else finalEnv
  let mut headerItems : Array Syntax := #[]
  for arg in header.raw.getArgs do
    if arg.isOfKind nullKind then
      for sub in arg.getArgs do
        if (origBounds? sub).isSome then headerItems := headerItems.push sub
    else if (origBounds? arg).isSome then
      headerItems := headerItems.push arg
  for hItem in headerItems do
    if let some (hLo, hHi) := origBounds? hItem then
      let rLo := mapPos hLo; let rHi := mapPos hHi
      if cur ≤ rLo && rLo < rHi && rHi ≤ rawSize then
        if cur < rLo then
          regions := regions.push (cur, rLo, initialEnv, some modEnv)
        cur := rHi
  let mut lastEnv := initialEnv
  let mut lastNs := Name.anonymous
  for snap in snaps do
    let cmd := snap.cmd
    if Parser.isTerminalCommand cmd then continue
    let some (cLo, cHi) := origBounds? cmd | continue
    let rLo := mapPos cLo; let rHi := mapPos cHi
    if rLo < cur || !(rLo < rHi) || rHi > rawSize then continue
    if cur < rLo then
      let fallback? := if lastNs.isAnonymous then some modEnv else none
      regions := regions.push (cur, rLo, lastEnv, fallback?)
    let (prefixes, inner) := ArtaCli.splitCommandIn cmd
    let cmdFallback? :=
      if prefixes.isEmpty && inner.getKind == ``Lean.Parser.Command.moduleDoc then some modEnv else none
    regions := regions.push (rLo, rHi, snap.innerEnv, cmdFallback?)
    cur := rHi
    lastEnv := snap.postEnv
    lastNs := snap.currNamespace
  if cur < rawSize then
    let fallback? := if lastNs.isAnonymous then some modEnv else none
    regions := regions.push (cur, rawSize, lastEnv, fallback?)
  return regions

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: count_formula_choices.lean FILE"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let path := System.FilePath.mk file
  let setup ← ArtaCli.interpretedFileSetup path
  let snapshot ← ArtaCli.SourceSnapshot.read path
  let sf := snapshot.sourceFile
  let raw := snapshot.rawBytes
  let mapPos := sf.rawOffset
  let snapshotsRef ← IO.mkRef #[]
  ArtaCli.noteOptOuts
  let { header, state, messages, .. } ←
    ArtaCli.elaborateWith path setup (input? := some sf.raw)
      (ArtaCli.processCommands (validate := false)
        (snapshots? := some snapshotsRef)
        (keepElabMessages := false))
  let errors := (messages.toList.filter (·.severity == .error)).length
  let snaps ← snapshotsRef.get
  let optOuts ← ArtaCli.optOutsNoted sf setup.options
  let label := path.fileName.getD path.toString
  let docRes ← buildDocument snapshot setup.module.toString label header snaps optOuts.inText
    state.commandState.env
  let doc ← match docRes with
    | .ok d => pure d
    | .error e =>
      IO.eprintln s!"buildDocument failed for {file}: {e}"
      return 1
  let formulaSpans := collectFormulaSpansFromDoc doc
  let rawSourceCount := (formulaSpans.filter (·.2.2)).size
  let mut seen : Array (Nat × Nat × Array String) := #[]
  let mut records : Array ChoiceRecord := #[]
  for snap in snaps do
    (seen, records) := walkChoices snap.innerEnv raw mapPos formulaSpans snap.cmd seen records
    for (_, rt) in snap.readTexts do
      (seen, records) := walkChoices snap.innerEnv raw mapPos formulaSpans rt seen records
    for rp in snap.recordedPatterns do
      if let .owned _ _ termStx _ := rp.classified then
        let patBase := rp.baseStart + rp.patternStart
        (seen, records) := walkChoices snap.innerEnv raw (fun p => mapPos (patBase + p))
          formulaSpans termStx seen records
    if let some cs := snap.structureCarrier? then
      if let .function _ ty := cs.carrier then
        (seen, records) := walkChoices snap.innerEnv raw mapPos formulaSpans ty.raw seen records
      for (_, _, hStx) in cs.parentHoles do
        (seen, records) := walkChoices snap.innerEnv raw mapPos formulaSpans hStx seen records
  -- Comment notation: walk the exact entries and environment that `commentFormula?`
  -- lowered with for each comment formula's region in `buildDocument`, never the first
  -- reparse whose serialized tree happens to agree.
  let modEnv := buildModuleNotationEnv state.commandState.env snaps
  let envRegions := commentEnvRegions raw.size header snaps state.commandState.env modEnv mapPos
  let mut unmatchedComments := 0
  for tree in commentFormulasOfDoc doc do
    let sp := tree.span
    let wanted := (toJson tree).compress
    let region? := envRegions.find? fun (lo, hi, _, _) => lo ≤ sp.start && sp.stop ≤ hi
    let lowered? : Option (Environment × CommentFormula) :=
      region?.bind fun (_, _, localEnv, fallbackEnv?) =>
        match commentFormula? localEnv none raw sp.start sp.stop with
        | some f => some (localEnv, f)
        | none =>
          fallbackEnv?.bind fun fbEnv =>
            (commentFormula? fbEnv none raw sp.start sp.stop).map fun f => (fbEnv, f)
    match lowered? with
    | some (env, f) =>
      if (toJson f.tree).compress == wanted then
        for (stx, entryMap) in f.entries do
          (seen, records) := walkChoices env raw entryMap formulaSpans stx seen records
      else
        unmatchedComments := unmatchedComments + 1
        IO.eprintln s!"mismatched comment formula at [{sp.start}, {sp.stop})"
    | none =>
      unmatchedComments := unmatchedComments + 1
      IO.eprintln s!"unmatched comment formula at [{sp.start}, {sp.stop})"
  let inFormulaRecs := records.filter (·.inFormula)
  let conflictRecs := inFormulaRecs.filter (·.conflicts)
  let toJsonRec (r : ChoiceRecord) : Json := json% {
    "start": $(r.start),
    "stop": $(r.stop),
    "inFormula": $(r.inFormula),
    "conflicts": $(r.conflicts),
    "snippet": $(r.snippet),
    "altKinds": $(r.altKinds),
    "altTags": $(r.altTags)
  }
  IO.println (json% {
    "file": $(file),
    "errors": $(errors),
    "formulaCount": $(formulaSpans.size),
    "rawSourceFormulaCount": $(rawSourceCount),
    "commentFormulaCount": $((commentFormulasOfDoc doc).size),
    "unmatchedCommentFormulaCount": $(unmatchedComments),
    "totalChoiceCount": $(records.size),
    "inFormulaChoiceCount": $(inFormulaRecs.size),
    "conflictingInFormulaChoiceCount": $(conflictRecs.size),
    "choices": $(records.map toJsonRec)
  }).compress
  return if unmatchedComments == 0 then 0 else 1
