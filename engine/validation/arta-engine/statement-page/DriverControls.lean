import ArtaEngine.Check.Book
import ArtaEngine.Check.Driver
import ArtaReader.Export

open Lean ArtaEngine ArtaEngine.Check ArtaEngine.Modules ArtaEngine.StatementPage
open ArtaEngine.Core (Result)

/-! The command's parsing, its reading of a kernel's answer, the driver's one rule for a
producer's failure (the producer's class is the verdict, and the driver names only the stage),
the records the audit probes must end in, and the bound on stopping the kernel.

Usage: `lean --run DriverControls.lean RECORDS`, where RECORDS receives the probes' records. -/

private def need (ok : Bool) (what : String) : Except String Unit :=
  unless ok do throw what

private def argumentControls : Except String Unit := do
  let args := ["check", "s", "--export", "e"]
  need (arguments args matches .ok _) "a well-formed request was refused"
  -- The preview has no proof text, so `--proof` is refused in every
  -- option position (alone, before `--export`, after `--export`, and without an operand).
  let proofText := "proof text is not supported in this preview; use --export"
  for (bad, reason) in [(["check", "s", "--proof", "p"], proofText),
      (["check", "s", "--proof", "p", "--export", "e"], proofText), (args ++ ["--proof", "p"], proofText),
      (["check", "s", "--proof"], proofText), ([], "usage"), (["check", "s"], "supply --export FILE"),
      (args ++ ["--export", "f"], "argument"), (["check", "s", "--theorem", "", "--export", "e"], "theorem")] do
    match arguments bad with
    | .refused why =>
      need (why.message.contains reason) s!"refused {bad} without {reason.quote}"
      need (!why.message.contains "--proof") s!"refusing {bad} offered --proof"
    | _ => throw s!"accepted the malformed request {bad}"
  match arguments (args ++ ["--theorem", "X.1"]), arguments (args ++ ["--theorem", "X.«1»"]) with
  | .ok a, .ok b =>
    need (a.theoremName == some (.num `X 1) && b.theoremName == some (.str `X "1"))
      "numeric and string components did not select their declared names"
  | _, _ => throw "a qualified theorem name was refused"

/-- Only a kernel's word with that word's own exit is a verdict. -/
private def kernelControls : Except String Unit := do
  need (kernelCompletion 0 "accepted\n" "" matches .ok ()) "a valid acceptance was not accepted"
  need (kernelCompletion 1 "refused\n" "type differs" matches .refused ⟨"type differs"⟩) "a refusal lost its reason"
  need (kernelCompletion 2 "no verdict\n" "timeout" matches .unavailable (.process "timeout"))
    "a kernel without a verdict became a verdict"
  for (code, line) in [(0, "accepted"), (0, "refused\n"), (1, "accepted\n"), (9, "accepted\n"), (0, "accepted\n\n")] do
    need (kernelCompletion code line "" matches .unavailable (.process _)) s!"read an incomplete answer {line.quote}"

/-- A backend whose shaper ends with the given result; nothing after shaping is reached. -/
private def shaper (shape : Snapshot → IO (Except AdmissionError ChapterShape)) : Backend Unit where
  shape := shape
  select := fun _ _ => .unavailable (.engine "not reached")
  designate := fun _ _ => pure (.unavailable (.engine "not reached"))
  exports := fun _ => pure (.unavailable (.engine "not reached"))
  display := fun _ => .unavailable (.engine "not reached")
  readback := fun _ _ => .unavailable (.engine "not reached")
  proofText := fun _ _ => pure (.unavailable (.engine "not reached"))
  assumptions := fun _ => ⟨#[], #[], #[]⟩
  supportingInputs := fun _ => #[]

/-- An exhausted heading is no verdict and a malformed one is refused, both at statement
shaping, whatever the reason's words; an error the shaper raises is no verdict there too. -/
private def shapingControls : IO Unit := IO.FS.withTempDir fun dir => do
  let statement := dir / "statement.arta"
  IO.FS.writeFile statement "Theorem 1.1 identity (identity)\n  Then ∀ P : Prop, P → P.\n"
  let request : Request := ⟨statement, none, .exported (dir / "solution.ndjson"), false⟩
  let cases : List (String × IO (Except AdmissionError ChapterShape) × Verdict) := [
    ("exhausted", pure (.error (.unavailable "refused: the heading exhausted the search allowance")), .noVerdict),
    ("malformed", pure (.error (.refused "unavailable: malformed heading")), .refused),
    ("raised", throw (IO.userError "shaper stopped"), .noVerdict)]
  for (name, shape, verdict) in cases do
    let record ← check (shaper (fun _ => shape)) (dir / "no-kernel") request []
    unless record.verdict == verdict && (record.json.getObjValAs? String "stage").toOption == some "statement shaping" do
      throw (IO.userError s!"{name}: {record.line}")

private def pilotLabels : List Label := [⟨⟨8, 11⟩, .number⟩, ⟨⟨12, 20⟩, .title⟩]

private def blocksOf (shape : ChapterShape) : Except String (List Block) := do
  let target ← shape.select none
  let source ← target.origin.span.text shape.source
  let marked ← (markLabels source pilotLabels).mapError (fun _ => "labels")
  return [⟨.statement, marked.text⟩, ⟨.declaration, marked.text⟩, ⟨.authorLabels, labelMap marked.labels⟩]

/-- A backend over the fixture heading in which every stage the statement owner runs succeeds, so
the kernel, the audit and publication decide. Its page readback passes trivially; what is under
test is the driver. `proofText` reports `audit`, and `target` renames the selected heading. -/
private def fixtureBackend (audit : Audit) (target : Option Name) : Backend ChapterShape where
  shape := fun _ => pure (ChapterShape.fixture.mapError .unavailable)
  select := fun shape name => match shape.select name, target with
    | .ok t, none => .ok t
    | .ok t, some renamed => .ok { t with record := .theoremHeader { t.record.header with name := renamed } [renamed] }
    | .error why, _ => .refused ⟨why⟩
  designate := fun shape _ => pure (.ok shape)
  exports := fun _ => pure (.ok ⟨"[]\n".toUTF8, "challenge\n".toUTF8, none⟩)
  display := fun shape => match blocksOf shape with
    | .ok b => .ok b
    | .error why => .unavailable (.engine why)
  readback := fun shape bytes => match blocksOf shape with
    | .ok b => verify bytes (fun _ => .ok ()) (fun _ => .ok ()) (fun _ => .ok b)
    | .error why => .unavailable (.engine why)
  proofText := fun _ proof => pure (.ok (proof.bytes, audit))
  assumptions := fun _ => ⟨#[], #[], #[]⟩
  supportingInputs := fun _ => #[]

private def executable (file : System.FilePath) (text : String) : IO Unit := do
  IO.FS.writeFile file text
  IO.setAccessRights file { user := { read := true, write := true, execution := true } }

/-- The core controls run before the kernel package is built. Give each stand-in the
real launcher so that it receives the same arguments, environment and signals. -/
private def withKernelDir (test : System.FilePath → IO α) : IO α :=
  IO.FS.withTempDir fun dir => do
    discard <| IO.Process.run {
      cmd := "engine/gate.py"
      args := #["--within", "120", "--", "cc", "-std=c11", "engine/kernel/exec.c",
        "-o", (dir / "arta-exec").toString] }
    test dir

/-- The rules field of a record, as the wire prints it. -/
private def rules (result : String) (reason : Option String) : Json :=
  Json.mkObj [("result", .str result), ("reason", toJson reason)]

/-- One audit probe, run end to end: the audit the backend reports, the
name it gives the selected heading, the proof's kind, and the verdict and fields the record must
have. The exit code is the record's field, which `emit` returns as the command's status. -/
private structure Probe where
  what : String
  audit : Audit
  target : Option Name := none
  written : Bool := true
  /-- Name a statement that does not exist, so that the check stops before it selects a target. -/
  absent : Bool := false
  verdict : Verdict
  expect : List (String × Json)

private def probes : List Probe := [
  { what := "a passing audit", audit := .pass, verdict := .accepted,
    expect := [("exitCode", toJson 0), ("Arta rules", rules "pass" none)] },
  -- An unobserved fact is not a string, so a target with the old sentinel's name is just a name.
  { what := "a target named unavailable", audit := .pass, target := some `unavailable, written := false,
    verdict := .accepted, expect := [("exitCode", toJson 0), ("target", .str "unavailable")] },
  { what := "a check stopped before it selected a target", audit := .pass, absent := true, verdict := .noVerdict,
    expect := [("exitCode", toJson 2), ("stage", .str "statement input"), ("target", .null)] },
  { what := "a failed audit", audit := .fail "rule 7 failed", verdict := .refused,
    expect := [("exitCode", toJson 1), ("stage", .str "proof text"), ("cause", .str "rule 7 failed"),
      ("kernel", .str "accepted"), ("achievedTier", .str "replay"),
      ("Arta rules", rules "fail" (some "rule 7 failed")), ("pages", .null)] },
  { what := "a failed audit without a reason", audit := .fail "", verdict := .refused,
    expect := [("exitCode", toJson 1), ("stage", .str "proof text"), ("cause", .str "operation returned no diagnostic"),
      ("Arta rules", rules "fail" (some "operation returned no diagnostic"))] }]

/-- The audit probes through `check`, with a stand-in kernel that accepts whatever it is given,
so that the audit, the selection and publication decide. Every record goes to `records`, for
`accepted.py` to validate against the release schema, and every failure is reported. -/
private def probeControls (records : System.FilePath) : IO Unit := do
  let home ← IO.currentDir
  let results ← withKernelDir fun dir => do
    let kernel := dir / "kernel.sh"
    executable kernel "#!/bin/sh\necho accepted\nexit 0\n"
    let statement := dir / "statement.arta"
    IO.FS.writeFile statement "unread: the fixture backend shapes the fixture heading\n"
    let proof := dir / "proof.txt"
    IO.FS.writeFile proof "proof text\n"
    -- `publish` writes the pages to the current directory.
    IO.Process.setCurrentDir dir
    try
      probes.mapM fun probe => do
        let input := if probe.written then ProofInput.written proof else .exported proof
        let request : Request := ⟨if probe.absent then dir / "absent.arta" else statement, none, input, false⟩
        return (probe, ← check (fixtureBackend probe.audit probe.target) kernel request [("name", "probe")])
    finally
      IO.Process.setCurrentDir home
  IO.FS.writeFile records (String.join (results.map (·.2.line)))
  let failures := results.filterMap fun (probe, record) =>
    let wrong := probe.expect.filter fun (name, value) => (record.json.getObjVal? name).toOption != some value
    if record.verdict == probe.verdict && wrong.isEmpty then none
    else some s!"{probe.what}: expected {probe.verdict.word} with {wrong.map (·.1)} as stated, got {record.line.trimAscii}"
  unless failures.isEmpty do throw (IO.userError ("\n".intercalate failures))

/-- Whether a process exists, as `kill -0` sees it. -/
private def running (pid : String) : IO Bool := do
  return (← IO.Process.output { cmd := "/bin/kill", args := #["-0", pid] }).exitCode == 0

/-- Stopping an interrupted kernel. A stand-in kernel writes its pid and its checker's, then
waits; once it runs, this process sends itself TERM, as an interrupted command receives it. The
check must end within 20 seconds, which covers both of the supervisor's 5-second grace periods,
with no verdict at the kernel, and the stand-in and its checker must be gone. The first stand-in
ignores TERM and has no checker, so only KILL stops it. The second runs its checker in a process
group of its own and stops it on TERM, as `arta-kernel` does, so the checker outlives the check
unless the kernel receives TERM before KILL. Neither kernel cleans up its input copy. -/
private def kernelStopControls : IO Unit := do
  let stand_ins := [
    ("a kernel that ignores TERM", "trap '' TERM\necho \"$$ $$\" > \"$1.tmp\"\nmv \"$1.tmp\" \"$1\"\nexec sleep 45\n"),
    ("a kernel that stops its checker on TERM",
      "set -m\nsleep 45 &\nchecker=$!\ntrap 'kill -KILL -- -$checker; exit 2' TERM\n" ++
      "echo \"$$ $checker\" > \"$1.tmp\"\nmv \"$1.tmp\" \"$1\"\nwait\n")]
  let home ← IO.currentDir
  for (what, body) in stand_ins do
    withKernelDir fun dir => do
      -- The check keeps its solution in the current directory.
      IO.Process.setCurrentDir dir
      try
        let marker := dir / "pids"
        executable (dir / "stand-in.sh") ("#!/bin/sh\n" ++ body)
        -- Leave the copy for the engine to reclaim if the kernel is killed before it can clean up.
        let kernel := dir / "kernel.sh"
        let copied := dir / "copied-input"
        executable kernel ("#!/bin/sh\nset -eu\nfixture=$(dirname \"$0\")\nfor input do :; done\n" ++
          "copy=$(mktemp \"${TMPDIR:-/tmp}/arta-driver-copy.XXXXXX\")\n" ++
          "printf '%s' \"$copy\" > \"$fixture/copied-input\"\ncp \"$input\" \"$copy\"\n" ++
          "exec \"$fixture/stand-in.sh\" \"$fixture/pids\"\n")
        let statement := dir / "statement.arta"
        IO.FS.writeFile statement "unread: the fixture backend shapes the fixture heading\n"
        let proof := dir / "solution.ndjson"
        IO.FS.writeFile proof "[]\n"
        let request : Request := ⟨statement, none, .exported proof, false⟩
        let checking ← IO.asTask (check (fixtureBackend .pass none) kernel request []) .dedicated
        let started ← IO.monoMsNow
        while !(← marker.pathExists) do
          if (← IO.monoMsNow) - started > 30000 then throw (IO.userError s!"{what}: the stand-in never started")
          IO.sleep 20
        let [kernelPid, checker] := (← IO.FS.readFile marker).trimAscii.toString.splitOn " "
          | throw (IO.userError s!"{what}: unreadable pids")
        let copy : System.FilePath := ⟨← IO.FS.readFile copied⟩
        try
          unless (← IO.FS.readFile copy) == "[]\n" do
            throw (IO.userError s!"{what}: the stand-in did not copy the input before TERM")
          discard <| IO.Process.output { cmd := "/bin/kill", args := #["-TERM", toString (← IO.Process.getPID)] }
          let interrupted ← IO.monoMsNow
          while !(← IO.hasFinished checking) do
            if (← IO.monoMsNow) - interrupted > 20000 then
              IO.eprintln s!"{what} held the interrupted check for more than 20 seconds"
              IO.Process.exit 1
            IO.sleep 20
          let record ← IO.ofExcept checking.get
          unless record.verdict == .noVerdict && (record.json.getObjValAs? String "stage").toOption == some "kernel" &&
              ((record.json.getObjValAs? String "cause").toOption.getD "").contains "interrupted" do
            throw (IO.userError s!"{what}: {record.line}")
          if ← running kernelPid then throw (IO.userError s!"{what}: the stopped kernel {kernelPid} is still running")
          -- A killed checker is an orphan until init reaps it.
          let stopped ← IO.monoMsNow
          while ← running checker do
            if (← IO.monoMsNow) - stopped > 3000 then
              throw (IO.userError s!"{what}: its checker {checker} outlived the interrupted check")
            IO.sleep 20
          -- The copy is in the interrupted check's own work directory, which goes as that check ends.
          if ← copy.pathExists then
            throw (IO.userError s!"{what}: the interrupted kernel's input copy survived its check: {copy}")
          let nextKernel := dir / "next-kernel.sh"
          executable nextKernel "#!/bin/sh\nprintf 'no verdict\\n'\nexit 2\n"
          let next ← check (fixtureBackend .pass none) nextKernel request []
          unless next.verdict == .noVerdict && (next.json.getObjValAs? String "stage").toOption == some "kernel" do
            throw (IO.userError s!"{what}: the next check did not reach the kernel: {next.line}")
        finally
          if ← copy.pathExists then IO.FS.removeFile copy
          discard <| IO.Process.output { cmd := "/bin/kill", args := #["-KILL", "--", s!"-{checker}"] }
      finally
        IO.Process.setCurrentDir home

/-- Even when the kernel reports acceptance, a pipe still open after its exit is no verdict.
Hold each pipe separately. Removing the fixture directory releases the holder on either outcome. -/
private def kernelOutputControls : IO Unit := do
  let home ← IO.currentDir
  for (pipe, redirect) in [("stdout", "2>/dev/null"), ("stderr", ">/dev/null")] do
    withKernelDir fun dir => do
      let kernel := dir / "kernel.sh"
      executable kernel ("#!/bin/sh\nfixture=$(dirname \"$0\")\n" ++
        "(i=0; while [ -d \"$fixture\" ] && [ \"$i\" -lt 60 ]; do sleep 1; i=$((i+1)); done) " ++
        redirect ++ " &\necho accepted\n")
      let statement := dir / "statement.arta"
      let proof := dir / "proof.ndjson"
      IO.FS.writeFile statement "fixture"
      IO.FS.writeFile proof "[]\n"
      IO.Process.setCurrentDir dir
      try
        let request : Request := ⟨statement, none, .exported proof, false⟩
        let start ← IO.monoMsNow
        -- The holder closes its pipe after at most 60 sleeps. Keep the check in this directory
        -- through its return, including a late acceptance on a regression.
        let record ← check (fixtureBackend .pass none) kernel request []
        let elapsed := (← IO.monoMsNow) - start
        unless elapsed < 20000 do throw (IO.userError s!"kernel output held the check for {elapsed} ms")
        unless record.verdict == .noVerdict && (record.json.getObjValAs? String "stage").toOption == some "kernel" &&
            (record.json.getObjValAs? String "cause").toOption == some "kernel output stayed open after the kernel exited" do
          throw (IO.userError s!"unexpected record for a held pipe: {record.line}")
        IO.println s!"Kernel {pipe} stayed open. The check returned no verdict in {elapsed} ms."
      finally
        IO.Process.setCurrentDir home

/-- Ch3A reaches the linear-map noun after reading both vector spaces in its written context. -/
private def missingNoun : IO Unit := do
  let page := "validation/arta-engine/statement-page/linear-map-zero.arta"
  let signatures ← IO.FS.readBinFile "validation/arta-engine/modules/parallelogram/signatures.ndjson"
  let base : ShapingBase := {
    chapter := ⟨`Axler, `Ch3A⟩, namespaceRoot := `Corpus.Axler, publishedSource := `Axler2024,
    host := ← IO.ofExcept (ArtaReader.readSignatures signatures),
    visible := Std.HashSet.ofList [`Corpus.Axler.RealOrComplex, `Corpus.Axler.VectorSpace],
    nouns := #[.ofType "ℝ or ℂ" `Corpus.Axler.RealOrComplex, .carrierOver "a vector space" `Corpus.Axler.VectorSpace] }
  let request := ⟨page, some `Corpus.Axler.linear_map_zero, .exported "unread.ndjson", false⟩
  let record ← check (shaper (fun input => pure (shapeDisplayed base input.bytes))) "unused" request []
  unless record.verdict.exit == 2 && (record.json.getObjValAs? String "stage").toOption == some "statement shaping"
      && record.line.contains "unavailable standing noun: a linear map from V to W" do
    throw (IO.userError s!"Ch3A linear_map_zero: {record.line}")

/-- Every registered book entry must pin its printed form, and the rewording notice is derived
from comparing the submitted heading's lines with the printed ones. -/
private def rewordingControls : Except String Unit := do
  let target := `Corpus.Axler.zero_smul
  let ns := `Corpus.Axler
  let title := some "the number 0 times a vector"
  let digest := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  need ((Book.parsePrintedField target (Json.mkObj [("printed", .str digest)])).toOption == some digest)
    "valid printed digest row failed"
  for missingRow in [
      Json.mkObj [],
      Json.mkObj [("printed", .null)],
      Json.mkObj [("printed", .str "   ")]] do
    match Book.parsePrintedField target missingRow with
    | .error why => need (why.contains "missing its printed form") s!"wrong refusal for missing printed form: {why}"
    | .ok _ => throw "accepted a manifest row without a printed form"
  match Book.parsePrintedField target (Json.mkObj [("printed", .num 42)]) with
  | .error why => need (why.contains "invalid registered printed digest") s!"wrong refusal for non-string printed digest: {why}"
  | .ok _ => throw "accepted a non-string printed digest"
  for flagRow in [
      Json.mkObj [("reworded", .bool false)],
      Json.mkObj [("reworded", .bool false), ("printed", .str digest)],
      Json.mkObj [("reworded", .bool true), ("printed", .str digest)]] do
    match Book.parsePrintedField target flagRow with
    | .error why => need (why.contains "reworded manifest flag") s!"wrong refusal for reworded flag: {why}"
    | .ok _ => throw "accepted a manifest row with a reworded flag"
  let validPrinted := "Theorem 1.30 zero_smul (the number 0 times a vector)\n  For all v ∈ V, 0 • v = 0.\n"
  match Book.checkPrintedHeading target ns title validPrinted.toUTF8 with
  | .ok text =>
      need (text == "Theorem 1.30 zero_smul (the number 0 times a vector)\n  For all v ∈ V, 0 • v = 0.")
        "checkPrintedHeading altered valid printed heading"
  | .error why => throw s!"rejected valid printed heading: {why}"
  let untitledPrinted := "Theorem scalar_neg_smul\n  Let a ∈ F and x ∈ V.\n  Then (-a) • x = -(a • x).\n"
  match Book.checkPrintedHeading `Corpus.Axler.scalar_neg_smul ns none untitledPrinted.toUTF8 with
  | .ok text =>
      need (text == "Theorem scalar_neg_smul\n  Let a ∈ F and x ∈ V.\n  Then (-a) • x = -(a • x).")
        "checkPrintedHeading altered valid untitled printed heading"
  | .error why => throw s!"rejected valid untitled printed heading: {why}"
  for (badText, expectedMsg) in [
      ("", "empty printed form"),
      ("   \n", "empty printed form"),
      ("Theorem 1.30 zero_smul (the number 0 times a vector)\n", "no statement body"),
      ("Theorem 1.30 other_thm (the number 0 times a vector)\n  For all v ∈ V, 0 • v = 0.\n", "expected Corpus.Axler.zero_smul"),
      ("Theorem 1.30 zero_smul (wrong title)\n  For all v ∈ V, 0 • v = 0.\n", "title differs")] do
    match Book.checkPrintedHeading target ns title badText.toUTF8 with
    | .error why => need (why.contains expectedMsg) s!"expected {expectedMsg.quote}, got {why.quote}"
    | .ok _ => throw s!"accepted defective printed heading: {badText.quote}"
  -- The notice is emitted from the page lines, never from a manifest flag.
  let normPrinted :=
    "Theorem 6.9 norm_basic (basic properties of the norm)\n" ++
    "  Let v ∈ V.\n" ++
    "  Then the following hold:\n" ++
    "    (a) ‖v‖ = 0 ↔ v = 0;\n" ++
    "    (b) ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖."
  let normVerbatim := [
    "Theorem 6.9 norm_basic (basic properties of the norm)",
    "Let v ∈ V.",
    "Then the following hold:",
    "(a) ‖v‖ = 0 ↔ v = 0;",
    "(b) ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖."]
  let normConjunction := [
    "Theorem 6.9 norm_basic (basic properties of the norm)",
    "Let v ∈ V.",
    "Then (‖v‖ = 0 ↔ v = 0) ∧ ∀ a : F, ‖a • v‖ = ‖a‖ ⋅ ‖v‖."]
  let ch6a : ChapterId := ⟨`Axler, `Ch6A⟩
  need (Book.rewordingBlocks `Axler2024 ch6a normPrinted normVerbatim == [])
    "verbatim submission of norm_basic emitted rewording blocks"
  let expectedNormBlocks : List Block := [
    ⟨.rewordedHeading, "This heading is reworded from Axler2024 (Axler · Ch6A); the kernel checked the reworded statement equal to the registered theorem."⟩,
    ⟨.printedHeading, normPrinted⟩]
  need (Book.rewordingBlocks `Axler2024 ch6a normPrinted normConjunction == expectedNormBlocks)
    "reworded conjunction submission of norm_basic did not emit the rewording notice and printed form"
  -- A verbatim submission of a theorem registered reworded (such as zero_smul) emits no notice and no error.
  let zsPrinted := "Theorem 1.30 zero_smul (the number 0 times a vector)\n  For all v ∈ V, 0 • v = 0."
  let zsVerbatim := ["Theorem 1.30 zero_smul (the number 0 times a vector)", "For all v ∈ V, 0 • v = 0."]
  let zsReworded := ["Theorem 1.30 zero_smul (the number 0 times a vector)", "Then for all v ∈ V, 0 • v = 0."]
  let ch1b : ChapterId := ⟨`Axler, `Ch1B⟩
  need (Book.rewordingBlocks `Axler2024 ch1b zsPrinted zsVerbatim == [])
    "verbatim submission of zero_smul emitted rewording blocks"
  let expectedZsBlocks : List Block := [
    ⟨.rewordedHeading, "This heading is reworded from Axler2024 (Axler · Ch1B); the kernel checked the reworded statement equal to the registered theorem."⟩,
    ⟨.printedHeading, zsPrinted⟩]
  need (Book.rewordingBlocks `Axler2024 ch1b zsPrinted zsReworded == expectedZsBlocks)
    "reworded submission of zero_smul did not emit the rewording notice and printed form"

def main (args : List String) : IO Unit := do
  let [records] := args | throw (IO.userError "usage: DriverControls.lean RECORDS")
  IO.ofExcept argumentControls
  IO.ofExcept kernelControls
  IO.ofExcept rewordingControls
  missingNoun
  shapingControls
  kernelOutputControls
  probeControls records
  kernelStopControls
  IO.println ("Arguments, kernel answers, the shaper's classes at statement shaping, the audit probes and " ++
    "the bound on stopping an interrupted kernel passed.")
