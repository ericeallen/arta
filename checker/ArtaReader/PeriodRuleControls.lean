import Corpus.Axler.Ch1B
import Corpus.Axler.Ch1C
import Corpus.Axler.Ch2A

/-!
# The period rule, on generated variants of real proofs

The reader says "Delete the final period. A sentence ends by layout." at a byte only when the
sentence reads as written and that byte ends its own text, or when it does not read and the same
text without that byte reads (`ArtaReader/Sentence.lean`). This control states the rule's
consequence over real proofs, the proofs of three corpus chapters (Axler 1B, 1C and 2A):

* each chapter's theorems, as written, are read with no error, with and without collecting
  failures;
* in a variant with one period inserted at the end of one line of a proof's sentence, and, in
  every other variant, one justification elsewhere in the same proof rewritten to end in a numeral
  and a dot (`keepFirst (j) 1.`, which has `j`'s type), every final-period refusal names the
  inserted byte: the reader names that byte or gives no period advice, never another byte.

The variants are drawn with a fixed seed, so every run checks the same ones. Period advice is
given only while parsing (`Layout.finalPeriodMessage` is issued by parsers alone), so each
variant's theorem is parsed, not elaborated, in the scope its chapter gives it: the chapter's
scope commands (`namespace`, `open`, `Throughout`, `arta_book`, …) are elaborated in order and
its declarations, already imported, are not.

Every failure this control has found is kept as a fixed control in
`ArtaReader/StatementPeriodControls.lean` (group `reader_fix_r4`).
-/

namespace Arta.PeriodRuleControls

open Lean Parser Elab Command

/-- `a`, given a second argument it ignores: `keepFirst j 1.` has `j`'s type, so a justification
rewritten to end in `1.` keeps its type. -/
def keepFirst.{u} {α : Sort u} {β : Type} (a : α) (_ : β) : α := a

/-- The chapters whose proofs the variants are drawn from. -/
def chapters : List String :=
  ["Corpus/Axler/Ch1B.lean", "Corpus/Axler/Ch1C.lean", "Corpus/Axler/Ch2A.lean"]

/-- Variants drawn from each chapter. -/
def variantsPerChapter : Nat := 100

/-- The seed of the variants. -/
def seed : Nat := 755

def finalPeriodMsg : String := "Delete the final period. A sentence ends by layout."

/-- A line of a source: where it begins, its text without the line break. -/
structure SourceLine where
  begins : Nat
  text : String
  deriving Inhabited

/-- What a line of a proof is, for drawing variants. -/
inductive ProofLine where
  /-- A line of a sentence's own text: its first line or a continuation of it. -/
  | sentence
  /-- A justification on a line of its own, `:= j`, with no continuation line. -/
  | singleJustification
  /-- Anything else: a justification's continuation, a line with a comment. -/
  | other
  deriving BEq, Inhabited

/-- A theorem of a chapter with a proof: where its command begins, the scope it is read in, and
its proof's lines (index into the chapter's lines, and kind). -/
structure Site where
  begins : Nat
  env : Environment
  scopes : List Scope
  proofLines : Array (Nat × ProofLine)

/-- The lines of `input`, with their byte offsets. -/
def sourceLines (input : String) : Array SourceLine := Id.run do
  let mut out := #[]
  let mut offset := 0
  for text in input.splitOn "\n" do
    out := out.push { begins := offset, text := text }
    offset := offset + text.utf8ByteSize + 1
  return out

/-- Leading spaces of `text`. -/
def indentOf (text : String) : Nat :=
  text.length - text.trimAsciiStart.toString.length

/-- The kinds of the lines `[first, last)` of `lines`, a proof's lines (after its `Proof` line). -/
def classifyProof (lines : Array SourceLine) (first last : Nat) : Array (Nat × ProofLine) :=
  Id.run do
    let mut out := #[]
    -- The column of the `:=` whose justification later, deeper lines continue.
    let mut justColumn : Option Nat := none
    for i in [first:last] do
      let text := lines[i]!.text
      let code := text.trimAscii.toString
      if code.isEmpty then continue
      let column := indentOf text
      let commented := (text.splitOn "--").length > 1 || (text.splitOn "/-").length > 1 ||
        (text.splitOn "-/").length > 1
      if code.startsWith ":=" then
        justColumn := some column
        -- A single-line justification: the next code line is no deeper than its `:=`.
        let next := (List.range (last - (i + 1))).findSome? fun k =>
          let t := lines[i + 1 + k]!.text
          if t.trimAscii.isEmpty then none else some (indentOf t)
        let single := next.all (· ≤ column)
        out := out.push (i, if single && !commented then .singleJustification else .other)
      else if justColumn.any (column > ·) then
        out := out.push (i, .other)
      else
        justColumn := none
        let inline := (text.splitOn " := ").length > 1
        out := out.push (i, if commented || inline then .other else .sentence)
    return out

/-- A parse of the command at `begins` in `input`, in `site`'s scope: its syntax and the errors
it reports, each a byte and a message, those an `unreadSentence` records included. -/
partial def parseAt (site : Site) (input : String) (collecting : Bool) :
    IO (Array (Nat × String)) := do
  let ictx := Parser.mkInputContext input "<period-rule>"
  let scope := site.scopes.head!
  let options := if collecting then scope.opts.setBool `arta.collectFailures true else scope.opts
  let pmctx : Parser.ParserModuleContext :=
    { env := site.env, options := options, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
  let (stx, _, msgs) := Parser.parseCommand ictx pmctx { pos := ⟨site.begins⟩ } {}
  let mut errors : Array (Nat × String) := #[]
  for m in msgs.toList do
    if m.severity == .error then
      let text ← m.data.toString
      errors := errors.push ((ictx.fileMap.ofPosition m.pos).byteIdx, text)
  for node in unreadNodes stx do
    errors := errors.push (((node[1].getPos?).map (·.byteIdx)).getD 0, node[1].getAtomVal)
  return errors
where
  unreadNodes (stx : Syntax) : Array Syntax :=
    (if stx.isOfKind `Arta.unreadSentence then #[stx] else #[]) ++
      stx.getArgs.flatMap unreadNodes

/-- The commands of `path` replayed in the current environment: the scope commands elaborated,
the declarations (imported already) not; and each theorem with a proof, as a `Site`. Errors if a
command does not parse as written. -/
def replay (path : String) : CommandElabM (String × Array SourceLine × Array Site) := do
  let input ← IO.FS.readFile path
  let lines := sourceLines input
  let ictx := Parser.mkInputContext input path
  let (_, headerState, _) ← Parser.parseHeader ictx
  let mut pstate := headerState
  let mut sites : Array Site := #[]
  let skipped : List Name :=
    [`Arta.Theorems.resultHeading, `Arta.Theorems.definitionHeading,
      ``Lean.Parser.Command.declaration]
  for _ in [0:10000] do
    let scope ← getScope
    let env ← getEnv
    let pmctx : Parser.ParserModuleContext :=
      { env := env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let begins := pstate.pos
    let (stx, next, msgs) := Parser.parseCommand ictx pmctx pstate {}
    if msgs.hasErrors then
      throwError "{path}: a command does not parse as written at byte {begins.byteIdx}"
    if Parser.isTerminalCommand stx then break
    pstate := next
    if stx.getKind == `Arta.Theorems.resultHeading then
      -- Its proof's lines: those after a line `Proof` at the margin, within the command.
      let first := (lines.findIdx? fun l => l.begins ≥ begins.byteIdx).getD lines.size
      let last := (lines.findIdx? fun l => l.begins ≥ next.pos.byteIdx).getD lines.size
      match (List.range (last - first)).find? (fun k => lines[first + k]!.text == "Proof") with
      | some k =>
        let site : Site :=
          { begins := begins.byteIdx, env := env, scopes := (← get).scopes,
            proofLines := classifyProof lines (first + k + 1) last }
        sites := sites.push site
      | none => pure ()
    unless skipped.contains stx.getKind do
      let saved := (← get).messages
      elabCommandTopLevel stx
      if (← get).messages.hasErrors then
        throwError "{path}: the scope command at byte {begins.byteIdx} did not elaborate"
      modify fun st => { st with messages := saved }
  return (input, lines, sites)

/-- One variant: the text, the inserted byte, and what was done, for a failure's message. -/
structure Variant where
  text : String
  insertedByte : Nat
  description : String

/-- `input` with line `i` of `lines` replaced by `replacement`. -/
def replaceLine (input : String) (lines : Array SourceLine) (i : Nat) (replacement : String) :
    String :=
  let line := lines[i]!
  let bytes := input.toUTF8
  let before := String.fromUTF8! (bytes.extract 0 line.begins)
  let after := String.fromUTF8! (bytes.extract (line.begins + line.text.utf8ByteSize) bytes.size)
  before ++ replacement ++ after

/-- The variant of `input` with a period after the code of line `sentence`, and, if given, the
justification on line `justification` rewritten to end in `1.`. -/
def mkVariant (input : String) (lines : Array SourceLine) (sentence : Nat)
    (justification : Option Nat) (path : String) : Variant :=
  let sentenceText := lines[sentence]!.text
  let code := sentenceText.trimAsciiEnd.toString
  let dotted := code ++ "." ++ (sentenceText.drop code.length).toString
  let withJust := match justification with
    | none => (input, 0, "")
    | some j =>
      let text := lines[j]!.text
      let indent := indentOf text
      let body := ((text.trimAscii.toString).drop 2).toString.trimAscii.toString
      let rewritten := String.ofList (List.replicate indent ' ') ++
        s!":= Arta.PeriodRuleControls.keepFirst ({body}) 1."
      let shift : Int := rewritten.utf8ByteSize - text.utf8ByteSize
      (replaceLine input lines j rewritten, if j < sentence then shift else 0,
        s!", justification on line {j + 1} ending in `1.`")
  let (base, shift, justNote) := withJust
  let rebased := sourceLines base
  let text := replaceLine base rebased sentence dotted
  let inserted := (Int.ofNat (lines[sentence]!.begins + code.utf8ByteSize) + shift).toNat
  let description := s!"{path}: period after line {sentence + 1}{justNote}"
  { text := text, insertedByte := inserted, description := description }

/-- Counts, for the report. -/
structure Tally where
  variants : Nat := 0
  withJustification : Nat := 0
  named : Nat := 0
  silent : Nat := 0
  /-- Silent variants that parse with no error at all: the inserted period read as part of the
  sentence (Lean's `.` for `·`), not as the end of its own text. -/
  silentRead : Nat := 0
  originals : Nat := 0
  silentCases : Array String := #[]
  failures : Array String := #[]

elab "#test_period_rule" : command => do
  let mut gen := mkStdGen seed
  let mut tally : Tally := {}
  for path in chapters do
    let savedEnv ← getEnv
    let savedScopes ← getScopes
    let (input, lines, sites) ← try replay path finally
      setEnv savedEnv
      modify fun st => { st with scopes := savedScopes }
    -- Each accepted original stays accepted.
    for site in sites do
      for collecting in [false, true] do
        let errors ← parseAt site input collecting
        unless errors.isEmpty do
          let failure := s!"{path}: the theorem at byte {site.begins} as written \
            (collecting {collecting}): {errors}"
          tally := { tally with failures := tally.failures.push failure }
      tally := { tally with originals := tally.originals + 1 }
    -- The places a period may be inserted, with their sites.
    let places := sites.flatMap fun site =>
      (site.proofLines.filter (·.2 == .sentence)).map fun (i, _) => (site, i)
    if places.isEmpty then throwError "{path}: no sentence lines"
    for k in [0:variantsPerChapter] do
      let (r, g) := randNat gen 0 (places.size - 1)
      gen := g
      let some (site, sentence) := places[r]? | throwError "{path}: no place {r}"
      -- Every other variant also rewrites a justification elsewhere in the same proof: one that
      -- is not the inserted sentence's own (the first after it, before the next sentence line).
      let own := (site.proofLines.filter (·.1 > sentence)).find? (·.2 != .other) |>.filter
        (·.2 == .singleJustification) |>.map (·.1)
      let others := (site.proofLines.filter fun (i, kind) =>
        kind == .singleJustification && some i != own).map (·.1)
      let (justification, g) := if k % 2 == 1 && !others.isEmpty then
          let (j, g) := randNat gen 0 (others.size - 1)
          (some others[j]!, g)
        else (none, gen)
      gen := g
      let variant := mkVariant input lines sentence justification path
      let rewrote := if justification.isSome then 1 else 0
      tally := { tally with variants := tally.variants + 1,
                            withJustification := tally.withJustification + rewrote }
      let mut named := false
      let mut parsed := true
      for collecting in [false, true] do
        let errors ← parseAt site variant.text collecting
        unless errors.isEmpty do parsed := false
        for (byte, msg) in errors do
          if (msg.splitOn finalPeriodMsg).length > 1 then
            if byte == variant.insertedByte then named := true
            else
              let failure := s!"{variant.description} (collecting {collecting}): names byte \
                {byte}, not the inserted byte {variant.insertedByte}"
              tally := { tally with failures := tally.failures.push failure }
      tally := if named then { tally with named := tally.named + 1 }
        else { tally with silent := tally.silent + 1,
                          silentRead := tally.silentRead + (if parsed then 1 else 0),
                          silentCases := tally.silentCases.push
                            s!"{variant.description}{if parsed then " (parses)" else ""}" }
  let summary := s!"PERIOD_RULE: {tally.originals} theorems as written accepted; \
    {tally.variants} variants ({tally.withJustification} with a justification ending in `1.`): \
    {tally.named} name the inserted byte, {tally.silent} give no period advice \
    ({tally.silentRead} of them parse as written), {tally.failures.size} failures"
  logInfo m!"PERIOD_RULE_SILENT: {"\n  ".intercalate tally.silentCases.toList}"
  if tally.failures.isEmpty then logInfo summary
  else logError m!"{summary}:\n  {"\n  ".intercalate tally.failures.toList}"

end Arta.PeriodRuleControls

-- At the root namespace, where each chapter's own `namespace` command puts it.
#test_period_rule
