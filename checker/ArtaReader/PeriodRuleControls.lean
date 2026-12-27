import ArtaReader.PeriodConversion
import Corpus.Axler.Ch1B
import Corpus.Axler.Ch1C
import Corpus.Axler.Ch2A

/-!
# The period rule, on generated variants of real proofs

The reader says "Delete the final period. A sentence ends by layout." at a byte only where the
sentence's own text may end and a reading confirms that it does: the text up to that byte reads as
the sentence, or, for a period inside a formula, the whole text reads without that byte. Of a number
with a bare point it says "Delete the point, or write 1.0.", where the number
begins, wherever it stands (`ArtaReader/Points.lean`). This control states the rule's consequence over
real proofs, the proofs of three corpus chapters (Axler 1B, 1C and 2A):

* each chapter's theorems, as written, are read with no error, with and without collecting
  failures;
* in a variant with one period inserted at the end of one line of a proof's sentence, and, in
  every other variant, one justification elsewhere in the same proof rewritten to end in a number
  with a bare point (`keepFirst (j) 1.`, which has `j`'s type), every refusal of a point is that of
  one of these two, at its byte. A period inserted after a number's digits, `= 0.`, is that number's
  point (`refusalAfter`). A text with a number that ends in a point is never read, and where it is
  the only one, it is named. A text without one is read only where the line ends before a term
  (`beforeATerm`), and where it is not read, the period is named;
* a number with a bare trailing point, `1.`, put in a claim (`p ∧ 1. = 1`) or at the end of a
  justification, on its own line or on its sentence's, is refused where it begins, and no other
  point is named. With a period also inserted, in the same sentence or another of the proof, each
  refusal is that of one of these two, and the text is never read. Each such text reads with no
  error when the number is `1.0` and there is no period;
* a clause put before a justification on its sentence's line, `, using c := j` or `for every
  z ∈ c := j`, holds a period, `(α.` before a line that begins `:= Prop`, and a number, inside the
  clause or at its end. The period alone is named. The number is named alone and beside that period,
  wherever it stands;
* with the period of Arta v0.4.1 put back after each sentence of a theorem's statement, or after one
  of them, the conversion (`ArtaReader/PeriodConversion.lean`) takes out these periods and leaves the
  chapter as it is written.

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

/-- Variants drawn from each chapter, of each of two sorts: a period inserted, and a number with a
bare point. -/
def variantsPerChapter : Nat := 100

/-- Clauses drawn for each chapter, about ten of each form (`clauses`). Each is read seven times. -/
def clausesPerChapter : Nat := 40

/-- The most places tried for one number: a place where the text does not read with `1.0` there, as
after `, as desired`, is drawn again. -/
def placesTried : Nat := 50

/-- The seeds of the variants with a period inserted, of those with a number, and of those with a
clause. -/
def seed : Nat := 755
def numberSeed : Nat := 777
def clauseSeed : Nat := 999

def finalPeriodMsg : String := "Delete the final period. A sentence ends by layout."

def bareDecimalMsg (written : String) : String :=
  s!"Delete the point, or write {written}0."

/-- What the reader says of a point, and the byte it names. -/
structure Refusal where
  message : String
  byte : Nat

/-- The refusal of a point put directly after `text`: after a number's digits, `x = 2`, the number's;
after a name's or a field index's, `h2`, `x.1`, and after anything else, a final period's. -/
def refusalAfter (text : String) : Refusal :=
  let digits := text.takeEndWhile (·.isDigit) |>.toString
  let rest := text.dropEnd digits.length |>.toString
  if digits.isEmpty || rest.toList.getLast?.any fun last => isIdRest last || last == '.' then
    ⟨finalPeriodMsg, text.utf8ByteSize⟩
  else ⟨bareDecimalMsg (digits ++ "."), rest.utf8ByteSize⟩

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
  command : Syntax
  env : Environment
  scopes : List Scope
  proofLines : Array (Nat × ProofLine)

/-- The scope that `site`'s command is read in, with the options `options`. -/
def Site.readIn (site : Site) (options : Options → Options := id) : Parser.ParserModuleContext :=
  let scope := site.scopes.head!
  { env := site.env, options := options scope.opts, currNamespace := scope.currNamespace,
    openDecls := scope.openDecls }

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
  let pmctx := site.readIn fun options =>
    if collecting then options.setBool `arta.collectFailures true else options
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

/-- Whether `message` is what `arta_book` says of this control's own import of the conversion, which no
book may import. -/
def isOfThisImport (message : Message) : IO Bool :=
  return (← message.data.toString).startsWith "this book imports `ArtaReader.PeriodConversion`"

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
          { begins := begins.byteIdx, command := stx, env := env, scopes := (← get).scopes,
            proofLines := classifyProof lines (first + k + 1) last }
        sites := sites.push site
      | none => pure ()
    unless skipped.contains stx.getKind do
      let saved ← get
      elabCommandTopLevel stx
      let errors := (← get).messages.toList.filter (·.severity == .error)
      let errors ← errors.filterM fun error => return !(← isOfThisImport error)
      if let some error := errors.head? then
        throwError "{path}: the scope command at byte {begins.byteIdx} did not elaborate: {error.data}"
      -- The linters of each command keep the messages before it, so that they would double each time.
      modify ({ · with messages := saved.messages, snapshotTasks := saved.snapshotTasks })
  return (input, lines, sites)

/-- One variant: the text, the refusals of the period and of the number `1.` put in it, and what was
done, for a failure's message. -/
structure Variant where
  text : String
  period? : Option Refusal
  number? : Option Refusal
  description : String

/-- Whether a number of `variant` ends in a bare point: the one put in it, or one that the period
stands after. -/
def Variant.holdsBareNumber (variant : Variant) : Bool :=
  variant.number?.isSome || variant.period?.any (·.message != finalPeriodMsg)

/-- Stands in a variant's lines for the period to insert. No chapter holds this character. -/
def periodMark : String := "\uE000"

/-- Stands in a variant's lines for the number to insert. No chapter holds this character. -/
def decimalMark : String := "\uE001"

/-- The variant whose lines, with their marks, are `marked`: with the period if `period`, and with
the number written `decimal`. -/
def render (marked : Array String) (period : Bool) (decimal description : String) : Variant :=
  let template := "\n".intercalate marked.toList
  let write (text : String) : String :=
    (text.replace periodMark (if period then "." else "")).replace decimalMark decimal
  let before? (mark : String) : Option String :=
    match template.splitOn mark with
    | before :: _ :: _ => some (write before)
    | _ => none
  let number (before : String) : Refusal := ⟨bareDecimalMsg decimal, before.utf8ByteSize⟩
  { text := write template
    period? := if period then (before? periodMark).map refusalAfter else none
    number? := if decimal.endsWith "." then (before? decimalMark).map number else none
    description := description }

/-- `lines` with a period's mark after the code of line `i`. -/
def markPeriod (lines : Array String) (i : Nat) : Array String :=
  let text := lines[i]!
  let code := text.trimAsciiEnd.toString
  lines.set! i (code ++ periodMark ++ (text.drop code.length).toString)

/-- The justification on line `j`, `:= p`, rewritten to end in a number: `:= keepFirst (p) 1.`. -/
def endingInNumber (lines : Array String) (j : Nat) : String :=
  let body := ((lines[j]!.trimAscii.toString).drop 2).toString.trimAscii.toString
  s!":= Arta.PeriodRuleControls.keepFirst ({body}) {decimalMark}"

/-- `lines` with the justification on line `j` ending in a number (`endingInNumber`). -/
def markJustification (lines : Array String) (j : Nat) : Array String :=
  lines.set! j (String.ofList (List.replicate (indentOf lines[j]!) ' ') ++ endingInNumber lines j)

/-- `lines` with the justification on line `j` ending in a number (`endingInNumber`) and moved to
the end of the line before it, which leaves line `j` blank. -/
def markInlineJustification (lines : Array String) (j : Nat) : Array String :=
  (lines.set! (j - 1) (lines[j - 1]!.trimAsciiEnd.toString ++ " " ++ endingInNumber lines j)).set!
    j ""

/-- `lines` with a number in the claim on line `i`, `p ∧ 1. = 1`. -/
def markClaim (lines : Array String) (i : Nat) : Array String :=
  lines.set! i (lines[i]!.trimAsciiEnd.toString ++ s!" ∧ {decimalMark} = 1")

/-- The variant of `lines` with a period after the code of line `sentence`, and, if given, the
justification on line `justification` rewritten to end in `1.`. -/
def mkVariant (lines : Array String) (sentence : Nat) (justification : Option Nat)
    (path : String) : Variant :=
  let dotted := markPeriod lines sentence
  match justification with
  | none => render dotted true "" s!"{path}: period after line {sentence + 1}"
  | some j => render (markJustification dotted j) true "1."
      s!"{path}: period after line {sentence + 1}, justification on line {j + 1} ending in `1.`"

/-- What a line of a sentence ends with where a term comes on the next. A period there is not the
sentence's: it begins that term, as Lean's `.` for `·`, and only there may a period be read. -/
def beforeATerm : List String := ["gives", "→", "∧", ","]

/-- Counts, for the report. -/
structure Tally where
  variants : Nat := 0
  withJustification : Nat := 0
  named : Nat := 0
  /-- Of those, the variants whose period stands after a number's digits and is named as its point. -/
  namedAsNumber : Nat := 0
  /-- Variants that name the number with a bare point and not the period. -/
  numberOnly : Nat := 0
  /-- Variants in which the period is read, as the beginning of a term (`beforeATerm`). -/
  read : Array String := #[]
  originals : Nat := 0
  /-- Numbers with a bare point put in a claim, and at a justification's end. -/
  claimNumbers : Nat := 0
  justificationNumbers : Nat := 0
  /-- Of those, with a period also inserted, the texts for which some reading names the period, and
  those for which some reading names the number. -/
  periodNamed : Nat := 0
  numberNamed : Nat := 0
  /-- Clauses put before an inline justification, with the number inside, and at the end. -/
  clausesInside : Nat := 0
  clausesEnding : Nat := 0
  /-- Statements converted, and the periods put back into them. -/
  conversions : Nat := 0
  putBack : Nat := 0
  failures : Array String := #[]

/-- Whether an error in `errors` is `refusal`. -/
def saidIn (errors : Array (Nat × String)) (refusal : Refusal) : Bool :=
  errors.any fun (byte, msg) => byte == refusal.byte && (msg.splitOn refusal.message).length > 1

/-- The `errors` that give advice on a point and are not the refusal of a point of `variant`, as
failures to report. -/
def misnamed (variant : Variant) (collecting : Bool) (errors : Array (Nat × String)) :
    Array String :=
  let expected := variant.period?.toList ++ variant.number?.toList
  errors.filterMap fun (byte, msg) =>
    let advises := [finalPeriodMsg, "Delete the point, or write",
      "Put the next sentence on a new line"].any fun advice => (msg.splitOn advice).length > 1
    if advises && !expected.any (saidIn #[(byte, msg)]) then
      some s!"{variant.description} (collecting {collecting}): `{msg}` names byte {byte}; expected \
        {expected.map fun refusal => (refusal.message, refusal.byte)}"
    else none

/-- A place for a number with a bare point in a proof: a claim's line, or a justification's, the
number put there on the justification's own line or, `inline`, on the line before it. -/
inductive NumberPlace where
  | claim (line : Nat)
  | justification (line : Nat) (inline : Bool)

/-- The lines `texts` with the number of `place`, and a period after the code of line `period`,
marked: after the number of a claim there, before a justification moved there. -/
def markNumber (texts : Array String) (place : NumberPlace) (period : Nat) : Array String :=
  match place with
  | .claim line => markPeriod (markClaim texts line) period
  | .justification line false => markJustification (markPeriod texts period) line
  | .justification line true => markInlineJustification (markPeriod texts period) line

/-- The places for a number in `site`'s proof: its sentences' lines, and its justifications on a
line of their own, there and, where the line before is a sentence's, inline. -/
def numberPlaces (site : Site) : Array NumberPlace :=
  site.proofLines.flatMap fun (i, kind) =>
    match kind with
    | .sentence => #[.claim i]
    | .singleJustification =>
      if site.proofLines.contains (i - 1, .sentence) then
        #[.justification i false, .justification i true]
      else #[.justification i false]
    | .other => #[]

/-- The lines next to each other of sentences that end at `line` or at the line before it: those
of the sentence `line` belongs to or justifies, among them. -/
def sentenceLinesUpTo (site : Site) (line : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut i := if site.proofLines.contains (line, .sentence) then line else line - 1
  while site.proofLines.contains (i, .sentence) do
    out := out.push i
    i := i - 1
  return out

/-- Draw `variantsPerChapter` places for a number `1.` in the proofs `sites` of `path`, and check
the reader on each, alone and with a period inserted: every other one near the number
(`sentenceLinesUpTo`), the rest anywhere in its proof. -/
def testNumbers (path : String) (texts : Array String) (sites : Array Site) (gen : StdGen) :
    CommandElabM (Tally × StdGen) := do
  let mut gen := gen
  let mut tally : Tally := {}
  let places := sites.flatMap fun site => (numberPlaces site).map (site, ·)
  if places.isEmpty then throwError "{path}: no place for a number"
  for k in [0:variantsPerChapter] do
    let mut found := false
    for _ in [0:placesTried] do
      let (r, g) := randNat gen 0 (places.size - 1)
      let some (site, place) := places[r]? | throwError "{path}: no place {r}"
      let (line, note) := match place with
        | .claim line => (line, s!"claim on line {line + 1} with `1.`")
        | .justification line inline => (line,
            s!"{if inline then "inline " else ""}justification of line {line + 1} ending in `1.`")
      let near := sentenceLinesUpTo site line
      let candidates := if k % 2 == 0 && !near.isEmpty then near
        else (site.proofLines.filter (·.2 == .sentence)).map (·.1)
      let (q, g) := randNat g 0 (candidates.size - 1)
      gen := g
      let some period := candidates[q]? | throwError "{path}: no sentence line"
      let marked := markNumber texts place period
      -- The text without a bare point must read; else another place is drawn.
      let clean := render marked false "1.0" ""
      unless (← parseAt site clean.text (collecting := false)).isEmpty do continue
      found := true
      tally := match place with
        | .claim _ => { tally with claimNumbers := tally.claimNumbers + 1 }
        | .justification .. => { tally with justificationNumbers := tally.justificationNumbers + 1 }
      let alone := render marked false "1." s!"{path}: {note}"
      let both := render marked true "1." s!"{path}: {note}, period after line {period + 1}"
      let mut periodNamed := false
      let mut numberNamed := false
      for collecting in [false, true] do
        let errors ← parseAt site alone.text collecting
        tally := { tally with failures := tally.failures ++ misnamed alone collecting errors }
        unless alone.number?.any (saidIn errors) do
          let failure := s!"{alone.description} (collecting {collecting}): the number at \
            {alone.number?.map (·.byte)} is not refused: {errors}"
          tally := { tally with failures := tally.failures.push failure }
        let errors ← parseAt site both.text collecting
        tally := { tally with failures := tally.failures ++ misnamed both collecting errors }
        if errors.isEmpty then
          let failure := s!"{both.description} (collecting {collecting}): read with no error"
          tally := { tally with failures := tally.failures.push failure }
        if both.number?.any (saidIn errors) then numberNamed := true
        if both.period?.any (saidIn errors) then periodNamed := true
      tally := { tally with periodNamed := tally.periodNamed + periodNamed.toNat
                            numberNamed := tally.numberNamed + numberNamed.toNat }
      break
    unless found do throwError "{path}: no place for a number read in {placesTried} draws"
  return (tally, gen)

/-- A clause before an inline justification: its opening words, and whether its number stands inside
it or at its end. -/
structure Clause where
  opening : String
  numberAtEnd : Bool

/-- The clauses put before a justification: each form a claim takes there, with each place of the
number. -/
def clauses : Array Clause :=
  #[", using ", " for every z ∈ "].flatMap fun opening =>
    #[⟨opening, false⟩, ⟨opening, true⟩]

/-- `lines` with the justification on line `j` moved to the line before it, after `clause`, whose
term is broken after `α` and its period's mark: `(id (α` and then `:= Prop) True)`, deeper than the
sentence. Line `j` is left blank. -/
def markClause (lines : Array String) (j : Nat) (clause : Clause) : Array String :=
  let sentence := lines[j - 1]!
  let indent := String.ofList (List.replicate (indentOf sentence + 4) ' ')
  let keep := "Arta.PeriodRuleControls.keepFirst"
  let held := s!"(id (α{periodMark}\n{indent}:= Prop) True)"
  let term := if clause.numberAtEnd then s!"{keep} {held} {decimalMark}"
    else s!"{keep} ({keep} {held} {decimalMark}) 0"
  (lines.set! (j - 1)
    s!"{sentence.trimAsciiEnd}{clause.opening}{term} {lines[j]!.trimAscii}").set! j ""

/-- Draw `clausesPerChapter` justifications in the proofs `sites` of `path`, put a clause before
each on its sentence's line (`markClause`), and check the reader on the clause's period alone, its
number alone, and both. -/
def testClauses (path : String) (texts : Array String) (sites : Array Site) (gen : StdGen) :
    CommandElabM (Tally × StdGen) := do
  let mut gen := gen
  let mut tally : Tally := {}
  let places := sites.flatMap fun site =>
    (site.proofLines.filter fun (i, kind) =>
      kind == .singleJustification && site.proofLines.contains (i - 1, .sentence)).flatMap
        fun (i, _) => clauses.map (site, i, ·)
  if places.isEmpty then throwError "{path}: no place for a clause"
  for _ in [0:clausesPerChapter] do
    let mut found := false
    for _ in [0:placesTried] do
      let (r, g) := randNat gen 0 (places.size - 1)
      gen := g
      let some (site, line, clause) := places[r]? | throwError "{path}: no place {r}"
      let marked := markClause texts line clause
      -- The clause without a bare point must read; else another place is drawn.
      let clean := render marked false "1.0" ""
      unless (← parseAt site clean.text (collecting := false)).isEmpty do continue
      found := true
      tally := if clause.numberAtEnd then { tally with clausesEnding := tally.clausesEnding + 1 }
        else { tally with clausesInside := tally.clausesInside + 1 }
      let note := s!"{path}: `{clause.opening}` before the justification of line {line + 1}, its \
        number {if clause.numberAtEnd then "at its end" else "inside"}"
      let period := render marked true "1.0" s!"{note}, the period alone"
      let number := render marked false "1." s!"{note}, the number alone"
      let both := render marked true "1." s!"{note}, both"
      for collecting in [false, true] do
        for (variant, expected?) in [
            (period, period.period?), (number, number.number?), (both, both.number?)] do
          let errors ← parseAt site variant.text collecting
          tally := { tally with failures := tally.failures ++ misnamed variant collecting errors }
          unless expected?.any (saidIn errors) do
            let failure := s!"{variant.description} (collecting {collecting}): expected \
              {expected?.map fun refusal => (refusal.message, refusal.byte)}, got {errors}"
            tally := { tally with failures := tally.failures.push failure }
      break
    unless found do throwError "{path}: no place for a clause read in {placesTried} draws"
  return (tally, gen)

/-- The sentences of a theorem's statement that Arta v0.4.1 ended with a period. -/
def statementSentences : List Name :=
  [``Preamble.letSentence, ``Preamble.supposeSentence, ``Preamble.notedSentence,
    ``Preamble.conclusion, ``Preamble.conventionConclusion, ``LabelledLists.labelledConclusion]

/-- Where v0.4.1 had the periods of the statement in `stx`: after each of its sentences, and after a
noted fact before its justification. -/
partial def oldPeriods (stx : Syntax) : Array Nat :=
  if !statementSentences.contains stx.getKind then stx.getArgs.flatMap oldPeriods else
  let sentence := if stx.isOfKind ``Preamble.notedSentence then stx.setArgs stx.getArgs.pop else stx
  (sentence.getTailPos?.map (·.byteIdx)).toArray

/-- `text` with a period put in at each byte of `places`, which are in order. -/
def withPeriodsAt (text : String) (places : Array Nat) : String :=
  places.foldr (init := text) fun place text =>
    String.Pos.Raw.extract text 0 ⟨place⟩ ++ "." ++
      String.Pos.Raw.extract text ⟨place⟩ text.rawEndPos

/-- Put the old periods back into the statement of each of `sites`, theorems of `path`, all of them
and each alone, and check that the conversion takes them out again. -/
def testConversions (path input : String) (sites : Array Site) : CommandElabM Tally := do
  let mut tally : Tally := {}
  for site in sites do
    let places := oldPeriods site.command
    if places.isEmpty then throwError "{path}: no sentence at byte {site.begins}"
    for places in #[places] ++ places.map (#[·]) do
      tally := { tally with conversions := tally.conversions + 1
                            putBack := tally.putBack + places.size }
      let old : PeriodConversion.Draft := { text := withPeriodsAt input places }
      let expected := places.mapIdx fun earlier place => place + earlier
      let failure? := match old.cleanCommand site.readIn path ⟨site.begins⟩ (grammarIsKnown := true) with
        | .error stop => some s!"it stops at byte {stop.byte}: {stop.message}"
        | .ok draft =>
          let dots := draft.deletions.map fun deletion : PeriodConversion.Deletion => deletion.dot
          if draft.text == input && dots == expected then none
          else some s!"it takes out the bytes {dots}"
      if let some failure := failure? then
        let failure :=
          s!"{path}: the theorem at byte {site.begins} with periods at {expected}: {failure}"
        tally := { tally with failures := tally.failures.push failure }
  return tally

elab "#test_period_rule" : command => do
  let mut gen := mkStdGen seed
  let mut numberGen := mkStdGen numberSeed
  let mut clauseGen := mkStdGen clauseSeed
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
    let texts := lines.map (·.text)
    if [periodMark, decimalMark].any fun mark => (input.splitOn mark).length > 1 then
      throwError "{path} holds a mark of this control"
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
      let variant := mkVariant texts sentence justification path
      let rewrote := if justification.isSome then 1 else 0
      tally := { tally with variants := tally.variants + 1,
                            withJustification := tally.withJustification + rewrote }
      let mut named := false
      let mut numberNamed := false
      let mut parsed := true
      for collecting in [false, true] do
        let errors ← parseAt site variant.text collecting
        unless errors.isEmpty do parsed := false
        tally := { tally with failures := tally.failures ++ misnamed variant collecting errors }
        if variant.period?.any (saidIn errors) then named := true
        else if variant.number?.isNone && variant.holdsBareNumber then
          let failure := s!"{variant.description} (collecting {collecting}): the number that the \
            period stands after is not refused: {errors}"
          tally := { tally with failures := tally.failures.push failure }
        if variant.number?.any (saidIn errors) then numberNamed := true
      if parsed && variant.holdsBareNumber then
        let failure := s!"{variant.description}: read with no error"
        tally := { tally with failures := tally.failures.push failure }
      let asNumber := variant.period?.any (·.message != finalPeriodMsg)
      tally := if named then { tally with named := tally.named + 1,
                                          namedAsNumber := tally.namedAsNumber + asNumber.toNat }
        else if numberNamed then { tally with numberOnly := tally.numberOnly + 1 }
        else if parsed && beforeATerm.any (texts[sentence]!.trimAsciiEnd.toString.endsWith ·) then
          { tally with read := tally.read.push variant.description }
        else
          let failure := s!"{variant.description}: {if parsed then "read" else "not read"}, and the period is not named"
          { tally with failures := tally.failures.push failure }
    let (numbers, g) ← testNumbers path texts sites numberGen
    numberGen := g
    let (clauses, g) ← testClauses path texts sites clauseGen
    clauseGen := g
    let converted ← testConversions path input sites
    tally := { tally with
      claimNumbers := tally.claimNumbers + numbers.claimNumbers
      justificationNumbers := tally.justificationNumbers + numbers.justificationNumbers
      periodNamed := tally.periodNamed + numbers.periodNamed
      numberNamed := tally.numberNamed + numbers.numberNamed
      clausesInside := tally.clausesInside + clauses.clausesInside
      clausesEnding := tally.clausesEnding + clauses.clausesEnding
      conversions := tally.conversions + converted.conversions
      putBack := tally.putBack + converted.putBack
      failures := tally.failures ++ numbers.failures ++ clauses.failures ++ converted.failures }
  let summary := s!"PERIOD_RULE: {tally.originals} theorems as written accepted; \
    {tally.variants} variants ({tally.withJustification} with a justification ending in `1.`): \
    {tally.named} name the inserted period, {tally.namedAsNumber} of these as the point of the \
    number before it, {tally.numberOnly} name the number `1.` alone, \
    {tally.read.size} read the period, before a term; {tally.claimNumbers} numbers `1.` in a claim \
    and {tally.justificationNumbers} at a justification's end, and with a period inserted too, \
    {tally.periodNamed} name the period and {tally.numberNamed} the number; \
    {tally.clausesInside} clauses before an inline justification with the number inside, and \
    {tally.clausesEnding} with it at the end; {tally.conversions} statements with \
    {tally.putBack} old periods converted; {tally.failures.size} failures"
  logInfo m!"PERIOD_RULE_READ: {"\n  ".intercalate tally.read.toList}"
  if tally.failures.isEmpty then logInfo summary
  else logError m!"{summary}:\n  {"\n  ".intercalate tally.failures.toList}"

end Arta.PeriodRuleControls

-- At the root namespace, where each chapter's own `namespace` command puts it.
#test_period_rule
