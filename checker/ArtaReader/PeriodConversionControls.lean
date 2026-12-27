import ArtaReader
import ArtaReader.PeriodConversion

/-!
# Controls of the period conversion

Each text is written as Arta v0.4.1 had it, with two marks (`OldText.ofMarked`): `⟪.⟫` is a period
that the conversion takes out, and `⟪⟫` stands where the conversion stops. Each is converted as it
stands, and again behind other text, so that every byte is counted from the right place.

A conversion that ends takes out exactly the marked periods, and converting what it leaves changes
nothing. One that stops names the marked byte. And of every text that a conversion reads on its way,
the reading for the converter says what the ordinary one says, at the same byte.

1. Each kind of sentence that v0.4.1 ended with a period.
2. A period directly after a number's digits, which the layout decides.
3. What stops a conversion: a number, two sentences on one line, a second period, another fault.
4. The points of a proof, whose sentences had no period in v0.4.1.
5. The points of plain Lean, which are none of the reader's.
6. A text whose notation is missing, since the command that declares it failed.
7. Texts that another form of command reads too, and may read further.
8. Refusals that do not tell for which point a text is refused, and readers that name a wrong one.

The same rule on the statements of three corpus chapters is in `ArtaReader/PeriodRuleControls.lean`,
and whole files are converted by `scripts/test_period_conversion.py`.
-/

namespace Arta.PeriodConversionControls

open Lean Parser Elab Command PeriodConversion

/-! ## Old texts -/

/-- A text as v0.4.1 had it. -/
structure OldText where
  given : String
  /-- The text without the periods that a conversion takes out. -/
  converted : String
  /-- The bytes of those periods. -/
  periods : Array Nat
  /-- Where a conversion stops, if it does. -/
  stop? : Option Nat

def periodMark : String := "⟪.⟫"
def stopMark : String := "⟪⟫"

/-- The text that `marked` stands for (see the module's description). -/
def OldText.ofMarked (marked : String) : OldText :=
  let parts := (marked.replace stopMark "").splitOn periodMark
  let (periods, _) := parts.dropLast.foldl (init := ((#[] : Array Nat), 0))
    fun (found, byte) part =>
      let dot := byte + part.utf8ByteSize
      (found.push dot, dot + 1)
  { given := ".".intercalate parts
    converted := String.join parts
    periods
    stop? := match marked.splitOn stopMark with
      | [before, _] => some (before.replace periodMark ".").utf8ByteSize
      | _ => none }

/-- The text without its first `count` periods. -/
def OldText.withoutFirst (old : OldText) (count : Nat) : String :=
  (old.periods.extract 0 count).foldr (init := old.given) fun dot text =>
    String.Pos.Raw.extract text 0 ⟨dot⟩ ++ String.Pos.Raw.extract text ⟨dot + 1⟩ text.rawEndPos

/-! ## Reading and converting -/

/-- The current scope, for a reading. -/
def currentScope : CommandElabM ParserModuleContext := do
  let scope ← getScope
  return { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
           openDecls := scope.openDecls }

/-- The reading of the command that begins at the byte `start`, in `scope`. -/
def commandReading (scope : ParserModuleContext) (start : Nat) : Reading :=
  readingOf topLevelCommandParserFn scope "<conversion-control>" ⟨start⟩

/-- `draft` converted from the byte `start` on, each of its commands read in the current scope. -/
partial def convertFrom (draft : Draft) (start : Nat) (grammarIsKnown : Bool) :
    CommandElabM (Except Fault Draft) := do
  if start ≥ draft.text.utf8ByteSize then return .ok draft
  let scope ← currentScope
  match draft.cleanCommand scope "<conversion-control>" ⟨start⟩ grammarIsKnown with
  | .error fault => return .error fault
  | .ok draft =>
    let next := (commandReading scope start false draft.text).pos.byteIdx
    if next ≤ start then throwError "no command was read at byte {start}"
    convertFrom draft next grammarIsKnown

/-- What a reading says, and where, without what it says for the converter alone. -/
def saidBy (state : ParserState) : Array (Nat × String × List String) :=
  state.allErrors.map fun (place, _, error) =>
    (place.byteIdx, error.unexpected, error.expected.filter (!·.startsWith Points.Refusal.tagMark))

/-- Checks that the two readings of the command at `start` agree, in sentences and in every form. -/
def readingsAgree (text : String) (start : Nat) : CommandElabM Unit := do
  let scope ← currentScope
  for scope in [inSentences scope, scope] do
    let read := commandReading scope start
    let (plain, asked) := (read false text, read true text)
    unless saidBy plain == saidBy asked && plain.pos == asked.pos do
      throwError "the ordinary reading says {saidBy plain} and ends at {plain.pos.byteIdx}, the \
        converter's {saidBy asked} and at {asked.pos.byteIdx}, of:\n{text}"

/-! ## The harness -/

/-- How many checks passed, and what each of the others found. -/
structure Tally where
  passed : Nat := 0
  failures : Array String := #[]

abbrev ControlM := StateT Tally CommandElabM

def record (label : String) (check : CommandElabM Unit) : ControlM Unit := do
  try
    check
    modify fun tally => { tally with passed := tally.passed + 1 }
  catch error =>
    let why ← error.toMessageData.toString
    modify fun tally => { tally with failures := tally.failures.push s!"{label}: {why}" }

/-- What each text is converted behind: nothing, and text that no reading may look at. -/
def earlierTexts : List String := ["", "Then α = 1.\n"]

/-- Checks `outcome` of the conversion of `marked`, given the text and the byte where it begins. -/
def checkText (label marked : String) (grammarIsKnown : Bool)
    (outcome : OldText → Nat → Except Fault Draft → CommandElabM Unit) : ControlM Unit := do
  for earlier in earlierTexts do
    let old := OldText.ofMarked (earlier ++ marked)
    let start := earlier.utf8ByteSize
    record s!"{label}, from byte {start}" do
      for count in [0:old.periods.size + 1] do readingsAgree (old.withoutFirst count) start
      outcome old start (← convertFrom { text := old.given } start grammarIsKnown)

/-- A conversion of `marked` takes out its marked periods and nothing else. -/
def converts (label marked : String) (grammarIsKnown : Bool := true) : ControlM Unit :=
  checkText label marked grammarIsKnown fun old start result => do
    let draft ← match result with
      | .ok draft => pure draft
      | .error stop => throwError "it stopped at byte {stop.byte}: {stop.message}"
    let dots := draft.deletions.map (·.dot)
    unless draft.text == old.converted && dots == old.periods do
      throwError "expected the periods at {old.periods}, not {dots}, to go; it left:\n{draft.text}"
    unless draft.deletions.all fun deletion => deletion.start < deletion.dot &&
        !(String.Pos.Raw.get old.given ⟨deletion.start⟩).isWhitespace do
      throwError "a deleted period's sentence does not begin before it: {repr draft.deletions}"
    match ← convertFrom { text := draft.text } start grammarIsKnown with
    | .ok again => unless again.text == draft.text && again.deletions.isEmpty do
        throwError "a second conversion changed the text:\n{again.text}"
    | .error stop => throwError "a second conversion stopped at byte {stop.byte}: {stop.message}"

/-- A conversion of `marked` stops at its mark, saying `saying`. -/
def stops (label marked saying : String) (grammarIsKnown : Bool := true) : ControlM Unit :=
  checkText label marked grammarIsKnown fun old _ result => do
    match result with
    | .ok draft => throwError "it did not stop, and left:\n{draft.text}"
    | .error stop =>
      unless some stop.byte == old.stop? && (stop.message.splitOn saying).length > 1 do
        throwError "expected a stop at byte {old.stop?} that says `{saying}`; it stopped at byte \
          {stop.byte}: {stop.message}"

/-- Runs a group of checks and reports it. -/
def report (name : String) (group : ControlM Unit) : CommandElabM Unit := do
  let (_, tally) ← group.run {}
  let summary := s!"PERIOD_CONVERSION/{name}: {tally.passed} passed, {tally.failures.size} failed"
  if tally.failures.isEmpty then logInfo summary
  else logError m!"{summary}:\n  {"\n  ".intercalate tally.failures.toList}"

/-- What the reader says of a final period, of two sentences on one line and of the number `1.`. -/
def ofFinal : String := "Delete the final period."
def ofLine : String := "new line"
def ofNumber (written : String := "1.") : String := s!"Delete the point, or write {written}0"

/-- A theorem with the statement `sentences`, a line each, and a proof without periods. -/
def theoremWith (sentences : List String) (heading : String := "Theorem sample") : String :=
  heading ++ "\n" ++ String.join (sentences.map (s!"  {·}\n")) ++
    "Proof\n  Then n = n, as desired\n    := rfl\n"

/-- A definition with the sentences `sentences`, a line each. -/
def definitionWith (sentences : List String) : String :=
  "Definition sample\n" ++ String.join (sentences.map (s!"  {·}\n"))

/-! ## 1. Each kind of sentence that v0.4.1 ended with a period -/

run_cmd report "kinds" do
  converts "a statement's variables and conclusion"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Then n = n⟪.⟫"])
  converts "names alone, and a conclusion without `Then`" (theoremWith ["Let n, m⟪.⟫", "n = n⟪.⟫"])
  converts "a statement without a preamble" (theoremWith ["∀ n : Nat, n = n⟪.⟫"])
  converts "suppositions" (theoremWith ["Let n ∈ Nat⟪.⟫",
    "Suppose n = n, and call this h⟪.⟫", "Suppose that n ≤ n and n = n⟪.⟫", "Then n = n⟪.⟫"])
  converts "noted facts" (theoremWith ["Let n ∈ Nat⟪.⟫", "Suppose n = n, and call this h⟪.⟫",
    "By h, n = n, and call this k⟪.⟫", "  := h", "Note that n = n⟪.⟫", "  := rfl",
    "Then n = n⟪.⟫"])
  converts "a noted fact with its justification on its line"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Note that n = n⟪.⟫ := rfl", "Then n = n⟪.⟫"])
  converts "a noted fact with a formula that has a `:=`" (theoremWith ["Let n ∈ Nat⟪.⟫",
    "Note that let m := n; m = n⟪.⟫", "  := rfl", "Then let m := n; m = n⟪.⟫"])
  converts "a conclusion under a convention"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Then, under total real division, n = n⟪.⟫"])
  converts "a labelled conclusion"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Then (a) n = n, and (b) n ≤ n⟪.⟫"])
  converts "an equivalence of labelled conditions"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Then the following are equivalent:", "  (a) n = n;",
      "  (b) n ≤ n⟪.⟫"])
  converts "a function defined"
    (definitionWith ["Let n ∈ Nat⟪.⟫", "Define following(n) = n + 1⟪.⟫"])
  converts "a function defined by its values"
    (definitionWith ["Define shift n : Nat → Nat by shift n m = n + m⟪.⟫"])
  converts "a property defined" (definitionWith ["Let n ∈ Nat⟪.⟫", "n is trivial iff n = n⟪.⟫"])
  converts "the unique thing with a property"
    (definitionWith ["Let n ∈ Nat⟪.⟫", "Define -n to be the unique m ∈ Nat such that m = n⟪.⟫"] ++
      "Proof\n  Then n = n, as desired\n    := rfl\n")
  converts "a function defined by recursion" (definitionWith ["Define double by",
    "  double 0 = 0,", "  double (n + 1) = double n + 2⟪.⟫"])
  converts "a property defined by induction" (definitionWith [
    "The n ∈ Nat such that n is even form the smallest set such that", "  (zero) 0 is even;",
    "  (step) if n is even, then (n + 2) is even⟪.⟫"])
  converts "a structure" (definitionWith ["Let n ∈ Nat⟪.⟫", "A plain set over n is a set M",
    "such that", "  (same) ∀ x : M, x = x⟪.⟫"])
  converts "a standing assumption" "Throughout, let n ∈ Nat and m ∈ Nat, and suppose n = m⟪.⟫\n"
  converts "an identification" "Throughout, we think of Small as a subset of Large⟪.⟫\n"
  converts "an application" "Throughout, we apply the natural sum⟪.⟫\n"
  converts "a citation proved" "Theorem 3.8 of Source2009 is proved by sample⟪.⟫\n"
  converts "a cited statement"
    "Theorem 3.8 sample (cited: Source2009, Theorem 3.8)\n  Let n ∈ Nat⟪.⟫\n  Then n = n⟪.⟫\n"
  converts "a conjecture" "Conjecture sample\n  Let n ∈ Nat⟪.⟫\n  Then n = n⟪.⟫\n"
  converts "sentences on several lines" (theoremWith ["Let n ∈ Nat", "  and m ∈ Nat⟪.⟫",
    "Suppose n =", "    m,", "  and n ≤ m⟪.⟫", "Then n =", "  n⟪.⟫"])
  converts "a statement on its heading's line"
    "Theorem sample n = n⟪.⟫\nProof\n  Then n = n, as desired\n    := rfl\n"
  converts "a command in a scope" s!"open Nat in\n{theoremWith ["Let n ∈ Nat⟪.⟫", "Then n = n⟪.⟫"]}"
  converts "comments after periods" (theoremWith ["Let n ∈ Nat⟪.⟫ -- a number, 1.",
    "Suppose n = n⟪.⟫ /- so. -/", "Then n = n⟪.⟫  "])
  converts "several commands" ("Throughout, let n ∈ Nat⟪.⟫\n\n" ++
    theoremWith ["Then n = n⟪.⟫"] ++ "\n" ++ definitionWith ["Define next(n) = n + 1⟪.⟫"])
  converts "a text that lacks one period" (theoremWith ["Let n ∈ Nat", "Then n = n⟪.⟫"])
  converts "a text without periods" (theoremWith ["Let n ∈ Nat", "Then n = n"])

/-! ## 2. A period directly after a number's digits -/

run_cmd report "digits" do
  converts "a number that ends each sentence" (theoremWith ["Let n ∈ Fin 2⟪.⟫", "Suppose n = 1⟪.⟫",
    "Note that n = 1⟪.⟫", "  := ‹n = 1›", "Then n = 1⟪.⟫"])
  converts "a number in each command" ("Throughout, suppose 1 = 1⟪.⟫\n" ++
    definitionWith ["Define two = 2⟪.⟫"] ++ definitionWith ["Define zero by zero 0 = 0⟪.⟫"])
  converts "a book's number" ("Theorem 3.8 of Source2009 is proved by Theorem 5.1⟪.⟫\n" ++
    "Theorem 3.8 of Source2009 is proved by Theorem 5.1(b)⟪.⟫\n")
  converts "a decimal, a field, an exponent and a hexadecimal number" (theoremWith [
    "Suppose x = 1.5⟪.⟫", "Suppose x = y.1⟪.⟫", "Suppose x = y.1.2⟪.⟫", "Suppose x = 1e5⟪.⟫",
    "Suppose x = 0x1F⟪.⟫", "Then n = 1⟪.⟫"])
  converts "a number before a comment" (theoremWith ["Suppose n = 1⟪.⟫ -- 2.", "Then n = 1⟪.⟫/- 3. -/"])
  converts "a grammar that is not known" (grammarIsKnown := false)
    (theoremWith ["Let n ∈ Nat⟪.⟫", "Suppose n = 1⟪.⟫", "Note that n = 1⟪.⟫", "  := ‹n = 1›",
      "Then n = 1⟪.⟫"])

/-! ## 3. What stops a conversion -/

run_cmd report "stops" do
  let decimal := ofNumber
  stops "a decimal inside a sentence"
    (theoremWith ["Let x ∈ Float.", "Suppose x = ⟪⟫1. and x = 2.", "Then x = x."]) decimal
  stops "a decimal that is an argument, and a stray period"
    (theoremWith ["Then same ⟪⟫1. ."]) decimal
  stops "a decimal and then the period" (theoremWith ["Let x ∈ Float.", "Then x = ⟪⟫1.."]) decimal
  stops "a decimal before a justification on its line"
    (theoremWith ["Note that 1 = ⟪⟫1. := rfl", "Then n = n."]) decimal
  -- v0.4.1 ended a noted fact before the first line that begins with `:=`, and at no later one.
  stops "a decimal inside a justification, before a line that begins with `:=`"
    (theoremWith ["Note that n = n", "  := by", "    have k : x = ⟪⟫1.", "      := h", "    rfl",
      "Then n = n."]) decimal
  for period in ["", "."] do
    stops s!"a decimal that ends a justification, after `{period}`"
      (theoremWith [s!"Note that x = x{period}", "  := same ⟪⟫1.", "Then n = n."]) decimal
  stops "a decimal before a command on its line"
    "Throughout, suppose n = ⟪⟫2. Theorem 3.8 of Source2009 is proved by sample\n" (ofNumber "2.")
  stops "a decimal in a definition's left side"
    (definitionWith ["Define following(⟪⟫1.) = 2."]) decimal
  stops "a decimal in a citation"
    "Theorem 3.8 sample (cited: Source2009, Theorem ⟪⟫1.)\n  n = n.\n" decimal
  stops "two sentences on one line" (theoremWith ["Let n ∈ Nat⟪⟫. Then n = n."]) ofLine
  stops "two sentences on one line, the first with a number"
    (theoremWith ["Suppose n = ⟪⟫2. Then n = 2."]) (ofNumber "2.")
  stops "two periods" (theoremWith ["Let n ∈ Nat.", "Then n = n⟪⟫.."]) ofFinal
  stops "two periods apart" (theoremWith ["Let n ∈ Nat.", "Then n = n⟪⟫. ."]) ofFinal
  stops "another fault, in a sentence with its period"
    (theoremWith ["Let n ∈ Nat.", "Then n = ⟪⟫).", "Then n = n."]) "unexpected token ')'"
  stops "another fault, before every period" "Theorem ⟪⟫)\n  Let n ∈ Nat.\n  Then n = n.\n"
    "unexpected token ')'"
  stops "a command that is none" "⟪⟫nothing at all.\n" "unexpected identifier"

/-! ## 4. The points of a proof -/

/-- The proof `lines` of a statement with periods. -/
def proofWith (lines : List String) (period : String := periodMark) : String :=
  s!"Theorem probe\n  Let n ∈ Nat{period}\n  Then ∀ x : Nat, True{period}\nProof\n" ++
    String.join (lines.map (s!"  {·}\n"))

run_cmd report "proofs" do
  let inBlock (first last : String) :=
    ["Suppose True", s!"  We have {first}", "    := trivial", "  Then True, as desired",
      s!"    := mkTrue {last}"]
  converts "a period in a block" (proofWith (inBlock "True⟪.⟫" "1.0"))
  stops "a period in a block, and a number at its end"
    (proofWith (inBlock "True." "⟪⟫1.") (period := ".")) ofNumber
  stops "a number at a block's end" (proofWith (inBlock "True" "⟪⟫1.") (period := ".")) ofNumber
  let base (opener last : String) :=
    ["We use induction on n", opener, "  We have True := trivial", "  Let x ∈ Nat",
      s!"  Then True, as desired := mkTrue {last}", "Case n + 1", "  Let x ∈ Nat",
      "  Then True, as desired", "    := trivial"]
  for opener in ["Proof of the base case", "Case 0", "In the case 0,", "Proof that the base case"] do
    converts s!"`{opener}`" (proofWith (base opener "1.0"))
    stops s!"`{opener}` with a number at its end"
      (proofWith (base opener "⟪⟫1.") (period := ".")) ofNumber
  let last := ["Then True, as desired", "  := trivial"]
  converts "a period after each part of a proof's sentence" (proofWith (["By n, True⟪.⟫",
    "  := trivial", "We have True", "  := trivial⟪.⟫", "We have n = n", "  := rfl",
    "  = n⟪.⟫", "  := rfl"] ++ last))
  stops "a number that ends a proof's sentence"
    (proofWith (["We have 0 = ⟪⟫1.", "  := trivial"] ++ last) (period := ".")) ofNumber
  stops "a period in a proof, where the grammar is not known" (grammarIsKnown := false)
    (proofWith (["We have True⟪⟫.", "  := trivial"] ++ last) (period := ".")) ofFinal
  converts "a proof without points, where the grammar is not known" (grammarIsKnown := false)
    (proofWith last)
  stops "two sentences of a proof on one line"
    (proofWith ["We have True⟪⟫. Then True := trivial"] (period := ".")) ofLine

/-! ## 5. The points of plain Lean -/

run_cmd report "lean" do
  converts "a tuple whose second line begins with a book's word"
    "def sample (Throughout : Nat) := (\nThroughout, let _ := 0; 1.\n)\n"
  converts "an application of a name that begins as a heading"
    "def Lemma' {α : Type} (x : α) := x\ndef sample := (\nLemma'\n  1.\n)\n"
  converts "a definition directly after a statement"
    "Conjecture claim\n  Let k ∈ Nat⟪.⟫\n  Then k = k⟪.⟫\n  def sample := 1.\n"
  converts "a theorem and its tactics" ("theorem sample (x : Float) (h : x = 2.) : x = 2. := by\n" ++
    "  have a : Float := 2.\n  let _ := a\n  exact h\n")
  converts "a signature under a heading"
    "Theorem 9.99 sample (x : Float := 1.) : (1. : Float) = 1. := rfl\n"
  converts "strings and comments" ("/-- A number, 1. -/\ndef sample := \"Let n ∈ Nat.\" -- so.\n" ++
    theoremWith ["Suppose \"a.\" = \"b.\"⟪.⟫", "Then /- 1. -/ n = n⟪.⟫"])

/-! ## 6. A notation that is missing

`⁺` is declared here. In an author's file a postfix `⁺.` was, too, by a command that has failed. -/

section
local postfix:max "⁺" => Nat.succ

run_cmd report "missing notation" do
  for known in [true, false] do
    let place := if known then "with a known grammar" else "without a known grammar"
    -- Lean reads `n⁺.` for an editor that completes it, and refuses it when it elaborates.
    converts s!"the notation's point inside a formula, {place}" (grammarIsKnown := known)
      (theoremWith ["Let n ∈ Nat⟪.⟫", "Then n⁺. = n⁺⟪.⟫"])
    stops s!"two points of one sentence, {place}" (grammarIsKnown := known)
      (theoremWith ["Let n ∈ Nat.", "Then n = n⁺⟪⟫.."]) ofFinal
    converts s!"the period that a statement's sentence had, {place}" (grammarIsKnown := known)
      (theoremWith ["Let n ∈ Nat⟪.⟫", "Note that n = n⁺⟪.⟫", "  := h", "Then n = n⁺⟪.⟫"])
  stops "the notation's point at a line's end" (grammarIsKnown := false)
    (theoremWith ["Let n ∈ Nat.", "Then n⁺⟪⟫.", "  = n⁺."]) ofFinal
  stops "the notation's point at the end of a proof's sentence" (grammarIsKnown := false)
    (proofWith ["We have n⁺⟪⟫.", "  := h", "Then True, as desired", "  := trivial"]
      (period := ".")) ofFinal
  stops "the notation's point before a justification on its line" (grammarIsKnown := false)
    (theoremWith ["Note that n⁺⟪⟫. := h", "Then n = n."]) ofFinal
end

section
local postfix:max "⁺" => Nat.succ
local postfix:max "⁺." => Nat.pred

run_cmd report "declared notation" do
  for known in [true, false] do
    converts s!"a notation that ends in a point, {known}" (grammarIsKnown := known)
      (theoremWith ["Let n ∈ Nat⟪.⟫", "Suppose n⁺.", "  = n⟪.⟫", "Then n = n⁺.⟪.⟫"] ++
        proofWith ["We have n⁺.", "  := h", "Then True, as desired", "  := trivial"])
    -- The reader accepts the sentence, so its point stays, though v0.4.1 had its period there and
    -- read `n = n⁺`. This takes a notation and a second one that adds a point to it.
    converts s!"a notation that takes the period, {known}" (grammarIsKnown := known)
      (theoremWith ["Let n ∈ Nat⟪.⟫", "Then n = n⁺."])
end

/-! ## 7. Texts that another form reads too -/

run_cmd report "forms" do
  -- Lean's own `Theorem 3.8 name x y : type` takes words for names, also those of a title.
  for heading in ["Theorem 3.8 sample", "Theorem 3.8 sample (the title of a result)",
      "open Nat in\n/-- So. -/\nTheorem 3.8 sample (a title)"] do
    let numbered (sentences : List String) := theoremWith sentences heading
    converts s!"Lean's form fails at the first period, {heading.quote}"
      (numbered ["Suppose small n⟪.⟫", "Then small n⟪.⟫"])
    converts s!"Lean's form fails after the first period, {heading.quote}"
      (numbered ["Let f : Nat → Nat⟪.⟫", "Then the following are equivalent:", "  (a) f = f;",
        "  (b) f 1 = 2⟪.⟫"])
    converts s!"Lean's form reads all of it, {heading.quote}"
      (numbered ["Let n : Nat⟪.⟫", "Then n = n⟪.⟫"])
    converts s!"Lean's form reads all of it, which ends in a number, {heading.quote}"
      (numbered ["Let n : Fin 2⟪.⟫", "Then n = 1⟪.⟫"])
    stops s!"a decimal after the period at which Lean's form fails, {heading.quote}"
      (numbered ["Suppose small x.", "Then x = ⟪⟫1. + 2.5."]) ofNumber
    stops s!"a decimal after the place at which Lean's form fails, {heading.quote}"
      (numbered ["Let f : Nat → Nat.", "Then the following are equivalent:", "  (a) f = f;",
        "  (b) f 1 = ⟪⟫1. + 2.5."]) ofNumber
    -- The command reads, though its sentences do not, so it stays, and does not elaborate.
    converts s!"Lean's form reads all of it, and a decimal in a sentence, {heading.quote}"
      (numbered ["Let x : Float.", "Then x = 1. + 2.5."])
  -- Here the text is Lean's form: only the reading in sentences refuses its last point.
  let signature := "Theorem 9.99 sample (x : Float) : (1.0 : Float) = 1.\n"
  converts "a signature that ends in a number"
    (signature ++ "Proof\n  Then n = n, as desired\n    := rfl\n")
  converts "a signature that ends in a number, and a period in its proof"
    (signature ++ "Proof\n  We have True⟪.⟫\n    := trivial\n  Then n = n, as desired\n" ++
      "    := rfl\n")
  stops "a signature that ends in a number, and another fault"
    (signature ++ "Proof\n  Then ⟪⟫) = n, as desired\n    := rfl\n") "unexpected token ')'"
  stops "a numbered theorem without a proof, whose names Lean's form finds in the next heading"
    "Theorem 3.8 sample\n  small n.\n\nTheorem ⟪⟫3.9 other\n  small n.\n" "expected ':'"
  -- A sentence may begin with a bracket, and the citation as a sentence has all the points.
  for heading in ["Theorem 3.8 sample (cited: Source2009, Theorem 3.8)",
      "Theorem sample (cited: Source2009, Theorem 3.8(b))"] do
    let cited (sentences : List String) :=
      heading ++ "\n" ++ String.join (sentences.map (s!"  {·}\n"))
    converts s!"a citation, and a number at the end, {heading.quote}"
      (cited ["Let n ∈ Nat⟪.⟫", "Suppose n = n⟪.⟫", "Then n = 1⟪.⟫"])
    converts s!"a citation, and a number at each end, {heading.quote}"
      (cited ["Let n ∈ Fin 2⟪.⟫", "Suppose n = 1⟪.⟫", "Then n = 1⟪.⟫"])
    stops s!"a citation, and a decimal in a sentence, {heading.quote}"
      (cited ["Let x ∈ Float.", "Suppose x = 2.", "Then x = ⟪⟫1. + 2.5."]) ofNumber
  converts "a sentence that begins with a bracket"
    (theoremWith ["Let n ∈ Nat⟪.⟫", "(1.5 : Float) = 1.5⟪.⟫"])

/-! ## 8. What names no point -/

/-- The end of a reading that fails at `place` with `error`. -/
def failedAt (place : Nat) (error : Parser.Error) : ParserState :=
  { mkParserState "" with pos := ⟨place⟩, errorMsg := some error }

/-- A reading that refuses `refusal`, whatever the text. -/
def alwaysRefusing (refusal : Points.Refusal) : Reading := fun forConversion _ =>
  failedAt refusal.place.byteIdx (refusal.error forConversion)

run_cmd report "refusals" do
  let meanings : List Points.Meaning := [.final, .between, .number "1.", .number "27."]
  let refusals : List Points.Refusal := meanings.flatMap fun meaning => [true, false].map
    fun endedSentence => { start := 3, point := 9, meaning, endedSentence }
  for refusal in refusals do
    let place := refusal.place.byteIdx
    let (plain, asked) := (alwaysRefusing refusal false "", alwaysRefusing refusal true "")
    let tagged (tags : List String) := failedAt place { unexpected := refusal.message, expected := tags }
    let gives (label : String) (expected : Option Points.Refusal) (plain asked : ParserState) :
        ControlM Unit :=
      record s!"{refusal.tag}, {label}" do
        unless refusalOf? plain asked == expected do throwError "{repr (refusalOf? plain asked)}"
    gives "as it is" (some refusal) plain asked
    gives "without its tag" none plain plain
    gives "with its tag twice" none plain (tagged [refusal.tag, refusal.tag])
    gives "with another thing expected" none plain (tagged [refusal.tag, "term"])
    gives "of another version" none plain (tagged [refusal.tag.replace "/1 " "/2 "])
    gives "with more after its tag" none plain (tagged [refusal.tag ++ " "])
    gives "of a tag that is cut off" none plain (tagged [(refusal.tag.dropEnd 1).toString])
    gives "with another field" none plain
      (tagged [refusal.tag.replace "\"start\"" "\"more\":0,\"start\""])
    gives "at another place than its own" none
      (failedAt 0 (refusal.error false)) (failedAt 0 (refusal.error true))
    gives "where the ordinary reading ends apart" none
      (failedAt (place + 1) (refusal.error false)) asked
    gives "where the converter's reading ends apart" none
      plain (failedAt (place + 1) (refusal.error true))
    gives "where the readings say different things" none
      (failedAt place { unexpected := "another fault" }) asked
    gives "where nothing is wrong" none (mkParserState "") asked
    let recovered (state : ParserState) :=
      { state with recoveredErrors := #[(0, .empty, { unexpected := "another fault" })] }
    gives "after another fault" none (recovered plain) (recovered asked)
    gives "after another fault in the converter's reading" none plain (recovered asked)
    for other in refusals do
      if other != refusal && other.place == refusal.place then
        gives s!"joined with {other.tag}" none plain
          (failedAt place ((refusal.error true).merge (other.error true)))
  -- In `a. b. c.` the second command begins at byte 3, and its point is byte 4.
  let cleaned (refusal : Points.Refusal) :=
    ({ text := "a. b. c." } : Draft).clean (alwaysRefusing refusal) 3 (grammarIsKnown := true)
  for (label, start, point) in [("before the command", 0, 1), ("at its sentence's start", 4, 4),
      ("before its sentence", 6, 4), ("at a byte that is none", 3, 5), ("after the text", 3, 8)] do
    record s!"a point {label}" do
      match cleaned { start, point, meaning := .final, endedSentence := true } with
      | .ok draft => throwError "it was deleted, which left `{draft.text}`"
      | .error fault => unless fault.byte == point do throwError "the fault is at byte {fault.byte}"
  record "a reader that never reads" do
    match cleaned { start := 3, point := 4, meaning := .final, endedSentence := true } with
    | .ok draft => throwError "it reads `{draft.text}`"
    -- One point is gone, so that byte 4 of what is left is byte 5 of what was given.
    | .error fault => unless fault.byte == 5 do throwError "the fault is at byte {fault.byte}"

end Arta.PeriodConversionControls
