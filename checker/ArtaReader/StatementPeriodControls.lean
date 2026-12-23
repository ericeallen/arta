import ArtaReader
import Mathlib.Data.Set.Defs

/-!
# Statement period controls (Arta v0.4.2, Lane P phase 1a)

Exercises the layout-delimited Lean statement reader, separated into:
1. Preservation controls (behavior unchanged from v0.4.1)
2. Whole-sentence final-period refusals at exact UTF-8 bytes
3. Proof-sentence parity (valid complete clean declarations first, then 1-byte dot insertion,
   including `arta.collectFailures = true` for every declaration)
4. Same-line refusals and all four standalone book-command pairs (separate vs. wrapped vs. joined
   at exact second-opener byte, verifying installed state before snapshot restoration)
5. 100,000-token scan exhaustion (isolated `sentenceEndChecked` and `lastTokenEndChecked` probes
   plus stable public parser interfaces)
6. Updated period-free diagnostics (all 10 sites + `Applications.lean:20`) and suggested spellings
7. Quotations in comments, formulas that own a `:=`, raw wording, and more than 256 segments
8. Wrapped text at each continuation indent (wrapped justifications at all continuation
   indents including `2.`, joined wrapped book commands at all continuation indents, and a
   large raw-wording parse)
9. Second commands joined to a wrapped command's last line (inline conclusion and inline statement
   margins on wrapped commands: all 16 join pairs cols 1–4 plus split forms, break-after-`c`,
   later-line own indentation, inline `WordFormulas`/`Definition`/`labelledConclusion`/`Theorem`,
   and wrapped joins onto `Throughout, we think of` / `Throughout, let`)
10. Known wrong readings, pinned until the wording rule refuses them:
    `KNOWN_WRONG_READINGS` pins the 10/16 parenthesized-quantifier joins and 18/28 inline-`let`
    joins that still silently switch active operations from `Nat.add` to `Nat.mul` and drop
    `Conjecture c`, turning RED on purpose when the in-sync wording rule begins refusing any of
    them (like Lane G's `KNOWN_WRONG_ACCEPTANCES`), alongside all 16+28 splits, all 6+10 refused
    joins, the unparenthesized control, and the excluded col-13 `let` split.
11. Proof-sentence layout position regressions (a sentence's margin is its line's, not its own):
    `Let x ∈ X` and `Choose` on later proof lines (flat, nested in a block, opening a scoped
    block, inside a `Case`, after a two-line sentence, and as a contained sentence),
    `ArtaReader/Almanac/Sets.lean:231-234` verbatim, `checkProofSegmentsInSentence` justification
    and same-line-dot coverage, contained-sentence wrapped-argument guards (formula and
    `Because`/`By` reasons wrapping an application's argument left of the sentence's first word),
    and `defineSentence` layout-position controls (`(2.3) Define ... to be the unique ...` with
    justification or construction block, `To prove that ..., Define` wrapping an argument left of
    `Define`, and flat `Define` regressions), leading-comment sibling trees and wrapped
    bindings, not regrouped by a comment (`Let`, `thus`, `Choose`, and wrapped bindings with comment vs
    equal-width spaces), and contained sentences that begin on a continuation line
    (`F132Composition` lines 41–43 and 48–53 shapes, wrapped formula/binding continuations
    between container and contained columns, `:=` at/left of container column refusal, and
    mid-line 736.1 parity).
13. The period check: a sentence's own lines, `In each case,` blocks, and the comment margin.
14. Period advice is given only where a reading confirms it (a `show … by` term,
    a lowercase block opener, an inner refusal that survives a reparse, and a contained or
    labelled sentence whose later justification ends in `1.`).

All reported check counts are derived dynamically from the executed checks.
-/

namespace Arta.StatementPeriodControls

open Lean Parser Elab Command Term Meta

/-- A lightweight type supporting scientific literals like `2.` and `1.5` without importing Mathlib `ℝ`. -/
structure SciVal where
  raw : Nat
  deriving DecidableEq

instance {n : Nat} : OfNat SciVal n where
  ofNat := ⟨n⟩

instance : OfScientific SciVal where
  ofScientific m _ _ := ⟨m⟩

instance : LE SciVal where
  le a b := a.raw ≤ b.raw

def SciVal.two : SciVal := 2
def SciVal.re (x : SciVal) : SciVal := x

theorem scival_or_inr_at (_k : SciVal) {a : SciVal} (h : a ≠ 2) : a = 2 ∨ a ≠ 2 := Or.inr h
theorem scival_eq_two_at (_k : SciVal) : (2 : SciVal) = 2 := rfl
theorem scival_exists_at (_k : SciVal) : ∃ x : SciVal, x = 2 := ⟨2, rfl⟩

/-- Binary predicate fixture for contained-sentence wrapped-argument controls. -/
def wrapPred (a b : Nat) : Prop := a = b

/-- Local mirror of `Arta.Almanac.Sets.IsSet` so `Sets.lean:231-234` runs verbatim without
importing Almanac modules. -/
class IsSet (X : Type*) : Prop
instance (X : Type*) : IsSet X := ⟨⟩
attribute [scoped phrase "X is a set"] IsSet

/-- Valid identification fixtures used by the controls for joined and same-line book commands. -/
structure IdA where
  val : Nat

structure IdB where
  val : Nat

instance : Coe IdA Nat := ⟨IdA.val⟩
instance : Coe IdB Nat := ⟨IdB.val⟩

theorem idA_inj : Function.Injective IdA.val :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg IdA.mk h

theorem idB_inj : Function.Injective IdB.val :=
  fun ⟨_⟩ ⟨_⟩ h => congrArg IdB.mk h

Definition embedding
  Let X, Y : Type
  Let f : X → Y
  X is an embedding of Y via f iff Function.Injective f

arta_identification embedding

Theorem idA_embed
  IdA is an embedding of Nat via IdA.val
Proof
  By idA_inj, Function.Injective IdA.val, as desired
    := idA_inj

Theorem idB_embed
  IdB is an embedding of Nat via IdB.val
Proof
  By idB_inj, Function.Injective IdB.val, as desired
    := idB_inj

/-- Own-lines fixture: a justification whose argument is a numeral and a dot, `r752_mkTrue 1.`,
a decimal point and no final period (the probe's `mkTrue`). -/
theorem r752_mkTrue {α : Type} (_ : α) : True := trivial

/-- Own-lines fixture: the existence and uniqueness a `Define … to be the unique …` block
proves, taking an argument so that its justification can end in `1.`. -/
theorem r752_uniqueZero {α : Type} (_ : α) :
    ∃ value : Nat, value = 0 ∧ ∀ other : Nat, other = 0 → other = value :=
  ⟨0, rfl, fun _ h ↦ h⟩

/-- Period-advice fixture: a conjunction from its first part, taking an
argument so that its justification can end in `1.`. -/
theorem r755_mkBoth {α : Type} (h : (0 : Nat) = 0) (_ : α) : (0 : Nat) = 0 ∧ True :=
  ⟨h, trivial⟩

def finalPeriodMsg : String := "Delete the final period. A sentence ends by layout."

/-! ### Dynamic check harness (counts derived from actual execution) -/

structure GroupStats where
  passed : Nat := 0
  failed : Nat := 0
  failures : Array String := #[]
  deriving Inhabited

abbrev CheckM := StateT GroupStats CommandElabM

private def recordCheck (label : String) (act : CommandElabM Unit) : CheckM Unit := do
  try
    act
    modify fun st => { st with passed := st.passed + 1 }
  catch e =>
    let msg ← e.toMessageData.toString
    modify fun st => {
      st with
      failed := st.failed + 1
      failures := st.failures.push s!"{label}: {msg}" }

private def runGroup (groupName : String) (body : CheckM Unit) : CommandElabM (String × GroupStats) := do
  let (_, st) ← body.run {}
  let total := st.passed + st.failed
  if st.failed == 0 then
    logInfo m!"PERIOD_CONTROLS_OK/{groupName} ({st.passed}/{total} checks passed)"
  else
    let details := "\n  ".intercalate st.failures.toList
    logError m!"PERIOD_CONTROLS_FAIL/{groupName} ({st.passed}/{total} passed, {st.failed} failed):\n  {details}"
  return (groupName, st)

/-! ### Parser & isolated command runners -/

/-- Run a parser on `input` from byte 0, requiring full consumption on success. -/
private def runParser (p : Parser) (input : String) (options : Options := {}) :
    CommandElabM (Except (String.Pos.Raw × String) (Syntax × String.Pos.Raw)) := do
  let env ← getEnv
  let ictx := Parser.mkInputContext input "<period-control>"
  let pmctx : Parser.ParserModuleContext := {
    env
    options
    currNamespace := ← getCurrNamespace
    openDecls := ← getOpenDecls }
  let fn := Parser.andthenFn Parser.whitespace p.fn
  let s := fn.run ictx pmctx (Parser.getTokenTable env) (Parser.mkParserState input)
  if let some (pos, _, err) := s.allErrors[0]? then
    return .error (pos, toString err)
  if !ictx.atEnd s.pos then
    return .error (s.pos, s!"unconsumed input at byte {s.pos.byteIdx}")
  return .ok (s.stxStack.back, s.pos)

/-- Parse and elaborate a sequence of commands in an isolated snapshot.
Returns `(loggedErrors, afterHookError?)`. When `runAfterOnError` is true, `after` runs BEFORE
the snapshot restores `env` and `scopes`, even when the commands failed, so callers can verify
that no state was installed on refusal. -/
private def runCommands (input : String) (options : Options := {})
    (after : CommandElabM Unit := pure ()) (includeWarnings : Bool := false)
    (runAfterOnError : Bool := false) :
    CommandElabM (Array (Option String.Pos.Raw × String) × Option String) := do
  let savedEnv ← getEnv
  let savedScopes ← getScopes
  let savedMsgs ← modifyGet fun st => (st.messages, { st with messages := {} })
  try
    let ictx := Parser.mkInputContext input "<period-control>"
    let afterErr? ←
      withReader (fun ctx => { ctx with fileName := ictx.fileName, fileMap := ictx.fileMap }) do
        modify fun st => { st with scopes := st.scopes.map fun sc => { sc with opts := options } }
        let mut pstate : Parser.ModuleParserState := {}
        let mut fuel := 200
        while fuel > 0 do
          fuel := fuel - 1
          let env ← getEnv
          let scope ← getScope
          let pmctx : Parser.ParserModuleContext := {
            env
            options := options
            currNamespace := scope.currNamespace
            openDecls := scope.openDecls }
          let (stx, nextPstate, msgs) := Parser.parseCommand ictx pmctx pstate {}
          for m in msgs.toList do
            modify fun st => { st with messages := st.messages.add m }
          if Parser.isTerminalCommand stx then
            break
          if !msgs.hasErrors then
            try
              elabCommandTopLevel stx
            catch e =>
              logErrorAt (← getRef) (← e.toMessageData.toString)
          pstate := nextPstate
          if msgs.hasErrors then
            break
        let msgsBeforeAfter := (← get).messages
        if runAfterOnError || !msgsBeforeAfter.hasErrors then
          try
            after
            pure none
          catch e =>
            pure (some (← e.toMessageData.toString))
        else
          pure none
    let msgs := (← get).messages
    let mut errs : Array (Option String.Pos.Raw × String) := #[]
    for m in msgs.toList do
      if m.severity == .error || (includeWarnings && m.severity == .warning) then
        let pos? := some (ictx.fileMap.ofPosition m.pos)
        errs := errs.push (pos?, ← m.data.toString)
    return (errs, afterErr?)
  finally
    setEnv savedEnv
    modify fun st => { st with scopes := savedScopes, messages := savedMsgs }

private def expectParserOk (label : String) (p : Parser) (input : String)
    (check : Syntax → CommandElabM Unit := fun _ => pure ()) : CheckM Unit :=
  recordCheck label do
    match ← runParser p input with
    | .ok (stx, _) => check stx
    | .error (pos, msg) =>
      throwError "expected parse to succeed, failed at byte {pos.byteIdx}: {msg}"

private def expectCatOk (label : String) (cat : Name) (input : String)
    (check : Syntax → CommandElabM Unit := fun _ => pure ()) : CheckM Unit :=
  expectParserOk label (Parser.categoryParser cat 0) input check

private def expectParserRefusal (label : String) (p : Parser) (input : String)
    (expectedSubstr : String) (expectedByte? : Option Nat := none)
    (forbiddenSubstr? : Option String := none) (options : Options := {}) : CheckM Unit :=
  recordCheck label do
    match ← runParser p input options with
    | .ok _ =>
      throwError "expected refusal (`{expectedSubstr}`), but parse succeeded"
    | .error (pos, msg) =>
      unless (msg.splitOn expectedSubstr).length > 1 do
        throwError "expected `{expectedSubstr}` in `{msg}` (at byte {pos.byteIdx})"
      if let some forb := forbiddenSubstr? then
        if (msg.splitOn forb).length > 1 then
          throwError "diagnostic must not contain `{forb}`, got `{msg}`"
      if let some b := expectedByte? then
        unless pos.byteIdx == b do
          throwError "expected refusal at byte {b}, got byte {pos.byteIdx} (`{msg}`)"

private def expectCatRefusal (label : String) (cat : Name) (input : String)
    (expectedSubstr : String) (expectedByte? : Option Nat := none)
    (forbiddenSubstr? : Option String := none) (options : Options := {}) : CheckM Unit :=
  expectParserRefusal label (Parser.categoryParser cat 0) input expectedSubstr expectedByte?
    forbiddenSubstr? options

private def expectCmdOk (label : String) (input : String) (options : Options := {})
    (after : CommandElabM Unit := pure ()) : CheckM Unit :=
  recordCheck label do
    let (errs, afterErr?) ← runCommands input options after
    unless errs.isEmpty do
      let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
      throwError "expected commands to succeed, got errors:\n  {rendered}"
    if let some ae := afterErr? then
      throwError "post-state check failed: {ae}"

private def expectCmdRefusal (label : String) (input : String) (expectedSubstr : String)
    (expectedByte? : Option Nat := none) (forbiddenSubstr? : Option String := none)
    (options : Options := {}) (after : CommandElabM Unit := pure ())
    (includeWarnings : Bool := false) : CheckM Unit :=
  recordCheck label do
    let (errs, afterErr?) ← runCommands input options after includeWarnings (runAfterOnError := true)
    if errs.isEmpty then
      throwError "expected command refusal (`{expectedSubstr}`), but succeeded"
    let matched := errs.find? fun (_, msg) =>
      expectedSubstr.isEmpty || (msg.splitOn expectedSubstr).length > 1
    match matched with
    | none =>
      let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
      throwError "expected `{expectedSubstr}`, got:\n  {rendered}"
    | some (pos?, msg) =>
      if let some forb := forbiddenSubstr? then
        if (msg.splitOn forb).length > 1 then
          throwError "diagnostic must not contain `{forb}`, got `{msg}`"
      if let some b := expectedByte? then
        match pos? with
        | some pos =>
          unless pos.byteIdx == b do
            throwError "expected refusal at byte {b}, got byte {pos.byteIdx} (`{msg}`)"
        | none =>
          throwError "expected refusal at byte {b}, got no position (`{msg}`)"
    if let some ae := afterErr? then
      throwError "post-refusal state check failed: {ae}"

/-- Verify a complete clean declaration elaborates cleanly, then insert ONE `.` at the split
point between `pre` and `post` and assert `finalPeriodMsg` at exact byte `pre.utf8ByteSize`
in both default mode and `arta.collectFailures = true` mode. -/
private def expectCleanThenDot (label : String) (pre post : String) : CheckM Unit := do
  let clean := pre ++ post
  let dotted := pre ++ "." ++ post
  let dotByte := pre.utf8ByteSize
  expectCmdOk (label ++ "_clean") clean
  expectCmdRefusal (label ++ "_dot") dotted finalPeriodMsg (some dotByte)
  let collectOpts := Options.empty.setBool `arta.collectFailures true
  expectCmdRefusal (label ++ "_collect_dot") dotted finalPeriodMsg (some dotByte)
    (options := collectOpts) (includeWarnings := true)

private def indentSpaces (n : Nat) : String :=
  String.join (List.replicate n " ")

/-- Byte index of the last ASCII `.` in `s`. -/
private def lastDotByte (s : String) : Nat :=
  let bytes := s.toUTF8
  Id.run do
    let mut found := 0
    for i in [:bytes.size] do
      if bytes[i]! == '.'.toUInt8 then found := i
    return found

/-- Byte index of the first ASCII `.` in `s`. -/
private def firstDotByte (s : String) : Nat :=
  let bytes := s.toUTF8
  Id.run do
    for i in [:bytes.size] do
      if bytes[i]! == '.'.toUInt8 then return i
    return 0

/-- Byte index of the first occurrence of `needle` in `haystack`. -/
private def substrByte (haystack needle : String) : Nat :=
  match haystack.splitOn needle with
  | pre :: _ :: _ => pre.utf8ByteSize
  | _ => 0

/-- Byte index of the second occurrence of `needle` in `haystack`. -/
private def secondSubstrByte (haystack needle : String) : Nat :=
  match haystack.splitOn needle with
  | pre1 :: pre2 :: _ :: _ => pre1.utf8ByteSize + needle.utf8ByteSize + pre2.utf8ByteSize
  | _ => 0

/-! ### 1. Preservation controls (behavior preserved from v0.4.1) -/

private def groupPreservation : CheckM Unit := do
  -- Plain Lean `theorem` with tactics (including `have a : SciVal := 2.`) is unaffected.
  expectCmdOk "lean_tactics_inside_by_unaffected"
    "theorem lean_by_ok (x : SciVal) (h : x = 2.) : x = 2. := by\n  have a : SciVal := 2.\n  let _ := a\n  exact h\n"

  -- Doc comment stops a sentence; tab indentation is refused by Lean.
  expectCatRefusal "doc_comment_stops_sentence" `arta_conclusion
    "Then (1 : Nat) +\n  /-- doc comment -/\n  2 = 3"
    "unexpected end of input" (some 16)
  expectCmdRefusal "tab_refused"
    "Theorem tab_ok\n\tLet x ∈ Nat\n\tThen x =\n\t\tx\nProof\n\tThen x = x, as desired\n\t\t:= rfl\n"
    "tabs are not allowed" (some 15)

  -- Ordinary block comment continues a sentence; dedent stops a sentence.
  expectCatOk "block_comment_continuation" `arta_conclusion
    "Then (1 : Nat) + /- block comment -/\n  2 = 3"
  expectCmdOk "dedent_and_siblings"
    "Theorem dedent_ok\n    Let x ∈ Nat\n    Then x =\n      x\nProof\n  Then x = x, as desired\n    := rfl\n"

/-! ### 2. Accepted period-free forms, type preservation, bare names, quotations, `:=` inside formulas -/

private def groupAcceptedForms : CheckM Unit := do
  -- Starter theorem without periods.
  expectCmdOk "starter"
    "Theorem reflexive\n  Let n ∈ Nat\n  Then n = n\nProof\n  Then n = n, as desired\n    := rfl\n"

  -- Final numeral, projection, multibyte UTF-8, trailing comments, exact `isDefEq` type check.
  expectCmdOk "numeral_proj_type"
    "Theorem numeral_proj\n  Let x : Nat × Nat\n  Let α : Nat -- trailing comment.\n  Suppose x.1 = 2 /- block comment. -/\n  Then x.1 = 2 ∧ α = α\nProof\n  Then x.1 = 2 ∧ α = α, as desired\n    := ⟨this, rfl⟩\n"
    (after := do
      let env ← getEnv
      let some info := env.find? `Arta.StatementPeriodControls.numeral_proj
        | throwError "missing numeral_proj"
      liftTermElabM do
        let expected ← Term.elabType (← `(∀ (x : Nat × Nat) (α : Nat), x.1 = 2 → x.1 = 2 ∧ α = α))
        unless ← Meta.isDefEq info.type expected do
          throwError "type mismatch: got {info.type}, expected {expected}")

  -- Slot boundaries: `Suppose a, b, and c`, existential with inner `such that`, wrapped continuation.
  expectCmdOk "slot_boundaries"
    "Theorem slot_ok\n  Let a, b, c : Prop\n  Suppose a, b, and c\n  Suppose there exists x : Nat\n    such that x = 2\n  Then a ∧ b ∧ c\nProof\n  Then a ∧ b ∧ c, as desired\n    := ⟨‹a›, ‹b›, ‹c›⟩\n"
    (after := do
      let env ← getEnv
      let some info := env.find? `Arta.StatementPeriodControls.slot_ok
        | throwError "missing slot_ok"
      liftTermElabM do
        let expected ← Term.elabType
          (← `(∀ (a b c : Prop), a → b → c → (∃ x : Nat, x = 2) → a ∧ b ∧ c))
        unless ← Meta.isDefEq info.type expected do
          throwError "slot_ok type mismatch: got {info.type}, expected {expected}")

  -- Verify `Arta.Preamble.period` and `periodFn` are retired.
  recordCheck "period_retired" do
    let env ← getEnv
    if env.contains `Arta.Preamble.period || env.contains `Arta.Preamble.periodFn then
      throwError "Arta.Preamble.period / periodFn must be removed"

  -- Projections (`x.1`, `h.1.2`), qualified names (`SciVal.two`), decimals (`1.5`), string dots.
  expectCmdOk "dots_kept_inside_terms"
    "Theorem inner_dots_ok\n  Let x : SciVal × SciVal\n  Let h : (Nat × Nat) × Nat\n  Let s : String\n  Suppose x.1 = (1.5 : SciVal), h.1.2 = 0, and s = \"a.b.\"\n  Then x.1 = (1.5 : SciVal) ∧ SciVal.two = 2 ∧ h.1.2 = 0\nProof\n  Then x.1 = (1.5 : SciVal) ∧ SciVal.two = 2 ∧ h.1.2 = 0, as desired\n    := ⟨‹x.1 = (1.5 : SciVal)›, rfl, ‹h.1.2 = 0›⟩\n"

  -- Bare final name at newline, at EOF, and before a trailing comment.
  for (lbl, src) in [("bare_eof", "Let x, y"), ("bare_nl", "Let x, y\n"),
      ("bare_comment", "Let x, y -- trailing")] do
    expectCatOk lbl `arta_preamble_sentence src fun stx => do
      let items ← liftTermElabM <| Preamble.sentenceItems stx
      let names := items.filterMap fun
        | .typed id none => some id.getId
        | _ => none
      unless names == #[`x, `y] do
        throwError "expected untyped names #[x, y], got {names}"

  -- Labelled conclusion with trailing comments and cache reset.
  expectCmdOk "labelled_trailing_comment"
    "Theorem labelled_ok\n  Let x, y ∈ Nat\n  Then (a) x = x, and (b) y = y -- trailing comment\nProof of (a)\n  Then x = x, as desired\n    := rfl\nProof of (b)\n  Then y = y, as desired\n    := rfl\n"
  expectCmdOk "labelled_iff_trailing_comment"
    "Theorem labelled_iff_ok\n  Let x, y ∈ Nat\n  Then x = x ∧ y = y iff (a) x = x, and (b) y = y -- trailing comment\nProof\n  Then x = x ∧ y = y ↔ (x = x ∧ y = y), as desired\n    := Iff.rfl\n"

  -- Formula-internal `let … := …` positive controls (F049AppendixA.lean:69-73 shape).
  expectCmdOk "r2_f9_let_in_conclusion"
    "Theorem let_in_conclusion\n  Let n ∈ Nat\n  Then let u := n + 1\n       let g := u + 1\n       let w := g + 1\n       w = n + 3\nProof\n  Then let u := n + 1; let g := u + 1; let w := g + 1; w = n + 3, as desired\n    := by omega\n"
  expectCmdOk "r2_f9_let_in_proof_and_noted"
    "Theorem let_in_proof\n  Let n ∈ Nat\n  Note that let u := n + 1; u = n + 1\n    := rfl\n  Then n = n\nProof\n  We have let u := n + 1; u = n + 1\n    := rfl\n  We have let v := n + 2; v = n + 2 := rfl\n  Then n = n, as desired\n    := rfl\n"

  -- Noted fact with and without name, deeper-line and inline `:=`.
  expectCmdOk "noted_fact_ok"
    "Theorem noted_ok\n  Let n ∈ Nat\n  Suppose n = n, and call this h\n  By h, n = n, and call this hn\n    := h\n  Note that n = n := rfl\n  Then n = n\nProof\n  Then n = n, as desired\n    := rfl\n"

  -- Structure sentence (`withLineStart`) with aligned `such that`, with and without preceding `Let`.
  expectCmdOk "structure_no_let"
    "Definition mag_no_let\n  A trivial magma is a set M\n  such that\n    (triv) ∀ x : M, x = x\n"
  expectCmdOk "structure_with_let"
    "Definition mag_with_let\n  Let α : Type\n  A tagged magma over α is a set M\n  such that\n    (triv) ∀ x : M, x = x\n"

  -- `such that` left of its sentence: accepted at any column but zero, where a line begins an item.
  -- The Definition states only the aligned case (its note `[^suchthat-column]`).
  expectCmdOk "structure_such_that_left"
    "Definition mag_left\n    A left magma is a set M\n such that\n    (triv) ∀ x : M, x = x\n"
  let suchAtZero := "Definition mag_zero\n    A zero magma is a set M\n"
  expectCmdRefusal "structure_such_that_column_zero"
    (suchAtZero ++ "such that\n    (triv) ∀ x : M, x = x\n") "unexpected identifier; expected"
    (some suchAtZero.utf8ByteSize)

  -- Definition forms without periods.
  expectCmdOk "def_explicit_property_recursion"
    "Definition d_exp\n  Let n ∈ Nat\n  Define inc_ctrl(n) = n + 1\n\nDefinition d_prop\n  Let n ∈ Nat\n  n is zero_ctrl iff n = 0\n\nDefinition d_rec\n  Define dbl_ctrl by\n    dbl_ctrl 0 = 0,\n    dbl_ctrl (n + 1) = dbl_ctrl n + 2\n"

  -- Independent statement checker (`StatementCheck`) on period-free statements with `notedSentence`
  -- (`notedFactOf` child index 3 after removing `period`).
  expectCmdOk "statement_check_noted"
    "Theorem sc_noted_ok\n  Let n ∈ Nat\n  Suppose n = n, and call this h\n  By h, n = n, and call this hn\n    := h\n  Then n = n\nProof\n  By h, n = n, as desired\n    := h\n"
    (after := do
      let env ← getEnv
      let some info := env.find? `Arta.StatementPeriodControls.sc_noted_ok
        | throwError "missing sc_noted_ok"
      liftTermElabM do
        let expected ← Term.elabType (← `(∀ n : Nat, n = n → n = n))
        unless ← Meta.isDefEq info.type expected do
          throwError "sc_noted_ok type mismatch: got {info.type}")
  expectCatOk "noted_fact_of_child3" `arta_preamble_sentence
    "By h, n = n, and call this hn\n  := h" fun stx => do
      let fact ← liftTermElabM <| Preamble.notedFactOf stx
      unless fact.justification?.isSome && fact.name?.map (·.getId) == some `hn do
        throwError "expected justification and name `hn`"

  -- Mathematical dots inside tokens in `adoptApplication` wording.
  expectCmdOk "adopt_app_inner_dot"
    "section\narta_application Nat.add \"Nat.add\"\nThroughout, we apply Nat.add\nend\n"

  -- Inline syntax quotations bypass layout bounds (`c.quotDepth > 0`).
  expectCmdOk "syntax_quotations"
    "open Lean in\ndef testQuots : MacroM (Array Syntax) := do\n  let s1 ← `(arta_preamble_sentence| Let x : Nat)\n  let s1b ← `(arta_preamble_sentence| Let x : Nat and y : Nat)\n  let s2 ← `(arta_preamble_sentence| Let x, y)\n  let s3 ← `(arta_conclusion| Then x = x)\n  let s4 ← `(tactic| Let x ∈ S)\n  return #[s1.raw, s1b.raw, s2.raw, s3.raw, s4.raw]\n"

/-! ### 3. Whole-sentence final-period refusals at exact UTF-8 byte -/

private def groupFinalPeriodRefusals : CheckM Unit := do
  let catCases : List (String × Name × String) := [
    ("let_dot", `arta_preamble_sentence, "Let x : Nat."),
    ("let_bare_dot", `arta_preamble_sentence, "Let x, y."),
    ("suppose_num_dot", `arta_preamble_sentence, "Suppose x = 2."),
    ("suppose_proj_dot", `arta_preamble_sentence, "Suppose x = x.1."),
    ("suppose_re_dot", `arta_preamble_sentence, "Suppose z.re = z.re."),
    ("suppose_unicode_dot", `arta_preamble_sentence, "Suppose α = β."),
    ("concl_then_dot", `arta_conclusion, "Then x = 2."),
    ("concl_bare_dot", `arta_conclusion, "x = 2."),
    ("concl_proj_dot", `arta_conclusion, "Then x.1 = y.1."),
    ("concl_chained_proj_dot", `arta_conclusion, "Then h.1.2 = h.1.2."),
    ("concl_double_dot", `arta_conclusion, "Then x.1.."),
    ("concl_labelled_dot", `arta_conclusion, "Then (a) x = x, and (b) y = y."),
    ("concl_conv_dot", `arta_conclusion, "Then, under total real division, x = x."),
    ("concl_under_dot", `arta_conclusion, "Under total real division, x = x."),
    ("noted_bare_dot", `arta_preamble_sentence, "Note that x = 2."),
    ("noted_before_deeper_just", `arta_preamble_sentence, "By h, x = 2.\n  := h"),
    ("noted_named_before_deeper_just", `arta_preamble_sentence, "By h, x = 2, and call this hx.\n  := h"),
    ("noted_before_inline_just", `arta_preamble_sentence, "Note that x = 2. := h"),
    ("noted_named_before_inline_just", `arta_preamble_sentence, "Note that x = 2, and call this hx. := h"),
    ("def_explicit_dot", `arta_defining_sentence, "Define f(x) = x + 1."),
    ("def_formula_dot", `arta_defining_sentence, "Define f x : Nat → Nat by f x y = x + y."),
    ("def_property_dot", `arta_defining_sentence, "x is good iff x = 2."),
    ("def_unique_dot", `arta_defining_sentence, "Define u to be the unique y : Nat such that y = 2."),
    ("def_recursion_dot", `arta_defining_sentence, "Define f by f 0 = 0."),
    ("def_inductive_dot", `arta_defining_sentence, "The n ∈ Nat such that n is P form the smallest set such that (base) 0 is P.")
  ]
  for (lbl, cat, src) in catCases do
    expectCatRefusal lbl cat src finalPeriodMsg (some (lastDotByte src))

  -- Trailing comments containing dots must still report the code dot before the comment.
  let c1 := "Then x = 2. -- trailing comment."
  expectCatRefusal "dot_before_line_comment" `arta_conclusion c1 finalPeriodMsg (some (firstDotByte c1))
  let c2 := "Then x = 2. /- nested /- block. -/ comment. -/"
  expectCatRefusal "dot_before_nested_comment" `arta_conclusion c2 finalPeriodMsg (some (firstDotByte c2))

  -- Structure sentence (`withLineStart`) dotted with and without preceding `Let`.
  expectCleanThenDot "structure_dot_no_let"
    "Definition mag_bad1\n  A bad magma is a set M\n  such that\n    (triv) ∀ x : M, x = x" "\n"
  expectCleanThenDot "structure_dot_with_let"
    "Definition mag_bad2\n  Let α : Type\n  A bad tagged magma over α is a set M\n  such that\n    (triv) ∀ x : M, x = x" "\n"
  expectCleanThenDot "structure_dot_on_let"
    "Definition mag_bad3\n  Let α : Type" "\n  A bad let magma over α is a set M\n  such that\n    (triv) ∀ x : M, x = x\n"

  -- Standalone book commands with final period (each clean form verified first).
  expectCleanThenDot "throughout_dot"
    "section\nThroughout, let x : Nat" "\nend\n"
  expectCleanThenDot "adopt_id_dot"
    "section\nThroughout, we think of IdA as an embedding of Nat" "\nend\n"
  expectCleanThenDot "adopt_app_dot"
    "section\narta_application Nat.add \"sum ctrl\"\nThroughout, we apply sum ctrl" "\nend\n"
  expectCleanThenDot "adaptor_dot"
    "section\nTheorem 3.8 c_khot (cited: KhotNaor2009, Theorem 3.8)\n  0 = 0\nTheorem thm_5_1\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\nTheorem 3.8 of KhotNaor2009 is proved by thm_5_1" "\nend\n"
  let b5 := "Theorem 3.8 of KhotNaor2009 is proved by Theorem 8.17(b).\n"
  expectCmdRefusal "adaptor_num_dot" b5 finalPeriodMsg (some (lastDotByte b5))

/-! ### 4. Proof parity (every declaration verified clean first, then 1-byte dot inserted) -/

private def groupProofParity : CheckM Unit := do
  -- 1. Deeper justification with scientific literal `2.` (normal + `arta.collectFailures`).
  expectCleanThenDot "proof_deeper_just_2dot"
    "Theorem pf_deeper_just\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then x = 2 ∧ x = 2\nProof\n  By h, x = 2"
    "\n    := h\n  Then x = 2 ∧ x = 2, as desired\n    := ⟨this, this⟩\n"

  -- 2. Inline justification with scientific literal `2.` (normal + `arta.collectFailures`).
  expectCleanThenDot "proof_inline_just_2dot"
    "Theorem pf_inline_just\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then x = 2 ∧ x = 2\nProof\n  By h, x = 2"
    " := h\n  Then x = 2 ∧ x = 2, as desired\n    := ⟨this, this⟩\n"

  -- 3. Ending `, as desired.` before deeper justification.
  expectCleanThenDot "proof_desired_dot"
    "Theorem pf_desired_dot\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then x = 2\nProof\n  By h, x = 2, as desired"
    "\n    := h\n"

  -- 4. Qualified name `SciVal.two.`.
  expectCleanThenDot "proof_qual_dot"
    "Theorem pf_qual_dot\n  Let x : SciVal\n  Suppose x = SciVal.two, and call this h\n  Then x = SciVal.two ∧ x = SciVal.two\nProof\n  By h, x = SciVal.two"
    "\n    := h\n  Then x = SciVal.two ∧ x = SciVal.two, as desired\n    := ⟨this, this⟩\n"

  -- 5. Projection `x.1.`.
  expectCleanThenDot "proof_proj_dot"
    "Theorem pf_proj_dot\n  Let x : SciVal × SciVal\n  Suppose x.1 = 2, and call this h\n  Then x.1 = x.1 ∧ x.1 = 2\nProof\n  We have x.1 = x.1"
    "\n    := rfl\n  By h, x.1 = x.1 ∧ x.1 = 2, as desired\n    := ⟨this, h⟩\n"

  -- 6. Justified chain links: dot ONLY on second link `= 2.` (indented & aligned) and on first link.
  expectCleanThenDot "proof_chain_link2_dot"
    "Theorem pf_chain_link2\n  Let x : SciVal\n  Suppose x ≤ 2, and call this h1\n  Then x ≤ 2\nProof\n  By h1, x ≤ 2\n    := h1\n    = 2"
    "\n      := rfl\n"
  expectCleanThenDot "proof_chain_link2_aligned_dot"
    "Theorem pf_chain_link2_aligned\n  Let x : SciVal\n  Suppose x ≤ 2, and call this h1\n  Then x ≤ 2\nProof\n  By h1, x ≤ 2\n         := h1\n       = 2"
    "\n         := rfl\n"
  expectCleanThenDot "proof_chain_link1_dot"
    "Theorem pf_chain_link1\n  Let x, y : SciVal\n  Suppose x = 2, and call this h1\n  Suppose 2 = y, and call this h2\n  Then x = y\nProof\n  By h1, x = 2"
    "\n    := h1\n    = y, using h2\n      := h2\n"

  -- 7. Consequence dot (`which implies 2 = x.`).
  expectCleanThenDot "proof_consequence_dot"
    "Theorem pf_consequence_dot\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then 2 = x\nProof\n  By h, x = 2\n    := h\n    which implies 2 = x"
    "\n      := this.symm\n"

  -- 8. Scoped-block openers (`We claim`, `Case` inside `We consider the cases`, `First suppose`,
  -- nested body dot) — EVERY clean declaration verified first!
  expectCleanThenDot "scoped_we_claim_dot"
    "Theorem sc_we_claim\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then x = 2\nProof\n  We claim that x = 2"
    "\n    By h, x = 2, as desired\n      := h\n  Then x = 2, as desired\n    := this\n"
  expectCleanThenDot "scoped_case_dot"
    "Theorem sc_case\n  Let x : SciVal\n  Then x = 2 ∨ x ≠ 2\nProof\n  We consider the cases x = 2 and x ≠ 2\n    := Classical.em (x = 2)\n  Case x = 2"
    "\n    Then x = 2 ∨ x ≠ 2, as desired\n      := Or.inl this\n  Case x ≠ 2\n    Then x = 2 ∨ x ≠ 2, as desired\n      := Or.inr this\n"
  expectCleanThenDot "scoped_suppose_dot"
    "Theorem sc_suppose\n  Let x : SciVal\n  Then x = 2 ↔ x = 2\nProof\n  First suppose x = 2"
    "\n    Then x = 2, as desired\n      := this\n  Conversely, suppose x = 2\n    Then x = 2, as desired\n      := this\n"
  expectCleanThenDot "scoped_nested_body_dot"
    "Theorem sc_nested_dot\n  Let x : SciVal\n  Suppose x = 2, and call this h\n  Then x = 2\nProof\n  We claim that x = 2\n    By h, x = 2, as desired"
    "\n      := h\n  Then x = 2, as desired\n    := this\n"

  -- 9. Formula-internal `let … := …` + trailing dot before justification `:=`.
  let letDot := "We have let u := (2 : SciVal); u = 2. := rfl"
  expectParserRefusal "proof_let_then_dot_inline_just" Arta.proofSentence letDot finalPeriodMsg
    (some (lastDotByte letDot))

  -- 10. Non-claim justified proof forms through `Arta.proofSentence`.
  let nonClaimCases : List (String × String) := [
    ("pf_suppose_inline", "Suppose x = 2. := h"),
    ("pf_suppose_deeper", "Suppose x = 2.\n  := h"),
    ("pf_wlog_inline", "Without loss of generality, suppose x = 2. := h"),
    ("pf_wlog_deeper", "Without loss of generality, suppose x = 2.\n  := h"),
    ("pf_take_inline", "Take 2. := h"),
    ("pf_take_deeper", "Take 2.\n  := h"),
    ("pf_suffices_inline", "It suffices to show x = 2. := h"),
    ("pf_suffices_deeper", "It suffices to show x = 2.\n  := h"),
    ("pf_choose_inline", "Choose y such that y = 2. := h"),
    ("pf_choose_deeper", "Choose y such that y = 2.\n  := h"),
    ("pf_let_such_that_inline", "Let y ∈ S such that y = 2. := h")
  ]
  for (lbl, src) in nonClaimCases do
    expectParserRefusal lbl Arta.proofSentence src finalPeriodMsg (some (lastDotByte src))

  -- 11. Nested `To prove that …` and standalone `We claim` / `Case` without block.
  let sc5 := "To prove that x = 2, we have x = 2. := h"
  expectParserRefusal "nested_to_prove_dot" Arta.proofSentence sc5 finalPeriodMsg
    (some (firstDotByte sc5))
  let sc6 := "We claim that x = 2."
  expectParserRefusal "standalone_we_claim_dot" Arta.proofSentence sc6 finalPeriodMsg
    (some (firstDotByte sc6))
  let sc7 := "Case x = 2."
  expectParserRefusal "standalone_case_dot" Arta.proofSentence sc7 finalPeriodMsg
    (some (firstDotByte sc7))

/-! ### 5. Same-line refusals & all four book-command pairs with installed-state checks -/

private def groupSameLineAndJoined : CheckM Unit := do
  -- Same-line statement & proof sentences: refuse at separator, request a new line.
  let sl1 := "Let x : Nat. Then x = x"
  expectCatRefusal "same_line_cat_let" `arta_preamble_sentence sl1 "new line"
    (some (firstDotByte sl1)) (some "Delete the final period")
  let sl2 := "Theorem sl_decl\n  Let x : Nat. Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"
  expectCmdRefusal "same_line_decl_let" sl2 "new line"
    (some (firstDotByte sl2)) (some "Delete the final period")
  expectCmdOk "same_line_fixed_newline"
    "Theorem sl_decl_ok\n  Let x : Nat\n  Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"
  expectCmdRefusal "undotted_joined_fails_elab"
    "Theorem sl_undotted\n  Let x : Nat Then x = x\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
    "Function expected"
  let sl3 := "Suppose x = 2. Then x = 2"
  expectCatRefusal "same_line_cat_suppose_2dot" `arta_preamble_sentence sl3 "new line"
    (some (firstDotByte sl3)) (some "Delete the final period")
  let sl4 := "Let x : Nat. Then x = x"
  expectParserRefusal "same_line_proof_let" Arta.proofSentence sl4 "new line"
    (some (firstDotByte sl4)) (some "Delete the final period")
  let sl5 := "Suppose x = 2. Then x = 2"
  expectParserRefusal "same_line_proof_suppose_2dot" Arta.proofSentence sl5 "new line"
    (some (firstDotByte sl5)) (some "Delete the final period")

  -- Pair 1: `Throughout` — compare separate vs. wrapped effects, and joined refusal + unchanged state.
  let baseVars := (← getScope).varDecls.size
  expectCmdOk "pair1_throughout_separate"
    "Throughout, let x : Nat and y : Nat\nThroughout, let z : Nat\nTheorem th_sep\n  x + y + z = x + y + z\nProof\n  Then x + y + z = x + y + z, as desired\n    := rfl\n"
    (after := do
      let count := (← getScope).varDecls.size
      unless count == baseVars + 3 do
        throwError "expected 3 standing vars installed, got {count - baseVars}")
  expectCmdOk "pair1_throughout_wrapped"
    "Throughout, let x : Nat\n  and y : Nat\nThroughout, let z : Nat\nTheorem th_wrap\n  x + y + z = x + y + z\nProof\n  Then x + y + z = x + y + z, as desired\n    := rfl\n"
    (after := do
      let count := (← getScope).varDecls.size
      unless count == baseVars + 3 do
        throwError "expected wrapped pair to match separate (3 vars), got {count - baseVars}")
  let jc1 := "Throughout, let x : Nat and y : Nat Throughout, let z : Nat\n"
  expectCmdRefusal "pair1_throughout_joined" jc1
    (Layout.joinedCommandMessage "Throughout")
    (some (secondSubstrByte jc1 "Throughout"))
    (after := do
      let count := (← getScope).varDecls.size
      unless count == baseVars do
        throwError "joined Throughout leaked standing vars: {count - baseVars}")

  -- Pair 2: `adoptApplication` — real registrations, separate vs. wrapped, joined + unchanged state.
  let appSetup := "arta_application Nat.add \"sum pair\"\narta_application Nat.mul \"prod pair\"\n"
  expectCmdOk "pair2_application_separate"
    (appSetup ++ "Throughout, we apply sum pair\nThroughout, we apply prod pair\n")
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act == #[`Nat.add, `Nat.mul] do
        throwError "expected #[Nat.add, Nat.mul], got {act}")
  expectCmdOk "pair2_application_wrapped"
    (appSetup ++ "Throughout, we apply\n  sum pair\nThroughout, we apply\n  prod pair\n")
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act == #[`Nat.add, `Nat.mul] do
        throwError "expected wrapped app pair to match separate (#[Nat.add, Nat.mul]), got {act}")
  let jc2 := appSetup ++ "Throughout, we apply sum pair Throughout, we apply prod pair\n"
  expectCmdRefusal "pair2_application_joined" jc2
    (Layout.joinedCommandMessage "Throughout")
    (some (secondSubstrByte jc2 "Throughout"))
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act.isEmpty do
        throwError "joined adoptApplication leaked active ops: {act}")

  -- Pair 3: `adoptIdentification` — real registered relation & proved instances, separate vs. wrapped, joined + unchanged state.
  let expectedIds := #[`Arta.StatementPeriodControls.idA_embed, `Arta.StatementPeriodControls.idB_embed]
  expectCmdOk "pair3_identification_separate"
    "Throughout, we think of IdA as an embedding of Nat\nThroughout, we think of IdB as an embedding of Nat\n"
    (after := do
      let adopted := (Arta.Identification.adoptedInScope.getState (← getEnv)).map (·.convention)
      unless adopted == expectedIds do
        throwError "expected {expectedIds}, got {adopted}")
  expectCmdOk "pair3_identification_wrapped"
    "Throughout, we think of IdA as\n  an embedding of Nat\nThroughout, we think of IdB as\n  an embedding of Nat\n"
    (after := do
      let adopted := (Arta.Identification.adoptedInScope.getState (← getEnv)).map (·.convention)
      unless adopted == expectedIds do
        throwError "expected wrapped identification pair to match separate ({expectedIds}), got {adopted}")
  let jc3 := "Throughout, we think of IdA as an embedding of Nat Throughout, we think of IdB as an embedding of Nat\n"
  expectCmdRefusal "pair3_identification_joined" jc3
    (Layout.joinedCommandMessage "Throughout")
    (some (secondSubstrByte jc3 "Throughout"))
    (after := do
      let adopted := Arta.Identification.adoptedInScope.getState (← getEnv)
      unless adopted.isEmpty do
        throwError "joined adoptIdentification leaked adoptions: {adopted.map (·.convention)}")

  -- Pair 4: `adaptorLine` — real cited results & proofs, separate vs. wrapped, joined + unchanged state.
  let adaptorSetup :=
    "Theorem 3.8 c_khot (cited: KhotNaor2009, Theorem 3.8)\n  0 = 0\n" ++
    "Theorem 4.8 c_axler (cited: Axler2024, Theorem 4.8)\n  1 = 1\n" ++
    "Theorem thm_5_1\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" ++
    "Theorem zeros_le_degree\n  1 = 1\nProof\n  Then 1 = 1, as desired\n    := rfl\n"
  let clsKhot := Arta.Cited.classOf `KhotNaor2009 "Theorem 3.8"
  let clsAxler := Arta.Cited.classOf `Axler2024 "Theorem 4.8"
  expectCmdOk "pair4_adaptor_separate"
    (adaptorSetup ++
      "Theorem 3.8 of KhotNaor2009 is proved by thm_5_1\nTheorem 4.8 of Axler2024 is proved by zeros_le_degree\n")
    (after := do
      let env ← getEnv
      let d1 := Arta.Cited.dischargesOf env clsKhot
      let d2 := Arta.Cited.dischargesOf env clsAxler
      unless d1.size == 1 && d2.size == 1 do
        throwError "expected both cited results discharged, got {d1}, {d2}")
  expectCmdOk "pair4_adaptor_wrapped"
    (adaptorSetup ++
      "Theorem 3.8 of KhotNaor2009 is proved by\n  thm_5_1\nTheorem 4.8 of Axler2024 is proved by\n  zeros_le_degree\n")
    (after := do
      let env ← getEnv
      let d1 := Arta.Cited.dischargesOf env clsKhot
      let d2 := Arta.Cited.dischargesOf env clsAxler
      unless d1.size == 1 && d2.size == 1 do
        throwError "expected wrapped adaptor pair to match separate, got {d1}, {d2}")
  let jc4Tail := "Theorem 3.8 of KhotNaor2009 is proved by thm_5_1 Theorem 4.8 of Axler2024 is proved by zeros_le_degree\n"
  let jc4 := adaptorSetup ++ jc4Tail
  expectCmdRefusal "pair4_adaptor_joined" jc4
    (Layout.joinedCommandMessage "Theorem")
    (some (adaptorSetup.utf8ByteSize + substrByte jc4Tail "Theorem 4.8"))
    (after := do
      let env ← getEnv
      let d1 := Arta.Cited.dischargesOf env clsKhot
      let d2 := Arta.Cited.dischargesOf env clsAxler
      unless d1.isEmpty && d2.isEmpty do
        throwError "joined adaptorLine leaked discharges: {d1}, {d2}")

  -- Cross-command joined: valid registered identification + attached-part adaptor.
  let jc5Setup :=
    "Theorem 8.17(b) c_axler_b (cited: Axler2024, Theorem 8.17(b))\n  0 = 0\n" ++
    "Theorem thm_8_17\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  let jc5Tail := "Throughout, we think of IdA as an embedding of Nat Theorem 8.17(b) of Axler2024 is proved by thm_8_17\n"
  let jc5 := jc5Setup ++ jc5Tail
  expectCmdRefusal "joined_ident_plus_attached_part_adaptor" jc5
    (Layout.joinedCommandMessage "Theorem")
    (some (jc5Setup.utf8ByteSize + substrByte jc5Tail "Theorem 8.17(b)"))
    (after := do
      let env ← getEnv
      let adopted := Arta.Identification.adoptedInScope.getState env
      let d := Arta.Cited.dischargesOf env (Arta.Cited.classOf `Axler2024 "Theorem 8.17(b)")
      unless adopted.isEmpty && d.isEmpty do
        throwError "joined ident+adaptor leaked state: adopted={adopted.size}, discharges={d.size}")

  -- Dotted same-line book commands refuse at `.` requesting a new line.
  let dsl1 := "Throughout, let x : Nat. Throughout, let y : Nat\n"
  expectCmdRefusal "dotted_same_line_throughout" dsl1 "new line"
    (some (firstDotByte dsl1)) (some "Delete the final period")
    (after := do
      unless (← getScope).varDecls.size == baseVars do
        throwError "dotted same-line Throughout leaked standing vars")
  let dsl2 := "Theorem 3.8 of KhotNaor2009 is proved by thm_5_1. Theorem 4.8 of Axler2024 is proved by zeros_le_degree\n"
  expectCmdRefusal "dotted_same_line_adaptor" dsl2 "new line"
    (some (substrByte dsl2 "thm_5_1." + "thm_5_1".utf8ByteSize)) (some "Delete the final period")

/-! ### 6. 100,000-token scan exhaustion (isolated boundary scans + public parsers) -/

private def groupScanExhaustion : CheckM Unit := do
  -- 50,002 copies of "1 + " gives > 100,000 tokens before "2.\nThen 0 = 0".
  let buf := "Then " ++ String.join (List.replicate 50002 "1 + ") ++ "2.\nThen 0 = 0"
  let env ← getEnv
  let ictx := Parser.mkInputContext buf "<exhaust>"
  let pmctx : Parser.ParserModuleContext := {
    env, options := {}, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
  let tokens := Parser.getTokenTable env

  -- 1. Isolated `Layout.sentenceEndChecked` / `linesAfterChecked` refusal.
  recordCheck "exhaust_sentenceEndChecked" do
    let probeSentenceEnd : ParserFn := fun c s =>
      match Layout.sentenceEndChecked c s 0 0 with
      | .error msg => s.mkUnexpectedErrorAt msg 0
      | .ok pos => s.setPos pos
    let s1 := probeSentenceEnd.run ictx pmctx tokens (Parser.mkParserState buf)
    match s1.allErrors[0]? with
    | some (_, _, err) =>
      unless (toString err |>.splitOn "100,000").length > 1 do
        throwError "unexpected msg: {err}"
    | none =>
      throwError "expected fuel refusal, got byte {s1.pos.byteIdx}"

  -- 2. Isolated `Layout.lastTokenEndChecked` refusal.
  recordCheck "exhaust_lastTokenEndChecked" do
    let probeLastToken : ParserFn := fun c s =>
      match Layout.lastTokenEndChecked c s 0 c.endPos with
      | .error msg => s.mkUnexpectedErrorAt msg 0
      | .ok (some pos) => s.setPos pos
      | .ok none => s
    let s2 := probeLastToken.run ictx pmctx tokens (Parser.mkParserState buf)
    match s2.allErrors[0]? with
    | some (_, _, err) =>
      unless (toString err |>.splitOn "100,000").length > 1 do
        throwError "unexpected msg: {err}"
    | none =>
      throwError "expected fuel refusal, got byte {s2.pos.byteIdx}"

  -- 3. Through statement, proof, and command readers.
  expectCatRefusal "exhaust_statement_reader" `arta_conclusion buf "100,000"
  expectParserRefusal "exhaust_proof_reader" Arta.proofSentence buf "100,000"

  let cmdBuf := "Throughout, we apply " ++ String.join (List.replicate 100005 "a ") ++ "b\n"
  expectCatRefusal "exhaust_command_reader" `command cmdBuf "100,000"

  -- Shorter counterpart locates the real dot and, once removed, stops at the sibling.
  let short := "Then " ++ String.join (List.replicate 20 "1 + ")
  let shortDot := short ++ "2.\nThen 0 = 0"
  let dotPos := firstDotByte shortDot
  recordCheck "short_counterpart_dot" do
    let env ← getEnv
    let ictxS := Parser.mkInputContext shortDot "<short-dot>"
    let pmctx : Parser.ParserModuleContext := {
      env, options := {}, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let p := Parser.andthenFn Parser.whitespace (Parser.categoryParserFn `arta_conclusion)
    let s := p.run ictxS pmctx (Parser.getTokenTable env) (Parser.mkParserState shortDot)
    match s.allErrors[0]? with
    | none => throwError "expected final period refusal"
    | some (pos, _, err) =>
      unless (toString err |>.splitOn finalPeriodMsg).length > 1 && pos.byteIdx == dotPos do
        throwError "expected refusal at byte {dotPos}, got {pos.byteIdx}: {err}"

  let shortClean := short ++ "2\nThen 0 = 0"
  let siblingStart := (short ++ "2\n").utf8ByteSize
  recordCheck "short_counterpart_clean" do
    let env ← getEnv
    let ictxC := Parser.mkInputContext shortClean "<short-clean>"
    let pmctx : Parser.ParserModuleContext := {
      env, options := {}, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let p := Parser.andthenFn Parser.whitespace (Parser.categoryParserFn `arta_conclusion)
    let sC := p.run ictxC pmctx (Parser.getTokenTable env) (Parser.mkParserState shortClean)
    unless sC.allErrors.isEmpty && sC.pos.byteIdx == siblingStart do
      throwError "expected stop at sibling byte {siblingStart}, got byte {sC.pos.byteIdx}, errors={sC.allErrors.size}"

/-! ### 7. Updated diagnostics (10 sites + Applications.lean:20) -/

private def groupUpdatedDiagnostics : CheckM Unit := do
  expectCmdRefusal "diag_preamble_354"
    "Theorem d354\n  By this, 0 = 0\n    := rfl\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
    "`By X and h, p`" none (some "`By X and h, p.`")
  expectCmdRefusal "diag_preamble_725"
    "Theorem d725\n  Then, under total real division, 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
    "`Under …, q`" none (some "`Under …, q.`")
  expectCmdRefusal "diag_preamble_728"
    "Theorem d728\n  Let n ∈ Nat\n  Under total real division, n = n\nProof\n  Then n = n, as desired\n    := rfl\n"
    "`Then, under …, q`" none (some "`Then, under …, q.`")
  expectCmdRefusal "diag_ident_404"
    "Throughout, we think of A B\n"
    "`Throughout, we think of X as a <defined term> of Y`" none
    (some "`Throughout, we think of X as a <defined term> of Y.`")
  expectCmdRefusal "diag_theorems_783"
    "@[junk_convention \"total real division\"]\nTheorem d783\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
    "`Then, under <convention>, q`" none (some "`Then, under <convention>, q.`")
  expectCmdRefusal "diag_theories_181"
    "Conjecture c181 (cited: Foo, Theorem 1)\n  0 = 0\n"
    "`Suppose RH`" none (some "`Suppose RH.`")
  expectCmdRefusal "diag_statements_1554"
    "register_junk_convention \"foo\" for \"division\" at \"zero\"\n  zero_eq : 0 = 0 := rfl\n"
    "`Then, under …, q`" none (some "`Then, under …, q.`")
  expectCmdRefusal "diag_apps_20"
    "arta_application Nat.add \"a . b\"\n"
    "no standalone '.' token" none (some "contains no period")

  recordCheck "diag_setup_100" do
    let incStx ← liftMacroM `(command| include h)
    let savedScopes ← getScopes
    let savedMsgs ← modifyGet fun st => (st.messages, { st with messages := {} })
    let incRefusals ← try
      elabCommandTopLevel (← liftMacroM `(command| variable (h : 0 = 0)))
      Setup.includeRefusals incStx.raw
    finally
      modify fun st => { st with scopes := savedScopes, messages := savedMsgs }
    unless incRefusals.size == 1 do
      throwError "expected 1 include refusal, got {incRefusals.size}"
    let incMsg := incRefusals[0]!.message
    unless (incMsg.splitOn "`Suppose 0 = 0`").length > 1 &&
        (incMsg.splitOn "`Throughout, suppose 0 = 0`").length > 1 &&
        (incMsg.splitOn ".`").length == 1 do
      throwError "unexpected Setup.includeRefusals message: {incMsg}"

  recordCheck "diag_stmtcheck_318_326" do
    let (propMsg?, varMsg?) ← liftTermElabM do
      let propMsg? ← withLocalDeclD `hp (← mkEq (mkNatLit 0) (mkNatLit 0)) fun hp => do
        (← StatementCheck.setupRefusal hp true #[] none).mapM (·.toString)
      let subTy ← Term.elabType (← `({ k : Nat // k > 0 }))
      let varMsg? ← withLocalDeclD `k subTy fun k => do
        (← StatementCheck.setupRefusal k true #[] (some (pure ()))).mapM (·.toString)
      return (propMsg?, varMsg?)
    match propMsg? with
    | some m =>
      unless (m.splitOn "`Suppose 0 = 0`").length > 1 &&
          (m.splitOn "`Throughout, suppose 0 = 0`").length > 1 &&
          (m.splitOn ".`").length == 1 do
        throwError "unexpected StatementCheck prop refusal: {m}"
    | none => throwError "expected StatementCheck prop refusal"
    match varMsg? with
    | some m =>
      unless (m.splitOn "`Let k : { k // k > 0 }`").length > 1 &&
          (m.splitOn "`Throughout, let k : { k // k > 0 }`").length > 1 &&
          (m.splitOn ".`").length == 1 do
        throwError "unexpected StatementCheck var refusal: {m}"
    | none => throwError "expected StatementCheck var refusal"

  -- Verify every suggested spelling parses cleanly under the v0.4.2 reader.
  expectCatOk "sugg_noted" `arta_preamble_sentence "By X and h, p"
  expectCatOk "sugg_under" `arta_conclusion "Under total real division, q"
  expectCatOk "sugg_then_under" `arta_conclusion "Then, under total real division, q"
  expectCatOk "sugg_suppose" `arta_preamble_sentence "Suppose 0 = 0"
  expectCatOk "sugg_suppose_rh" `arta_preamble_sentence "Suppose RH"
  expectCatOk "sugg_let" `arta_preamble_sentence "Let k : { k : Nat // k > 0 }"
  expectCatOk "sugg_throughout_suppose" `command "Throughout, suppose 0 = 0"
  expectCatOk "sugg_throughout_let" `command "Throughout, let k : { k : Nat // k > 0 }"
  expectCatOk "sugg_adopt_ident" `command "Throughout, we think of X as a foo of Y"

/-! ### 8. Quotations in comments, formulas that own a `:=`, raw wording, and long proofs -/

private def groupReviewR1Regressions : CheckM Unit := do
  -- === A comment must never open a quotation; real quotations allow trivia after `|` ===
  -- Reproducer theorem `q` (clean vs. single-byte `.` insertion, normal + collectFailures).
  expectCleanThenDot "r1_f1_comment_quot_q"
    "Theorem q -- `(arta_conclusion|\n  (2 : SciVal) = 2"
    "\nProof\n  Then (2 : SciVal) = (2 : SciVal), as desired\n    := rfl\n"

  -- Comment suffix must not bypass the 100,000-token fuel limit either.
  let commentFuel := "-- `(x|\nThroughout, we apply " ++ String.join (List.replicate 100005 "a ") ++ "b\n"
  expectCatRefusal "r1_f1_comment_cannot_bypass_fuel" `command commentFuel "100,000"

  -- Converse: real custom-category quotations with block/line comments right after `|` MUST parse.
  expectCmdOk "r1_f1_quot_with_comment_after_bar"
    "open Lean in\ndef testQuotTrivia : MacroM (Array Syntax) := do\n  let c1 ← `(arta_conclusion| /- comment -/ Then x = x)\n  let c2 ← `(arta_conclusion|\n    -- line comment\n    Then x = x)\n  let p1 ← `(arta_preamble_sentence| /- comment -/ Let x, y)\n  let d1 ← `(arta_defining_sentence| /- comment -/ Define f(x) = x)\n  let h1 ← `(arta_heading_body| /- comment -/ Let x : Nat\n             Then x = x)\n  let b1 ← `(arta_definition_body| /- comment -/ Define f(x) = x)\n  let s1 ← `(arta_sentence| /- comment -/ Then x = x, as desired := rfl)\n  return #[c1.raw, c2.raw, p1.raw, d1.raw, h1.raw, b1.raw, s1.raw]\n"

  -- === A formula can own `:=` (`have`, `let`, etc.) ===
  -- Reproducer theorem `v`: deeper-line justification with inner `have x := ...` (normal + collectFailures).
  expectCleanThenDot "r1_f2_proof_have_deeper_v"
    "Theorem v\n  (2 : SciVal) = 2 ∧ (2 : SciVal) = 2\nProof\n  We have have x := (2 : SciVal); x = 2"
    "\n    := rfl\n  Then (2 : SciVal) = 2 ∧ (2 : SciVal) = 2, as desired\n    := ⟨this, this⟩\n"

  -- Inline justification with inner `have x := ...`.
  expectCleanThenDot "r1_f2_proof_have_inline"
    "Theorem v_inline\n  (2 : SciVal) = 2 ∧ (2 : SciVal) = 2\nProof\n  We have have x := (2 : SciVal); x = 2"
    " := rfl\n  Then (2 : SciVal) = 2 ∧ (2 : SciVal) = 2, as desired\n    := ⟨this, this⟩\n"

  -- Multi-line inner `have` without semicolon + deeper justification.
  expectCleanThenDot "r1_f2_proof_have_multiline"
    "Theorem v_multiline\n  (2 : SciVal) = 2 ∧ (2 : SciVal) = 2\nProof\n  We have have x := (2 : SciVal)\n    x = 2"
    "\n    := rfl\n  Then (2 : SciVal) = 2 ∧ (2 : SciVal) = 2, as desired\n    := ⟨this, this⟩\n"

  -- Converse: `Note that have u := x; u = x` (deeper, inline, and named inline) MUST elaborate clean and refuse with dot.
  expectCleanThenDot "r1_f2_noted_have_deeper"
    "Theorem noted_have_deeper\n  Let x : SciVal\n  Note that have u := x; u = x"
    "\n    := rfl\n  Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"
  expectCleanThenDot "r1_f2_noted_have_inline"
    "Theorem noted_have_inline\n  Let x : SciVal\n  Note that have u := x; u = x"
    " := rfl\n  Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"
  expectCleanThenDot "r1_f2_noted_have_named_inline"
    "Theorem noted_have_named\n  Let x : SciVal\n  Note that have u := x; u = x, and call this hu"
    " := rfl\n  Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"
  -- Multi-line `Note that have u := x` without semicolon + deeper justification.
  expectCleanThenDot "r1_f2_noted_have_multiline"
    "Theorem noted_have_multi\n  Let x : SciVal\n  Note that have u := x\n    u = x"
    "\n    := rfl\n  Then x = x\nProof\n  Then x = x, as desired\n    := rfl\n"

  -- Chain link 2 owning `have :=` + deeper justification.
  expectCleanThenDot "r1_f2_chain_link2_have"
    "Theorem pf_chain_link2_have\n  Let x : SciVal\n  Suppose x ≤ 2, and call this h1\n  Then x ≤ 2\nProof\n  By h1, x ≤ 2\n    := h1\n    = have y := (2 : SciVal); y"
    "\n      := rfl\n"

  expectCatOk "r1_f2_noted_have_cat" `arta_preamble_sentence
    "Note that have u := x; u = x\n  := rfl"

  -- === A scoped opener with justification must still pass segment checks ===
  -- Reproducer theorem `s`: `Now suppose a = 2` with deeper `:=` and indented block (normal + collectFailures).
  expectCleanThenDot "r1_f3_scoped_now_suppose_s"
    "Theorem s\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\nProof\n  Now suppose a = 2"
    "\n    := fun h ↦ Or.inr h\n    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"

  -- Inline justification on a scoped opener with indented block.
  expectCleanThenDot "r1_f3_scoped_now_suppose_inline"
    "Theorem s_inline\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\nProof\n  Now suppose a = 2"
    " := fun h ↦ Or.inr h\n    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"

  -- Both at once: scoped opener owning `have :=` plus deeper justification `:=`.
  expectCleanThenDot "r1_f3_scoped_now_suppose_have"
    "Theorem s_have\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\nProof\n  Now suppose have u := a; u = 2"
    "\n    := fun h ↦ Or.inr h\n    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"

  -- Justification terms of a scoped opener are left untouched (scientific literal `2.` at end of justification),
  -- while inserting a dot on the opener itself is still refused at the opener's dot.
  expectCleanThenDot "r1_f3_scoped_just_term_untouched"
    "Theorem s_just_dot_ok\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\nProof\n  By scival_or_inr_at, now suppose a = 2"
    "\n    := scival_or_inr_at 2.\n    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"

  -- === Raw wording must recognize complete prefix + actual second command in context ===
  -- Reproducer 1: `"f"` + `"f Conjecture c 0 = 0"` — split activates Nat.add & declares `c`, joined refuses at `Conjecture` with empty state.
  let f4aSetup := "arta_application Nat.add \"f\"\narta_application Nat.mul \"f Conjecture c 0 = 0\"\n"
  expectCmdOk "r1_f4_app_conjecture_split"
    (f4aSetup ++ "Throughout, we apply f\nConjecture c\n  0 = 0\n")
    (after := do
      let env ← getEnv
      let act := Arta.Application.active.getState env
      unless act == #[`Nat.add] do
        throwError "split expected active #[Nat.add], got {act}"
      unless env.contains `Arta.StatementPeriodControls.c do
        throwError "split expected Conjecture c to be declared")
  let f4aTail := "Throughout, we apply f Conjecture c\n  0 = 0\n"
  let f4aJoined := f4aSetup ++ f4aTail
  expectCmdRefusal "r1_f4_app_conjecture_joined" f4aJoined
    (Layout.joinedCommandMessage "Conjecture")
    (some (f4aSetup.utf8ByteSize + substrByte f4aTail "Conjecture"))
    (after := do
      let env ← getEnv
      let act := Arta.Application.active.getState env
      unless act.isEmpty do
        throwError "joined leaked active ops: {act}"
      if env.contains `Arta.StatementPeriodControls.c then
        throwError "joined unexpectedly declared Conjecture c")

  -- Reproducer 2: unbalanced `(` in `"f ("` must not hide `Throughout, we apply g`.
  let f4bSetup :=
    "arta_application Nat.add \"f (\"\n" ++
    "arta_application Nat.sub \"g\"\n" ++
    "arta_application Nat.mul \"f ( Throughout, we apply g\"\n"
  expectCmdOk "r1_f4_app_unbalanced_paren_split"
    (f4bSetup ++ "Throughout, we apply f (\nThroughout, we apply g\n")
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act == #[`Nat.add, `Nat.sub] do
        throwError "split expected #[Nat.add, Nat.sub], got {act}")
  let f4bTail := "Throughout, we apply f ( Throughout, we apply g\n"
  let f4bJoined := f4bSetup ++ f4bTail
  expectCmdRefusal "r1_f4_app_unbalanced_paren_joined" f4bJoined
    (Layout.joinedCommandMessage "Throughout")
    (some (f4bSetup.utf8ByteSize + secondSubstrByte f4bTail "Throughout"))
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act.isEmpty do
        throwError "joined unbalanced-paren leaked active ops: {act}")

  -- Converse 1: registered `"the product of Theorem 3.8 of Khot"` MUST be accepted.
  expectCmdOk "r1_f4_converse_theorem_in_wording"
    "arta_application Nat.add \"the product of Theorem 3.8 of Khot\"\nThroughout, we apply the product of Theorem 3.8 of Khot\n"
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act == #[`Nat.add] do
        throwError "expected active #[Nat.add], got {act}")

  -- Converse 2: registered `"the rule Throughout, we know"` MUST be accepted.
  expectCmdOk "r1_f4_converse_throughout_in_wording"
    "arta_application Nat.add \"the rule Throughout, we know\"\nThroughout, we apply the rule Throughout, we know\n"
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act == #[`Nat.add] do
        throwError "expected active #[Nat.add], got {act}")

  -- Identification raw wording joined with `Conjecture c\n  0 = 0`.
  expectCmdOk "r1_f4_ident_conjecture_split"
    "Throughout, we think of IdA as an embedding of Nat\nConjecture c_id\n  0 = 0\n"
    (after := do
      let env ← getEnv
      let adopted := (Arta.Identification.adoptedInScope.getState env).map (·.convention)
      unless adopted == #[`Arta.StatementPeriodControls.idA_embed] &&
          env.contains `Arta.StatementPeriodControls.c_id do
        throwError "split ident+conjecture failed state check: adopted={adopted}")
  let f4idJoined := "Throughout, we think of IdA as an embedding of Nat Conjecture c_id\n  0 = 0\n"
  expectCmdRefusal "r1_f4_ident_conjecture_joined" f4idJoined
    (Layout.joinedCommandMessage "Conjecture")
    (some (substrByte f4idJoined "Conjecture"))
    (after := do
      let env ← getEnv
      let adopted := Arta.Identification.adoptedInScope.getState env
      unless adopted.isEmpty && !env.contains `Arta.StatementPeriodControls.c_id do
        throwError "joined ident+conjecture leaked state")

  -- === Proof segment check must not silently truncate after 256 segments ===
  recordCheck "r1_f8_segments_over_256" do
    let env ← getEnv
    let prefixLinks := "Then x ≤ 2\n  := h\n" ++ String.join (List.replicate 256 "  = 2\n    := rfl\n")
    let dotted := prefixLinks ++ "  = 2.\n    := rfl\n"
    let expectedDot := (prefixLinks ++ "  = 2").utf8ByteSize
    let ictx := Parser.mkInputContext dotted "<seg-258>"
    let pmctx : Parser.ParserModuleContext := {
      env, options := {}, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
    let probe : ParserFn := fun c s =>
      match Layout.checkProofSegmentsChecked c s 0 c.endPos with
      | .error msg => s.mkUnexpectedErrorAt msg 0
      | .ok (some dotPos) => s.mkUnexpectedErrorAt Layout.finalPeriodMessage dotPos
      | .ok none => s
    let res := probe.run ictx pmctx (Parser.getTokenTable env) (Parser.mkParserState dotted)
    match res.allErrors[0]? with
    | none =>
      throwError "checkProofSegmentsChecked missed dot on link 258 (expected byte {expectedDot})"
    | some (pos, _, err) =>
      unless (toString err |>.splitOn finalPeriodMsg).length > 1 && pos.byteIdx == expectedDot do
        throwError "expected finalPeriodMessage at byte {expectedDot}, got byte {pos.byteIdx}: {err}"

/-! ### 9. Wrapped justifications and commands at each continuation indent, and a long wording -/

private def groupReviewR2Regressions : CheckM Unit := do
  -- === Wrapped justifications at every continuation indent from 2 left to 2 right of col 4 ===
  -- Layout 1a: scoped opener `Now suppose a = 2` with wrapped `:=\n<indent>fun h ↦ Or.inr h`.
  for col in [2, 3, 4, 5, 6] do
    let pre :=
      s!"Theorem s_r2_wrap_c{col}\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\n" ++
      "Proof\n  Now suppose a = 2"
    let post :=
      "\n    :=\n" ++ indentSpaces col ++ "fun h ↦ Or.inr h\n" ++
      "    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"
    if col == 2 then
      -- At column 2 (same column as `Now`), Lean's layout stops the sentence before `fun`.
      expectCmdRefusal s!"r2_f1_scoped_wrap_c{col}_clean_layout_reject" (pre ++ post) ""
      expectCmdRefusal s!"r2_f1_scoped_wrap_c{col}_dot_layout_reject" (pre ++ "." ++ post) ""
    else
      expectCleanThenDot s!"r2_f1_scoped_wrap_c{col}" pre post

  -- Layout 1b: scoped opener with wrapped justification ending in `2.` (`scival_or_inr_at 2.`).
  for col in [2, 3, 4, 5, 6] do
    let pre :=
      s!"Theorem s_r2_just2_c{col}\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\n" ++
      "Proof\n  By scival_or_inr_at, now suppose a = 2"
    let post :=
      "\n    :=\n" ++ indentSpaces col ++ "scival_or_inr_at 2.\n" ++
      "    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"
    if col == 2 then
      expectCmdRefusal s!"r2_f1_scoped_just2_c{col}_clean_layout_reject" (pre ++ post) ""
      expectCmdRefusal s!"r2_f1_scoped_just2_c{col}_dot_layout_reject" (pre ++ "." ++ post) ""
    else
      expectCleanThenDot s!"r2_f1_scoped_just2_c{col}" pre post

  -- Layout 2a: noted fact `Note that (2 : SciVal) = 2` with wrapped `:=\n<indent>rfl`.
  for col in [2, 3, 4, 5, 6] do
    let pre := s!"Theorem noted_r2_wrap_c{col}\n  Note that (2 : SciVal) = 2"
    let post :=
      "\n    :=\n" ++ indentSpaces col ++ "rfl\n" ++
      "  Then (2 : SciVal) = 2\nProof\n  Then (2 : SciVal) = 2, as desired\n    := rfl\n"
    if col == 2 then
      expectCmdRefusal s!"r2_f1_noted_wrap_c{col}_clean_layout_reject" (pre ++ post) ""
      expectCmdRefusal s!"r2_f1_noted_wrap_c{col}_dot_layout_reject" (pre ++ "." ++ post) ""
    else
      expectCleanThenDot s!"r2_f1_noted_wrap_c{col}" pre post

  -- Layout 2b: noted fact with wrapped justification ending in `2.` (`scival_eq_two_at 2.`).
  for col in [2, 3, 4, 5, 6] do
    let pre := s!"Theorem noted_r2_just2_c{col}\n  By scival_eq_two_at, (2 : SciVal) = 2"
    let post :=
      "\n    :=\n" ++ indentSpaces col ++ "scival_eq_two_at 2.\n" ++
      "  Then (2 : SciVal) = 2\nProof\n  Then (2 : SciVal) = 2, as desired\n    := rfl\n"
    if col == 2 then
      expectCmdRefusal s!"r2_f1_noted_just2_c{col}_clean_layout_reject" (pre ++ post) ""
      expectCmdRefusal s!"r2_f1_noted_just2_c{col}_dot_layout_reject" (pre ++ "." ++ post) ""
    else
      expectCleanThenDot s!"r2_f1_noted_just2_c{col}" pre post

  -- Multi-line wrapped justification term and wrapped justification on justified chain links.
  expectCleanThenDot "r2_f1_scoped_multiline_wrap"
    "Theorem s_r2_multi\n  Let a : SciVal\n  Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal)\nProof\n  Now suppose a = 2"
    "\n    :=\n    fun h ↦\n      Or.inr h\n    Then a = (2 : SciVal) ∨ a ≠ (2 : SciVal), as desired\n      := Or.inl this\n"
  expectCleanThenDot "r2_f1_chain_wrapped_just"
    "Theorem ch_r2_wrap\n  Let x : SciVal\n  Suppose x ≤ 2, and call this h1\n  Then x ≤ 2\nProof\n  By h1, x ≤ 2\n    :=\n    h1\n    = 2"
    "\n      :=\n      rfl\n"

  -- === Joined wrapped `Throughout, we apply` pair at every continuation indent (col 0..4) ===
  let r2f2Setup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.sub \"g\"\n" ++
    "arta_application Nat.mul \"f Throughout, we apply g\"\n"

  -- Sweep 1: vary `g`'s continuation indent from 2 left to 2 right of col 2 (line 5 fixed at col 2).
  for col in [0, 1, 2, 3, 4] do
    let splitSrc :=
      r2f2Setup ++ "Throughout, we apply\n  f\nThroughout, we apply\n" ++ indentSpaces col ++ "g\n"
    let joinedTail :=
      "Throughout, we apply\n  f Throughout, we apply\n" ++ indentSpaces col ++ "g\n"
    let joinedSrc := r2f2Setup ++ joinedTail
    if col == 0 then
      expectCmdRefusal s!"r2_f2_g_c{col}_split_layout_reject" splitSrc ""
      expectCmdRefusal s!"r2_f2_g_c{col}_joined_layout_reject" joinedSrc ""
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "col 0 joined leaked active ops: {act}")
    else
      expectCmdOk s!"r2_f2_g_c{col}_split" splitSrc
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act == #[`Nat.add, `Nat.sub] do
            throwError "split expected #[Nat.add, Nat.sub], got {act}")
      expectCmdRefusal s!"r2_f2_g_c{col}_joined" joinedSrc
        (Layout.joinedCommandMessage "Throughout")
        (some (r2f2Setup.utf8ByteSize + secondSubstrByte joinedTail "Throughout"))
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "joined leaked active ops: {act}")

  -- Sweep 2: vary BOTH continuation lines together from 2 left to 2 right of col 2.
  for col in [0, 1, 2, 3, 4] do
    let pad := indentSpaces col
    let splitSrc :=
      r2f2Setup ++ "Throughout, we apply\n" ++ pad ++ "f\nThroughout, we apply\n" ++ pad ++ "g\n"
    let joinedTail :=
      "Throughout, we apply\n" ++ pad ++ "f Throughout, we apply\n" ++ pad ++ "g\n"
    let joinedSrc := r2f2Setup ++ joinedTail
    if col == 0 then
      expectCmdRefusal s!"r2_f2_both_c{col}_split_layout_reject" splitSrc ""
      expectCmdRefusal s!"r2_f2_both_c{col}_joined_layout_reject" joinedSrc ""
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "col 0 joined leaked active ops: {act}")
    else
      expectCmdOk s!"r2_f2_both_c{col}_split" splitSrc
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act == #[`Nat.add, `Nat.sub] do
            throwError "split expected #[Nat.add, Nat.sub], got {act}")
      expectCmdRefusal s!"r2_f2_both_c{col}_joined" joinedSrc
        (Layout.joinedCommandMessage "Throughout")
        (some (r2f2Setup.utf8ByteSize + secondSubstrByte joinedTail "Throughout"))
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "joined leaked active ops: {act}")

  -- Sweep 3: vary line 5 (`f Throughout, we apply`) from 2 left to 2 right of col 2 (`g` at col 2).
  for col in [0, 1, 2, 3, 4] do
    let pad := indentSpaces col
    let splitSrc :=
      r2f2Setup ++ "Throughout, we apply\n" ++ pad ++ "f\nThroughout, we apply\n  g\n"
    let joinedTail :=
      "Throughout, we apply\n" ++ pad ++ "f Throughout, we apply\n  g\n"
    let joinedSrc := r2f2Setup ++ joinedTail
    if col == 0 then
      expectCmdRefusal s!"r2_f2_line5_c{col}_split_layout_reject" splitSrc ""
      expectCmdRefusal s!"r2_f2_line5_c{col}_joined_layout_reject" joinedSrc ""
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "col 0 joined leaked active ops: {act}")
    else
      expectCmdOk s!"r2_f2_line5_c{col}_split" splitSrc
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act == #[`Nat.add, `Nat.sub] do
            throwError "split expected #[Nat.add, Nat.sub], got {act}")
      expectCmdRefusal s!"r2_f2_line5_c{col}_joined" joinedSrc
        (Layout.joinedCommandMessage "Throughout")
        (some (r2f2Setup.utf8ByteSize + secondSubstrByte joinedTail "Throughout"))
        (after := do
          let act := Arta.Application.active.getState (← getEnv)
          unless act.isEmpty do
            throwError "joined leaked active ops: {act}")

  -- Joined wrapped pairs for `Throughout, let`, `Throughout, we think of`, and `adaptorLine`.
  let baseVars := (← getScope).varDecls.size
  let wrapLetSetup :=
    "arta_application Nat.add \"f\"\narta_application Nat.mul \"f Throughout, let z : Nat\"\n"
  let wrapLetTail := "Throughout, we apply\n  f Throughout, let z :\n  Nat\n"
  expectCmdRefusal "r2_f2_wrapped_joined_throughout_let" (wrapLetSetup ++ wrapLetTail)
    (Layout.joinedCommandMessage "Throughout")
    (some (wrapLetSetup.utf8ByteSize + secondSubstrByte wrapLetTail "Throughout"))
    (after := do
      let act := Arta.Application.active.getState (← getEnv)
      unless act.isEmpty && (← getScope).varDecls.size == baseVars do
        throwError "joined wrapped Throughout, let leaked state")

  let wrapIdTail :=
    "Throughout, we think of IdA as\n  an embedding of Nat Throughout, we think of IdB as\n  an embedding of Nat\n"
  expectCmdRefusal "r2_f2_wrapped_joined_ident" wrapIdTail
    (Layout.joinedCommandMessage "Throughout")
    (some (secondSubstrByte wrapIdTail "Throughout"))
    (after := do
      let adopted := Arta.Identification.adoptedInScope.getState (← getEnv)
      unless adopted.isEmpty do
        throwError "joined wrapped identification leaked adoptions")

  let wrapAdaptorSetup :=
    "Theorem 3.8 c_khot_w (cited: KhotNaor2009, Theorem 3.8)\n  0 = 0\n" ++
    "Theorem 4.8 c_axler_w (cited: Axler2024, Theorem 4.8)\n  1 = 1\n" ++
    "Theorem thm_5_1_w\n  0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" ++
    "Theorem zeros_le_degree_w\n  1 = 1\nProof\n  Then 1 = 1, as desired\n    := rfl\n"
  let wrapAdaptorTail :=
    "Theorem 3.8 of KhotNaor2009 is proved by\n  thm_5_1_w Theorem 4.8 of Axler2024 is proved by\n  zeros_le_degree_w\n"
  expectCmdRefusal "r2_f2_wrapped_joined_adaptor" (wrapAdaptorSetup ++ wrapAdaptorTail)
    (Layout.joinedCommandMessage "Theorem")
    (some (wrapAdaptorSetup.utf8ByteSize + substrByte wrapAdaptorTail "Theorem 4.8"))
    (after := do
      let env ← getEnv
      let d1 := Arta.Cited.dischargesOf env (Arta.Cited.classOf `KhotNaor2009 "Theorem 3.8")
      let d2 := Arta.Cited.dischargesOf env (Arta.Cited.classOf `Axler2024 "Theorem 4.8")
      unless d1.isEmpty && d2.isEmpty do
        throwError "joined wrapped adaptor leaked discharges")

  -- === 4,096 repeated words after `Throughout, we apply` parses cleanly ===
  let r2f6Input := "Throughout, we apply " ++ String.join (List.replicate 4096 "a ") ++ "\n"
  expectCatOk "r2_f6_parse_4096_words" `command r2f6Input

/-! ### 10. Second commands joined to a wrapped command's last line, at each column -/

private def groupReviewR3Regressions : CheckM Unit := do
  -- === All 16 join pairs (columns 1–4 independently) plus all 16 split forms ===
  let r3Setup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c 0 = 0\"\n"
  for c1 in [1, 2, 3, 4] do
    for c2 in [1, 2, 3, 4] do
      let pad1 := indentSpaces c1
      let pad2 := indentSpaces c2
      let splitSrc :=
        r3Setup ++ "Throughout, we apply\n" ++ pad1 ++ "f\nConjecture c 0 =\n" ++ pad2 ++ "0\n"
      let joinedTail :=
        "Throughout, we apply\n" ++ pad1 ++ "f Conjecture c 0 =\n" ++ pad2 ++ "0\n"
      let joinedSrc := r3Setup ++ joinedTail
      expectCmdOk s!"r3_f1_inline_conjecture_f{c1}_z{c2}_split" splitSrc
        (after := do
          let env ← getEnv
          let act := Arta.Application.active.getState env
          unless act == #[`Nat.add] do
            throwError "split expected active #[Nat.add], got {act}"
          unless env.contains `Arta.StatementPeriodControls.c do
            throwError "split expected Conjecture c to be declared")
      expectCmdRefusal s!"r3_f1_inline_conjecture_f{c1}_z{c2}_joined" joinedSrc
        (Layout.joinedCommandMessage "Conjecture")
        (some (r3Setup.utf8ByteSize + substrByte joinedTail "Conjecture"))
        (after := do
          let env ← getEnv
          let act := Arta.Application.active.getState env
          unless act.isEmpty do
            throwError "joined leaked active ops: {act}"
          if env.contains `Arta.StatementPeriodControls.c then
            throwError "joined unexpectedly declared Conjecture c")

  -- Control noted in review: break moved back after `c` (conclusion starts on its own line).
  for (c1, c2) in [(2, 2), (4, 1)] do
    let pad1 := indentSpaces c1
    let pad2 := indentSpaces c2
    let splitSrc :=
      r3Setup ++ "Throughout, we apply\n" ++ pad1 ++ "f\nConjecture c\n" ++ pad2 ++ "0 = 0\n"
    let joinedTail :=
      "Throughout, we apply\n" ++ pad1 ++ "f Conjecture c\n" ++ pad2 ++ "0 = 0\n"
    expectCmdOk s!"r3_f1_break_after_c_f{c1}_z{c2}_split" splitSrc
      (after := do
        let env ← getEnv
        unless Arta.Application.active.getState env == #[`Nat.add] &&
            env.contains `Arta.StatementPeriodControls.c do
          throwError "break-after-c split failed state check")
    expectCmdRefusal s!"r3_f1_break_after_c_f{c1}_z{c2}_joined" (r3Setup ++ joinedTail)
      (Layout.joinedCommandMessage "Conjecture")
      (some (r3Setup.utf8ByteSize + substrByte joinedTail "Conjecture"))
      (after := do
        let env ← getEnv
        unless (Arta.Application.active.getState env).isEmpty &&
            !env.contains `Arta.StatementPeriodControls.c do
          throwError "break-after-c joined leaked state")

  -- Later lines must keep their own indentation (preamble + wrapped conclusion on later lines).
  let r3PreambleSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c Let x : Nat Then x = x\"\n"
  expectCmdOk "r3_f1_later_line_preamble_split"
    (r3PreambleSetup ++ "Throughout, we apply\n  f\nConjecture c\n  Let x : Nat\n  Then x =\n    x\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "later-line preamble split failed state check")
  let r3PreambleTail :=
    "Throughout, we apply\n  f Conjecture c\n  Let x : Nat\n  Then x =\n    x\n"
  expectCmdRefusal "r3_f1_later_line_preamble_joined" (r3PreambleSetup ++ r3PreambleTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r3PreambleSetup.utf8ByteSize + substrByte r3PreambleTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "later-line preamble joined leaked state")

  -- Later-line wrapped conclusion when line 2 indent (col 2) is narrower than `f` (col 4).
  expectCmdOk "r3_f1_later_line_wrap_narrower_split"
    (r3Setup ++ "Throughout, we apply\n    f\nConjecture c\n  0 =\n   0\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "later-line wrap narrower split failed state check")
  let r3NarrowTail := "Throughout, we apply\n    f Conjecture c\n  0 =\n   0\n"
  expectCmdRefusal "r3_f1_later_line_wrap_narrower_joined" (r3Setup ++ r3NarrowTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r3Setup.utf8ByteSize + substrByte r3NarrowTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "later-line wrap narrower joined leaked state")

  -- Inline function-application continuation at col 2 < col 4 (`checkColGt` under `atSavedPosition`).
  let r3AppSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c Nat.succ 0 = 1\"\n"
  expectCmdOk "r3_f1_inline_app_continuation_split"
    (r3AppSetup ++ "Throughout, we apply\n    f\nConjecture c Nat.succ\n  0 = 1\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "inline app continuation split failed state check")
  let r3AppTail := "Throughout, we apply\n    f Conjecture c Nat.succ\n  0 = 1\n"
  expectCmdRefusal "r3_f1_inline_app_continuation_joined" (r3AppSetup ++ r3AppTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r3AppSetup.utf8ByteSize + substrByte r3AppTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "inline app continuation joined leaked state")

  -- Inline `WordFormulas` (`for all x :\n  Nat, x = x`) preserving margin through `Binders.groups`.
  let r3WordSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c for all x : Nat, x = x\"\n"
  expectCmdOk "r3_f1_inline_word_formula_split"
    (r3WordSetup ++ "Throughout, we apply\n  f\nConjecture c for all x :\n  Nat, x = x\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "inline word formula split failed state check")
  let r3WordTail := "Throughout, we apply\n  f Conjecture c for all x :\n  Nat, x = x\n"
  expectCmdRefusal "r3_f1_inline_word_formula_joined" (r3WordSetup ++ r3WordTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r3WordSetup.utf8ByteSize + substrByte r3WordTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "inline word formula joined leaked state")

  -- Inline `labelledConclusion` (`the following hold:`) on wrapped command's line.
  let r3LabelSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c the following hold : ( a ) 0 = 0 , and ( b ) 1 = 1\"\n"
  expectCmdOk "r3_f1_inline_labelled_split"
    (r3LabelSetup ++ "Throughout, we apply\n  f\nConjecture c the following hold: (a) 0 = 0, and\n  (b) 1 = 1\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "inline labelled split failed state check")
  let r3LabelTail := "Throughout, we apply\n  f Conjecture c the following hold: (a) 0 = 0, and\n  (b) 1 = 1\n"
  expectCmdRefusal "r3_f1_inline_labelled_joined" (r3LabelSetup ++ r3LabelTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r3LabelSetup.utf8ByteSize + substrByte r3LabelTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "inline labelled joined leaked state")

  -- Inline `Definition` (`recursionSentence`) on wrapped command's line.
  let r3DefSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Definition d_r3 Define dbl_r3 by dbl_r3 0 = 0, dbl_r3 (n + 1) = dbl_r3 n + 2\"\n"
  expectCmdOk "r3_f1_inline_definition_split"
    (r3DefSetup ++ "Throughout, we apply\n  f\nDefinition d_r3 Define dbl_r3 by\n  dbl_r3 0 = 0,\n  dbl_r3 (n + 1) = dbl_r3 n + 2\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.dbl_r3 do
        throwError "inline definition split failed state check")
  let r3DefTail :=
    "Throughout, we apply\n  f Definition d_r3 Define dbl_r3 by\n  dbl_r3 0 = 0,\n  dbl_r3 (n + 1) = dbl_r3 n + 2\n"
  expectCmdRefusal "r3_f1_inline_definition_joined" (r3DefSetup ++ r3DefTail)
    (Layout.joinedCommandMessage "Definition")
    (some (r3DefSetup.utf8ByteSize + substrByte r3DefTail "Definition"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.dbl_r3 do
        throwError "inline definition joined leaked state")

  -- `Theorem` with indented `Proof` narrower than `f` (verifies `withLineIndent` preserves col 0 for `tacticSeqIndentGt`).
  let r3ThmSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Theorem t_r3p 0 = 0 Proof Then 0 = 0, as desired := rfl\"\n"
  expectCmdOk "r3_f1_theorem_indented_proof_split"
    (r3ThmSetup ++ "Throughout, we apply\n    f\nTheorem t_r3p\n  0 = 0\n  Proof\n   Then 0 = 0, as desired\n     := rfl\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.t_r3p do
        throwError "theorem indented proof split failed state check")
  let r3ThmTail :=
    "Throughout, we apply\n    f Theorem t_r3p\n  0 = 0\n  Proof\n   Then 0 = 0, as desired\n     := rfl\n"
  expectCmdRefusal "r3_f1_theorem_indented_proof_joined" (r3ThmSetup ++ r3ThmTail)
    (Layout.joinedCommandMessage "Theorem")
    (some (r3ThmSetup.utf8ByteSize + substrByte r3ThmTail "Theorem"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.t_r3p do
        throwError "theorem indented proof joined leaked state")

  -- Inline `Conjecture` joined onto wrapped `Throughout, we think of` and wrapped `Throughout, let`.
  expectCmdOk "r3_f1_ident_inline_conjecture_split"
    "Throughout, we think of IdA as\n  an embedding of Nat\nConjecture c_id_r3 0 =\n  0\n"
    (after := do
      let env ← getEnv
      let adopted := (Arta.Identification.adoptedInScope.getState env).map (·.convention)
      unless adopted == #[`Arta.StatementPeriodControls.idA_embed] &&
          env.contains `Arta.StatementPeriodControls.c_id_r3 do
        throwError "ident inline conjecture split failed state check")
  let r3IdTail :=
    "Throughout, we think of IdA as\n  an embedding of Nat Conjecture c_id_r3 0 =\n  0\n"
  expectCmdRefusal "r3_f1_ident_inline_conjecture_joined" r3IdTail
    (Layout.joinedCommandMessage "Conjecture")
    (some (substrByte r3IdTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Identification.adoptedInScope.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c_id_r3 do
        throwError "ident inline conjecture joined leaked state")

  let baseVarsR3 := (← getScope).varDecls.size
  expectCmdOk "r3_f1_let_inline_conjecture_split"
    "Throughout, let z_r3 :\n  Nat\nConjecture c_let_r3 0 =\n  0\n"
    (after := do
      let env ← getEnv
      unless (← getScope).varDecls.size > baseVarsR3 &&
          env.contains `Arta.StatementPeriodControls.c_let_r3 do
        throwError "let inline conjecture split failed state check")
  let r3LetTail := "Throughout, let z_r3 :\n  Nat Conjecture c_let_r3 0 =\n  0\n"
  expectCmdRefusal "r3_f1_let_inline_conjecture_joined" r3LetTail
    (Layout.joinedCommandMessage "Conjecture")
    (some (substrByte r3LetTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (← getScope).varDecls.size == baseVarsR3 &&
          !env.contains `Arta.StatementPeriodControls.c_let_r3 do
        throwError "let inline conjecture joined leaked state")

  -- Inline `Theorem` with `Proof` at col 0 (must refuse at `Theorem` without leaking `Nat.mul`).
  let r3ThmCol0Setup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Theorem t_r3_col0 0 = 0\"\n"
  expectCmdOk "r3_f1_inline_theorem_col0_proof_split"
    (r3ThmCol0Setup ++ "Throughout, we apply\n  f\nTheorem t_r3_col0 0 =\n  0\nProof\n  Then 0 = 0, as desired\n    := rfl\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.t_r3_col0 do
        throwError "inline theorem col0 proof split failed state check")
  let r3ThmCol0Tail :=
    "Throughout, we apply\n  f Theorem t_r3_col0 0 =\n  0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  expectCmdRefusal "r3_f1_inline_theorem_col0_proof_joined" (r3ThmCol0Setup ++ r3ThmCol0Tail)
    (Layout.joinedCommandMessage "Theorem")
    (some (r3ThmCol0Setup.utf8ByteSize + substrByte r3ThmCol0Tail "Theorem"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.t_r3_col0 do
        throwError "inline theorem col0 proof joined leaked state")

  -- Nested 3-way wrapped join ending in inline `Conjecture`.
  let r3NestedSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.sub \"g\"\n" ++
    "arta_application Nat.mul \"f Throughout, we apply g Conjecture c 0 = 0\"\n"
  expectCmdOk "r3_f1_nested_three_way_split"
    (r3NestedSetup ++ "Throughout, we apply\n  f\nThroughout, we apply\n  g\nConjecture c 0 =\n  0\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add, `Nat.sub] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "nested 3-way split failed state check")
  let r3NestedTail :=
    "Throughout, we apply\n  f Throughout, we apply\n  g Conjecture c 0 =\n  0\n"
  expectCmdRefusal "r3_f1_nested_three_way_joined" (r3NestedSetup ++ r3NestedTail)
    (Layout.joinedCommandMessage "Throughout")
    (some (r3NestedSetup.utf8ByteSize + secondSubstrByte r3NestedTail "Throughout"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "nested 3-way joined leaked state")

/-! ### 11. Known wrong readings, pinned until the wording rule refuses them -/

/-- One wording-join case that currently silently changes meaning instead of being refused:
the reader takes the second command's words as part of the first command's wording. -/
structure KnownWrongReading where
  id : String
  family : String
  fCol : Nat
  contCol : Nat
  reason : String
  source : String
  deriving Repr

private def r4ParenSetup : String :=
  "arta_application Nat.add \"f\"\n" ++
  "arta_application Nat.mul \"f Conjecture c True ∧ (for all x : Nat, x = x)\"\n"

private def r4ParenSplit (c1 c2 : Nat) : String :=
  r4ParenSetup ++
  "Throughout, we apply\n" ++ indentSpaces c1 ++ "f\n" ++
  "Conjecture c True ∧ (for all x :\n" ++ indentSpaces c2 ++ "Nat, x = x)\n"

private def r4ParenJoinTail (c1 c2 : Nat) : String :=
  "Throughout, we apply\n" ++ indentSpaces c1 ++ "f Conjecture c True ∧ (for all x :\n" ++
  indentSpaces c2 ++ "Nat, x = x)\n"

private def r4LetSetup : String :=
  "arta_application Nat.add \"f\"\n" ++
  "arta_application Nat.mul \"f Conjecture c let u := Nat.succ 0; u = 1\"\n"

private def r4LetSplit (c1 c2 : Nat) : String :=
  r4LetSetup ++
  "Throughout, we apply\n" ++ indentSpaces c1 ++ "f\n" ++
  "Conjecture c let u := Nat.succ\n" ++ indentSpaces c2 ++ "0; u = 1\n"

private def r4LetJoinTail (c1 c2 : Nat) : String :=
  "Throughout, we apply\n" ++ indentSpaces c1 ++ "f Conjecture c let u := Nat.succ\n" ++
  indentSpaces c2 ++ "0; u = 1\n"

private def mkParenKnownWrong (c1 c2 : Nat) : KnownWrongReading := {
  id := s!"r4_f1_paren_f{c1}_nat{c2}"
  family := "paren_quantifier"
  fCol := c1
  contCol := c2
  reason :=
    s!"Parenthesized quantifier join (f col {c1}, Nat col {c2} ≤ {c1}): Lean's `paren` " ++
    s!"clears `savedPos?` so the inner binder rescans at physical column {c1}, failing the " ++
    "suffix parse and silently activating `Nat.mul` while dropping `Conjecture c`."
  source := r4ParenSetup ++ r4ParenJoinTail c1 c2
}

private def mkLetKnownWrong (c1 c2 : Nat) : KnownWrongReading := {
  id := s!"r4_f1_let_f{c1}_z{c2}"
  family := "inline_let"
  fCol := c1
  contCol := c2
  reason :=
    s!"Inline `let` join (f col {c1}, `0` col {c2} ≤ joined `let` col {15 + c1}): Lean's " ++
    s!"`let` saves col 13 split vs col {15 + c1} joined, so `0` at col {c2} fails the suffix " ++
    "parse and silently activates `Nat.mul` while dropping `Conjecture c`."
  source := r4LetSetup ++ r4LetJoinTail c1 c2
}

/-- All 28 wording-join cases that this release reads wrongly. They are pinned, not fixed, because
refusing them needs the in-sync wording rule:
- 10 of 16 parenthesized quantifier joins (`f` cols 1–4, `Nat` cols 1–4 with `contCol ≤ fCol`);
- 18 of 28 inline `let` joins (`f` cols 1–4, `0` cols 14–20 with `contCol ≤ 15 + fCol`;
  col 13 already fails split and is excluded).

Every entry is pinned to its current wrong reading (succeeds, activates `Nat.mul`, omits
`Conjecture c`) so this suite fails on purpose as soon as the in-sync wording rule starts
refusing any of them — the exact mirror of Lane G's `KNOWN_WRONG_ACCEPTANCES`. -/
def KNOWN_WRONG_READINGS : List KnownWrongReading := [
  -- 10 of 16 parenthesized quantifier joins (`contCol ≤ fCol`)
  mkParenKnownWrong 1 1,
  mkParenKnownWrong 2 1, mkParenKnownWrong 2 2,
  mkParenKnownWrong 3 1, mkParenKnownWrong 3 2, mkParenKnownWrong 3 3,
  mkParenKnownWrong 4 1, mkParenKnownWrong 4 2, mkParenKnownWrong 4 3, mkParenKnownWrong 4 4,
  -- 18 of 28 inline `let` joins (`contCol ≤ 15 + fCol`, cols 14–20)
  mkLetKnownWrong 1 14, mkLetKnownWrong 1 15, mkLetKnownWrong 1 16,
  mkLetKnownWrong 2 14, mkLetKnownWrong 2 15, mkLetKnownWrong 2 16, mkLetKnownWrong 2 17,
  mkLetKnownWrong 3 14, mkLetKnownWrong 3 15, mkLetKnownWrong 3 16, mkLetKnownWrong 3 17,
  mkLetKnownWrong 3 18,
  mkLetKnownWrong 4 14, mkLetKnownWrong 4 15, mkLetKnownWrong 4 16, mkLetKnownWrong 4 17,
  mkLetKnownWrong 4 18, mkLetKnownWrong 4 19
]

/-- Pin a known wrong reading: fail if the reader starts refusing it or stops producing the
pinned wrong state (`active = #[Nat.mul]` and `Conjecture c` absent). -/
private def expectKnownWrongReading (entry : KnownWrongReading) : CheckM Unit :=
  recordCheck s!"known_wrong/{entry.id}" do
    let (errs, afterErr?) ← runCommands entry.source {} (after := do
      let env ← getEnv
      let act := Arta.Application.active.getState env
      unless act == #[`Nat.mul] do
        throwError "[KNOWN_WRONG_READING {entry.id} changed active op] expected #[Nat.mul], got {act}; update KNOWN_WRONG_READINGS"
      if env.contains `Arta.StatementPeriodControls.c then
        throwError "[KNOWN_WRONG_READING {entry.id} declared Conjecture c] update KNOWN_WRONG_READINGS")
    unless errs.isEmpty do
      let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
      throwError "[KNOWN_WRONG_READING {entry.id} turned refused — update KNOWN_WRONG_READINGS when the wording rule closes this] errors:\n  {rendered}"
    if let some err := afterErr? then
      throwError "{err}"

private def groupKnownWrongReadings : CheckM Unit := do
  -- 0. Inventory integrity: exact 10 + 18 = 28 unique IDs, matching the exact grids.
  recordCheck "known_wrong_inventory_exact_28" do
    let parenEntries := KNOWN_WRONG_READINGS.filter (·.family == "paren_quantifier")
    let letEntries := KNOWN_WRONG_READINGS.filter (·.family == "inline_let")
    unless KNOWN_WRONG_READINGS.length == 28 && parenEntries.length == 10 && letEntries.length == 18 do
      throwError "expected 28 KNOWN_WRONG_READINGS (10 paren_quantifier + 18 inline_let), got {KNOWN_WRONG_READINGS.length} ({parenEntries.length} + {letEntries.length})"
    let ids := KNOWN_WRONG_READINGS.map (·.id)
    unless ids.eraseDups.length == ids.length do
      throwError "duplicate IDs in KNOWN_WRONG_READINGS"
    let parenCoords := parenEntries.map fun e => (e.fCol, e.contCol)
    for c1 in [1, 2, 3, 4] do
      for c2 in [1, 2, 3, 4] do
        let pinned := parenCoords.contains (c1, c2)
        unless pinned == (c2 ≤ c1) do
          throwError "paren grid mismatch at ({c1}, {c2}): pinned={pinned}"
    let letCoords := letEntries.map fun e => (e.fCol, e.contCol)
    for c1 in [1, 2, 3, 4] do
      for c2 in [14, 15, 16, 17, 18, 19, 20] do
        let pinned := letCoords.contains (c1, c2)
        unless pinned == (c2 ≤ 15 + c1) do
          throwError "let grid mismatch at ({c1}, {c2}): pinned={pinned}"

  -- 1. Pin all 28 KNOWN_WRONG_READINGS (fails immediately if any starts being refused).
  for entry in KNOWN_WRONG_READINGS do
    expectKnownWrongReading entry

  -- 2. Parenthesized quantifier grid (16 splits + 6 non-pinned refused joins).
  let pinnedIds := KNOWN_WRONG_READINGS.map (·.id)
  for c1 in [1, 2, 3, 4] do
    for c2 in [1, 2, 3, 4] do
      expectCmdOk s!"r4_f1_paren_f{c1}_nat{c2}_split" (r4ParenSplit c1 c2)
        (after := do
          let env ← getEnv
          unless Arta.Application.active.getState env == #[`Nat.add] &&
              env.contains `Arta.StatementPeriodControls.c do
            throwError "paren split ({c1}, {c2}) failed state check")
      let joinId := s!"r4_f1_paren_f{c1}_nat{c2}"
      unless pinnedIds.contains joinId do
        let tail := r4ParenJoinTail c1 c2
        expectCmdRefusal s!"{joinId}_refused" (r4ParenSetup ++ tail)
          (Layout.joinedCommandMessage "Conjecture")
          (some (r4ParenSetup.utf8ByteSize + substrByte tail "Conjecture"))
          (after := do
            let env ← getEnv
            unless (Arta.Application.active.getState env).isEmpty &&
                !env.contains `Arta.StatementPeriodControls.c do
              throwError "paren refused join ({c1}, {c2}) leaked state")

  -- 3. Unparenthesized quantifier control (removing parentheses restores refusal at f=2, Nat=2).
  let r4NoParenSetup :=
    "arta_application Nat.add \"f\"\n" ++
    "arta_application Nat.mul \"f Conjecture c True ∧ for all x : Nat, x = x\"\n"
  expectCmdOk "r4_f1_unparenthesized_f2_nat2_split"
    (r4NoParenSetup ++ "Throughout, we apply\n  f\nConjecture c True ∧ for all x :\n  Nat, x = x\n")
    (after := do
      let env ← getEnv
      unless Arta.Application.active.getState env == #[`Nat.add] &&
          env.contains `Arta.StatementPeriodControls.c do
        throwError "unparenthesized split failed state check")
  let r4NoParenTail :=
    "Throughout, we apply\n  f Conjecture c True ∧ for all x :\n  Nat, x = x\n"
  expectCmdRefusal "r4_f1_unparenthesized_f2_nat2_joined" (r4NoParenSetup ++ r4NoParenTail)
    (Layout.joinedCommandMessage "Conjecture")
    (some (r4NoParenSetup.utf8ByteSize + substrByte r4NoParenTail "Conjecture"))
    (after := do
      let env ← getEnv
      unless (Arta.Application.active.getState env).isEmpty &&
          !env.contains `Arta.StatementPeriodControls.c do
        throwError "unparenthesized joined leaked state")

  -- 4. Inline `let` grid (28 splits + 10 non-pinned refused joins) and excluded col-13 control.
  for c1 in [1, 2, 3, 4] do
    for c2 in [14, 15, 16, 17, 18, 19, 20] do
      expectCmdOk s!"r4_f1_let_f{c1}_z{c2}_split" (r4LetSplit c1 c2)
        (after := do
          let env ← getEnv
          unless Arta.Application.active.getState env == #[`Nat.add] &&
              env.contains `Arta.StatementPeriodControls.c do
            throwError "let split ({c1}, {c2}) failed state check")
      let joinId := s!"r4_f1_let_f{c1}_z{c2}"
      unless pinnedIds.contains joinId do
        let tail := r4LetJoinTail c1 c2
        expectCmdRefusal s!"{joinId}_refused" (r4LetSetup ++ tail)
          (Layout.joinedCommandMessage "Conjecture")
          (some (r4LetSetup.utf8ByteSize + substrByte tail "Conjecture"))
          (after := do
            let env ← getEnv
            unless (Arta.Application.active.getState env).isEmpty &&
                !env.contains `Arta.StatementPeriodControls.c do
              throwError "let refused join ({c1}, {c2}) leaked state")

  -- Col 13 (`let` itself is at col 13 in split form) already fails split and is excluded from the 28-cell grid.
  recordCheck "r4_f1_let_col13_split_excluded" do
    let (errs, _) ← runCommands (r4LetSplit 2 13)
    if errs.isEmpty then
      throwError "expected split inline `let` at col 13 to fail, but it succeeded"

/-! ### 11. Proof-sentence layout position regressions -/

/-- Collect every syntax node of kind `kind` inside `stx` in preorder. -/
private partial def findSyntaxKind (stx : Syntax) (kind : Name) : Array Syntax := Id.run do
  let mut out : Array Syntax := if stx.getKind == kind then #[stx] else #[]
  for arg in stx.getArgs do
    out := out ++ findSyntaxKind arg kind
  return out

/-- Non-trivia token texts inside `stx` in preorder (ignoring whitespace and comments). -/
private partial def syntaxTokenText : Syntax → Array String
  | .missing => #[]
  | .atom _ v => #[v]
  | .ident _ raw _ _ => #[raw.toString]
  | .node _ _ args => args.flatMap syntaxTokenText

/-- Whether `stx` contains a `Preamble.predicateBinding` node with relation `rel` and RHS `rhs`. -/
private def hasBinderPred (stx : Syntax) (rel rhs : String) : Bool :=
  (findSyntaxKind stx ``Preamble.predicateBinding).any fun pb =>
    let (r, side) := Binders.predParts pb[0]
    let sideText := " ".intercalate (syntaxTokenText side.raw).toList
    r == rel && sideText == rhs

/-- Whether `stx` contains a `Lean.Parser.Term.app` node applying `head` to `numArgs` arguments. -/
private def hasTermApp (stx : Syntax) (head : String) (numArgs : Nat) : Bool :=
  (findSyntaxKind stx ``Lean.Parser.Term.app).any fun app =>
    app.getNumArgs == 2 &&
      (app[0].reprint.getD "").trimAscii.toString == head &&
      app[1].getNumArgs == numArgs

/-- Parse all top-level commands of `input` in the current environment without elaborating them,
returning the parsed command syntax nodes or the first parse error. -/
private def parseCommandList (input : String) :
    CommandElabM (Except String (Array Syntax)) := do
  let ictx := Parser.mkInputContext input "<period-control>"
  let env ← getEnv
  let scope ← getScope
  let pmctx : Parser.ParserModuleContext := {
    env
    options := {}
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let mut cmds : Array Syntax := #[]
  let mut pstate : Parser.ModuleParserState := {}
  let mut fuel := 50
  while fuel > 0 do
    fuel := fuel - 1
    let (stx, nextPstate, msgs) := Parser.parseCommand ictx pmctx pstate {}
    if msgs.hasErrors then
      let mut errStrs : Array String := #[]
      for m in msgs.toList do
        if m.severity == .error then
          errStrs := errStrs.push (← m.data.toString)
      return .error ("; ".intercalate errStrs.toList)
    if Parser.isTerminalCommand stx then break
    cmds := cmds.push stx
    pstate := nextPstate
  return .ok cmds

/-- Pin both the parsed syntax reading and the elaborated theorem reading (`declName`, no `sorry`,
and `checkType` on the declared `ConstantInfo`) of `input`. -/
private def expectProofReading (label : String) (declName : Name) (input : String)
    (checkType : ConstantInfo → CommandElabM Unit)
    (checkSyntax : Array Syntax → CommandElabM Unit) : CheckM Unit :=
  recordCheck label do
    let (errs, afterErr?) ← runCommands input {} (after := do
      let env ← getEnv
      let some info := env.find? declName
        | throwError "missing declaration {declName}"
      match info with
      | .thmInfo thm =>
        if thm.value.hasSorry then
          throwError "declaration {declName} proof contains sorry"
      | _ => throwError "declaration {declName} is not a theorem"
      checkType info)
    unless errs.isEmpty do
      let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
      throwError "expected commands to succeed, got errors:\n  {rendered}"
    if let some ae := afterErr? then
      throwError "post-state check failed: {ae}"
    match ← parseCommandList input with
    | .error msg => throwError "syntax re-parse failed: {msg}"
    | .ok cmds => checkSyntax cmds

private def checkTypeEq (declName : Name) (info : ConstantInfo)
    (mkExpected : TermElabM Expr) : CommandElabM Unit :=
  liftTermElabM do
    let expected ← mkExpected
    unless ← Meta.isDefEq info.type expected do
      throwError "{declName} type mismatch: got {info.type}, expected {expected}"

/-- Pin two spellings (`lhs`, `rhs`) of the same theorem (`declName`): both must parse and
elaborate cleanly with no `sorry` and matching type, their parsed command syntax trees must be
structurally equal (ignoring `SourceInfo` trivia/positions), and `checkSyntax` must hold on both. -/
private def expectEqualProofReadings (label : String) (declName : Name)
    (lhs rhs : String)
    (checkType : ConstantInfo → CommandElabM Unit)
    (checkSyntax : Array Syntax → CommandElabM Unit) : CheckM Unit :=
  recordCheck label do
    let checkOne (side : String) (input : String) : CommandElabM (Array Syntax) := do
      let (errs, afterErr?) ← runCommands input {} (after := do
        let env ← getEnv
        let some info := env.find? declName
          | throwError "{side}: missing declaration {declName}"
        match info with
        | .thmInfo thm =>
          if thm.value.hasSorry then
            throwError "{side}: declaration {declName} proof contains sorry"
        | _ => throwError "{side}: declaration {declName} is not a theorem"
        checkType info)
      unless errs.isEmpty do
        let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
        throwError "{side}: expected commands to succeed, got errors:\n  {rendered}"
      if let some ae := afterErr? then
        throwError "{side}: post-state check failed: {ae}"
      match ← parseCommandList input with
      | .error msg => throwError "{side}: syntax re-parse failed: {msg}"
      | .ok cmds => pure cmds
    let cmdsL ← checkOne "lhs" lhs
    let cmdsR ← checkOne "rhs" rhs
    checkSyntax cmdsL
    checkSyntax cmdsR
    -- `Syntax`'s `==` (`Syntax.structEq`) ignores `SourceInfo` and compares pre-resolved names.
    unless cmdsL == cmdsR do
      let fmtL := "\n".intercalate (cmdsL.toList.map fun c => (c.formatStx none false).pretty)
      let fmtR := "\n".intercalate (cmdsR.toList.map fun c => (c.formatStx none false).pretty)
      throwError "syntax trees differ:\n--- lhs ---\n{fmtL}\n--- rhs ---\n{fmtR}"

private def groupProofLayoutPosition : CheckM Unit := do
  -- 1. `Let x ∈ X` on a later proof line: flat, nested in a block, opening a scoped block,
  --    inside a case, after a two-line sentence, and as a contained sentence (same-line & multi-line).
  let checkForallSelf (name : Name) (info : ConstantInfo) : CommandElabM Unit :=
    checkTypeEq name info do
      Term.elabType (← `(∀ (X : Type), ∀ x : X, x = x))
  let checkHasLetMem (rhs : String) (cmds : Array Syntax) : CommandElabM Unit := do
    let lets := cmds.flatMap (findSyntaxKind · `Arta.letSentence)
    unless lets.any (hasBinderPred · "∈" rhs) do
      throwError "expected Arta.letSentence with binder predicate `∈ {rhs}`"

  expectProofReading "r736_let_flat" `Arta.StatementPeriodControls.r736_let_flat
    ("Theorem r736_let_flat\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  Let x ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r736_let_flat) (checkHasLetMem "X")

  expectProofReading "r736_let_nested_in_block" `Arta.StatementPeriodControls.r736_let_in_block
    ("Theorem r736_let_in_block\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We claim that ∀ x : X, x = x\n" ++
     "    We have (0 : Nat) = 0\n" ++
     "      := rfl\n" ++
     "    Let x ∈ X\n" ++
     "    Then x = x, as desired\n" ++
     "      := rfl\n" ++
     "  Then ∀ x : X, x = x, as desired\n" ++
     "    := this\n")
    (checkForallSelf `r736_let_in_block) fun cmds => do
      let claims := cmds.flatMap (findSyntaxKind · `Arta.weClaim)
      unless claims.any (fun cl => (findSyntaxKind cl `Arta.letSentence).any (hasBinderPred · "∈" "X")) do
        throwError "expected Arta.weClaim containing Arta.letSentence with `∈ X`"

  expectProofReading "r736_let_opens_scoped_block" `Arta.StatementPeriodControls.r736_let_opens_block
    ("Theorem r736_let_opens_block\n" ++
     "  Let X : Type\n" ++
     "  Then (∀ x : X, x = x) ∧ (1 : Nat) = 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∀ x : X, x = x, Let x ∈ X\n" ++
     "    Then x = x, as desired\n" ++
     "      := rfl\n" ++
     "  Then (1 : Nat) = 1, as desired\n" ++
     "    := rfl\n")
    (fun info => checkTypeEq `r736_let_opens_block info do
      Term.elabType (← `(∀ (X : Type), (∀ x : X, x = x) ∧ (1 : Nat) = 1)))
    fun cmds => do
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let ok := scopedNodes.any fun sc =>
        sc[0].getKind == `Arta.toSentence &&
          sc[0][3].getKind == `Arta.letSentence && hasBinderPred sc[0][3] "∈" "X"
      unless ok do
        throwError "expected Arta.scopedSentence opened by To..Let with `∈ X`"

  expectProofReading "r736_let_inside_case" `Arta.StatementPeriodControls.r736_let_in_case
    ("Theorem r736_let_in_case\n" ++
     "  Let X : Type\n" ++
     "  Let P : Prop\n" ++
     "  Suppose P ∨ ¬ P\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We consider the cases P and ¬ P\n" ++
     "    := ‹P ∨ ¬ P›\n" ++
     "  Case P\n" ++
     "    We have (0 : Nat) = 0\n" ++
     "      := rfl\n" ++
     "    Let x ∈ X\n" ++
     "    Then x = x, as desired\n" ++
     "      := rfl\n" ++
     "  Case ¬ P\n" ++
     "    We have (1 : Nat) = 1\n" ++
     "      := rfl\n" ++
     "    Let x ∈ X\n" ++
     "    Then x = x, as desired\n" ++
     "      := rfl\n")
    (fun info => checkTypeEq `r736_let_in_case info do
      Term.elabType (← `(∀ (X : Type) (P : Prop), P ∨ ¬ P → ∀ x : X, x = x)))
    fun cmds => do
      let cases := cmds.flatMap (findSyntaxKind · `Arta.caseSentence)
      unless cases.size == 2 &&
          cases.all (fun cs => (findSyntaxKind cs `Arta.letSentence).any (hasBinderPred · "∈" "X")) do
        throwError "expected 2 Arta.caseSentence nodes each containing Arta.letSentence with `∈ X`"

  expectProofReading "r736_let_after_two_line_sentence"
    `Arta.StatementPeriodControls.r736_let_after_two_lines
    ("Theorem r736_let_after_two_lines\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) +\n" ++
     "    0 = 0\n" ++
     "    := rfl\n" ++
     "  Let x ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r736_let_after_two_lines) (checkHasLetMem "X")

  expectProofReading "r736_let_contained_same_line" `Arta.StatementPeriodControls.r736_let_contained
    ("Theorem r736_let_contained\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∀ x : X, x = x, Let x ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r736_let_contained) fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.letSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected Arta.toSentence containing Arta.letSentence with `∈ X`"

  expectProofReading "r736_let_contained_multiline"
    `Arta.StatementPeriodControls.r736_let_contained_multiline
    ("Theorem r736_let_contained_multiline\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∀ x : X,\n" ++
     "    x = x, Let x ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r736_let_contained_multiline) fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.letSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected multi-line Arta.toSentence containing Arta.letSentence with `∈ X`"

  -- 2. `Choose` on a later proof line: flat, nested in a block, opening a scoped block,
  --    inside a case, after a two-line sentence, and as a contained sentence (same-line & multi-line).
  let checkExistsSelf (name : Name) (info : ConstantInfo) : CommandElabM Unit :=
    checkTypeEq name info do
      Term.elabType (← `(∀ (X : Type), (∃ x : X, x = x) → ∃ x : X, x = x))
  let checkHasChooseMem (rhs : String) (cmds : Array Syntax) : CommandElabM Unit := do
    let chooses := cmds.flatMap (findSyntaxKind · `Arta.chooseSentence)
    unless chooses.any (hasBinderPred · "∈" rhs) do
      throwError "expected Arta.chooseSentence with binder predicate `∈ {rhs}`"

  expectProofReading "r736_choose_flat" `Arta.StatementPeriodControls.r736_choose_flat
    ("Theorem r736_choose_flat\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  Choose x ∈ X such that x = x\n" ++
     "    := ‹∃ x : X, x = x›\n" ++
     "  Then ∃ x : X, x = x, as desired\n" ++
     "    := ⟨x, rfl⟩\n")
    (checkExistsSelf `r736_choose_flat) (checkHasChooseMem "X")

  expectProofReading "r736_choose_nested_in_block" `Arta.StatementPeriodControls.r736_choose_in_block
    ("Theorem r736_choose_in_block\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We claim that ∃ x : X, x = x\n" ++
     "    We have (0 : Nat) = 0\n" ++
     "      := rfl\n" ++
     "    Choose x ∈ X such that x = x\n" ++
     "      := ‹∃ x : X, x = x›\n" ++
     "    Then ∃ x : X, x = x, as desired\n" ++
     "      := ⟨x, rfl⟩\n" ++
     "  Then ∃ x : X, x = x, as desired\n" ++
     "    := this\n")
    (checkExistsSelf `r736_choose_in_block) fun cmds => do
      let claims := cmds.flatMap (findSyntaxKind · `Arta.weClaim)
      unless claims.any (fun cl => (findSyntaxKind cl `Arta.chooseSentence).any (hasBinderPred · "∈" "X")) do
        throwError "expected Arta.weClaim containing Arta.chooseSentence with `∈ X`"

  expectProofReading "r736_choose_opens_scoped_block"
    `Arta.StatementPeriodControls.r736_choose_opens_block
    ("Theorem r736_choose_opens_block\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then (∃ x : X, x = x) ∧ (1 : Nat) = 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∃ x : X, x = x, Choose x ∈ X such that x = x\n" ++
     "      := ‹∃ x : X, x = x›\n" ++
     "    Then ∃ x : X, x = x, as desired\n" ++
     "      := ⟨x, rfl⟩\n" ++
     "  Then (1 : Nat) = 1, as desired\n" ++
     "    := rfl\n")
    (fun info => checkTypeEq `r736_choose_opens_block info do
      Term.elabType (← `(∀ (X : Type), (∃ x : X, x = x) → (∃ x : X, x = x) ∧ (1 : Nat) = 1)))
    fun cmds => do
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let ok := scopedNodes.any fun sc =>
        sc[0].getKind == `Arta.toSentence &&
          sc[0][3].getKind == `Arta.chooseSentence && hasBinderPred sc[0][3] "∈" "X"
      unless ok do
        throwError "expected Arta.scopedSentence opened by To..Choose with `∈ X`"

  expectProofReading "r736_choose_inside_case" `Arta.StatementPeriodControls.r736_choose_in_case
    ("Theorem r736_choose_in_case\n" ++
     "  Let X : Type\n" ++
     "  Let P : Prop\n" ++
     "  Suppose P ∨ ¬ P\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We consider the cases P and ¬ P\n" ++
     "    := ‹P ∨ ¬ P›\n" ++
     "  Case P\n" ++
     "    We have (0 : Nat) = 0\n" ++
     "      := rfl\n" ++
     "    Choose x ∈ X such that x = x\n" ++
     "      := ‹∃ x : X, x = x›\n" ++
     "    Then ∃ x : X, x = x, as desired\n" ++
     "      := ⟨x, rfl⟩\n" ++
     "  Case ¬ P\n" ++
     "    We have (1 : Nat) = 1\n" ++
     "      := rfl\n" ++
     "    Choose x ∈ X such that x = x\n" ++
     "      := ‹∃ x : X, x = x›\n" ++
     "    Then ∃ x : X, x = x, as desired\n" ++
     "      := ⟨x, rfl⟩\n")
    (fun info => checkTypeEq `r736_choose_in_case info do
      Term.elabType (← `(∀ (X : Type) (P : Prop), P ∨ ¬ P → (∃ x : X, x = x) → ∃ x : X, x = x)))
    fun cmds => do
      let cases := cmds.flatMap (findSyntaxKind · `Arta.caseSentence)
      unless cases.size == 2 &&
          cases.all (fun cs => (findSyntaxKind cs `Arta.chooseSentence).any (hasBinderPred · "∈" "X")) do
        throwError "expected 2 Arta.caseSentence nodes each containing Arta.chooseSentence with `∈ X`"

  expectProofReading "r736_choose_after_two_line_sentence"
    `Arta.StatementPeriodControls.r736_choose_after_two_lines
    ("Theorem r736_choose_after_two_lines\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) +\n" ++
     "    0 = 0\n" ++
     "    := rfl\n" ++
     "  Choose x ∈ X such that x = x\n" ++
     "    := ‹∃ x : X, x = x›\n" ++
     "  Then ∃ x : X, x = x, as desired\n" ++
     "    := ⟨x, rfl⟩\n")
    (checkExistsSelf `r736_choose_after_two_lines) (checkHasChooseMem "X")

  expectProofReading "r736_choose_contained_same_line"
    `Arta.StatementPeriodControls.r736_choose_contained
    ("Theorem r736_choose_contained\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∃ x : X, x = x, Choose x ∈ X such that x = x\n" ++
     "    := ‹∃ x : X, x = x›\n" ++
     "  Then ∃ x : X, x = x, as desired\n" ++
     "    := ⟨x, rfl⟩\n")
    (checkExistsSelf `r736_choose_contained) fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.chooseSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected Arta.toSentence containing Arta.chooseSentence with `∈ X`"

  expectProofReading "r736_choose_contained_multiline"
    `Arta.StatementPeriodControls.r736_choose_contained_multiline
    ("Theorem r736_choose_contained_multiline\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that ∃ x : X,\n" ++
     "    x = x, Choose x ∈ X such that x = x\n" ++
     "      := ‹∃ x : X, x = x›\n" ++
     "  Then ∃ x : X, x = x, as desired\n" ++
     "    := ⟨x, rfl⟩\n")
    (checkExistsSelf `r736_choose_contained_multiline) fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.chooseSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected multi-line Arta.toSentence containing Arta.chooseSentence with `∈ X`"

  -- 3. `ArtaReader/Almanac/Sets.lean:231-234` verbatim (`Theorem equal_of_membership_eq`).
  expectProofReading "r736_sets_equal_of_membership_eq"
    `Arta.StatementPeriodControls.equal_of_membership_eq
    ("Theorem equal_of_membership\n" ++
     "  Let X be a set\n" ++
     "  Let A, B ⊆ X\n" ++
     "  Suppose ∀ x, x ∈ A ↔ x ∈ B\n" ++
     "  Then A = B\n" ++
     "Proof\n" ++
     "  Because ∀ x, x ∈ A ↔ x ∈ B, A = B, as desired\n" ++
     "    := Set.ext (‹∀ x, x ∈ A ↔ x ∈ B›)\n\n" ++
     "Theorem equal_of_membership_eq\n" ++
     "  Let X be a set\n" ++
     "  Let A, B ⊆ X\n" ++
     "  Suppose ∀ x, (x ∈ A) = (x ∈ B)\n" ++
     "  Then A = B\n" ++
     "Proof\n" ++
     "  It suffices to show that ∀ x, x ∈ A ↔ x ∈ B\n" ++
     "    := equal_of_membership\n" ++
     "  Let x ∈ X\n" ++
     "  We have (x ∈ A) = (x ∈ B)\n" ++
     "    := ‹∀ x, (x ∈ A) = (x ∈ B)› x\n" ++
     "  Thus x ∈ A ↔ x ∈ B, as desired\n" ++
     "    := eq_iff_iff.mp this\n")
    (fun info => do
      unless info.levelParams.length == 1 do
        throwError "expected 1 universe parameter on equal_of_membership_eq, got {info.levelParams}"
      let ty0 := info.type.instantiateLevelParams info.levelParams [.zero]
      liftTermElabM do
        let expected ← Term.elabType
          (← `(∀ {X : Type} {A B : Set X}, (∀ x : X, (x ∈ A) = (x ∈ B)) → A = B))
        unless ← Meta.isDefEq ty0 expected do
          throwError "equal_of_membership_eq type mismatch: got {ty0}, expected {expected}")
    fun cmds => do
      unless cmds.size == 2 do
        throwError "expected 2 Theorem commands, got {cmds.size}"
      let lets := findSyntaxKind cmds[1]! `Arta.letSentence
      unless lets.any (hasBinderPred · "∈" "X") do
        throwError "expected Arta.letSentence with `∈ X` in equal_of_membership_eq"

  -- 4. `checkProofSegmentsInSentence` coverage (`Sentence.lean:439` and `:449`):
  --    later-line `Choose` justification ending with `2.` (line 439 `firstPrefixOk`),
  --    and later-line `Let x ∈ X. Then ...` same-line period refusal (line 449 `segSameLine`).
  expectProofReading "r736_choose_just_period_guard_line439"
    `Arta.StatementPeriodControls.r736_choose_just_period_guard
    ("Theorem r736_choose_just_period_guard\n" ++
     "  ∃ x : SciVal, x = 2\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  Choose x ∈ SciVal such that x = 2\n" ++
     "    := scival_exists_at 2.\n" ++
     "  Then ∃ x : SciVal, x = 2, as desired\n" ++
     "    := ⟨x, ‹x = 2›⟩\n")
    (fun info => checkTypeEq `r736_choose_just_period_guard info do
      Term.elabType (← `(∃ x : SciVal, x = 2)))
    (checkHasChooseMem "SciVal")

  let letDotPre :=
    "Theorem r736_let_same_line_dot\n" ++
    "  Let X : Type\n" ++
    "  Then ∀ x : X, x = x\n" ++
    "Proof\n" ++
    "  We have (0 : Nat) = 0\n" ++
    "    := rfl\n" ++
    "  Let x ∈ X"
  let letDotPost := ". Then x = x, as desired\n    := rfl\n"
  expectCmdRefusal "r736_let_same_line_dot_refusal_line449" (letDotPre ++ letDotPost)
    Layout.sameLinePeriodMessage (some letDotPre.utf8ByteSize)

  -- 5. Contained-sentence wrapped-argument guards:
  --    an application's argument wraps to col 4, strictly left of the contained sentence's first
  --    word (`We` / `Because` / `By` at col 30), while still right of the outer line margin (col 2).
  --    These pass already at a947bb0 and fail if a fix saves `start` instead of `Layout.lineMarginPos`.
  expectProofReading "r736_1_contained_formula_wrap_left"
    `Arta.StatementPeriodControls.r736_contained_formula_wrap
    ("Theorem r736_contained_formula_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that wrapPred 1 1, We have wrapPred 1\n" ++
     "    1, as desired\n" ++
     "    := rfl\n")
    (fun info => checkTypeEq `r736_contained_formula_wrap info do
      Term.elabType (← `(wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => hasTermApp t[3] "wrapPred" 2) do
        throwError "expected Arta.toSentence whose contained formula applies `wrapPred` to 2 arguments"

  expectProofReading "r736_1_contained_reason_because_wrap_left"
    `Arta.StatementPeriodControls.r736_contained_reason_because_wrap
    ("Theorem r736_contained_reason_because_wrap\n" ++
     "  Suppose wrapPred 1 1\n" ++
     "  Then wrapPred 1 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that wrapPred 1 1, Because wrapPred 1\n" ++
     "    1, wrapPred 1 1, as desired\n" ++
     "    := ‹wrapPred 1 1›\n")
    (fun info => checkTypeEq `r736_contained_reason_because_wrap info do
      Term.elabType (← `(wrapPred 1 1 → wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      let ok := tos.any fun t =>
        (findSyntaxKind t[3] `Arta.becauseReason).any fun r => hasTermApp r[1] "wrapPred" 2
      unless ok do
        throwError "expected Arta.toSentence whose Arta.becauseReason applies `wrapPred` to 2 arguments"

  expectProofReading "r736_1_contained_reason_by_wrap_left"
    `Arta.StatementPeriodControls.r736_contained_reason_by_wrap
    ("Theorem r736_contained_reason_by_wrap\n" ++
     "  Suppose ∀ n : Nat, wrapPred n n, and call this h\n" ++
     "  Then wrapPred 1 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that wrapPred 1 1, By h\n" ++
     "    1, wrapPred 1 1, as desired\n" ++
     "    := h 1\n")
    (fun info => checkTypeEq `r736_contained_reason_by_wrap info do
      Term.elabType (← `((∀ n : Nat, wrapPred n n) → wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      let ok := tos.any fun t =>
        (findSyntaxKind t[3] `Arta.byCited).any fun r => hasTermApp r "h" 1
      unless ok do
        throwError "expected Arta.toSentence whose Arta.byCited applies `h` to 1 argument"

  -- 6. `defineSentence` layout-position regressions:
  --    `Structure.lean:4747` must preserve `readSentenceFn`'s `Layout.lineMarginPos` instead of
  --    overwriting `c.savedPos?` with `Define`'s mid-line column (`Corpus/OpenAIMath/F049Lemma21.lean:134-138`).
  expectProofReading "r736_1_numbered_define_unique_wrap"
    `Arta.StatementPeriodControls.r736_numbered_define_unique
    ("Theorem r736_numbered_define_unique\n" ++
     "  ∃ u : Nat, ∀ n : Nat, u + n = 0 + n\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  (2.3) Define u to be the unique u ∈ Nat such that\n" ++
     "      ∀ n : Nat,\n" ++
     "        u + n =\n" ++
     "          0 + n\n" ++
     "    := ⟨0, fun _ ↦ rfl, fun y hy ↦ hy 0⟩\n" ++
     "  By 2.3, ∃ u : Nat, ∀ n : Nat, u + n = 0 + n, as desired\n" ++
     "    := ⟨u, ‹∀ n : Nat, u + n = 0 + n›⟩\n")
    (fun info => checkTypeEq `r736_numbered_define_unique info do
      Term.elabType (← `(∃ u : Nat, ∀ n : Nat, u + n = 0 + n)))
    fun cmds => do
      let disps := cmds.flatMap (findSyntaxKind · `Arta.numberedDisplay)
      let ok := disps.any fun d =>
        let defs := findSyntaxKind d[3] `Arta.defineSentence
        defs.any fun ds =>
          !(findSyntaxKind ds `Arta.definePropertiesSentence).isEmpty &&
            (findSyntaxKind ds `Arta.definePropertiesBlock).isEmpty &&
            !(findSyntaxKind ds `Arta.justification).isEmpty &&
            hasBinderPred ds "∈" "Nat"
      unless ok do
        throwError "expected Arta.numberedDisplay containing Arta.definePropertiesSentence with `∈ Nat` and justification"

  expectProofReading "r736_1_numbered_define_unique_block"
    `Arta.StatementPeriodControls.r736_numbered_define_block
    ("Theorem r736_numbered_define_block\n" ++
     "  ∃ u : Nat, u = 0\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  (2.3) Define u to be the unique u ∈ Nat such that\n" ++
     "      u = 0\n" ++
     "    Then ∃ value : Nat, value = 0 ∧ ∀ other : Nat, other = 0 → other = value, as desired\n" ++
     "      := ⟨0, rfl, fun _ h ↦ h⟩\n" ++
     "  By 2.3, ∃ u : Nat, u = 0, as desired\n" ++
     "    := ⟨u, ‹u = 0›⟩\n")
    (fun info => checkTypeEq `r736_numbered_define_block info do
      Term.elabType (← `(∃ u : Nat, u = 0)))
    fun cmds => do
      let disps := cmds.flatMap (findSyntaxKind · `Arta.numberedDisplay)
      let ok := disps.any fun d =>
        let defs := findSyntaxKind d[3] `Arta.defineSentence
        defs.any fun ds =>
          !(findSyntaxKind ds `Arta.definePropertiesBlock).isEmpty &&
            (findSyntaxKind ds `Arta.definePropertiesSentence).isEmpty &&
            hasBinderPred ds "∈" "Nat"
      unless ok do
        throwError "expected Arta.numberedDisplay containing Arta.definePropertiesBlock with `∈ Nat`"

  expectProofReading "r736_1_to_define_term_wrap_left"
    `Arta.StatementPeriodControls.r736_to_define_term_wrap
    ("Theorem r736_to_define_term_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  To prove that wrapPred 1 1, Define p = wrapPred 1\n" ++
     "    1\n" ++
     "  Then p, as desired\n" ++
     "    := rfl\n")
    (fun info => checkTypeEq `r736_to_define_term_wrap info do
      Term.elabType (← `(wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      let ok := tos.any fun t =>
        t[3].getKind == `Arta.defineSentence &&
          !(findSyntaxKind t[3] `Arta.defineTermSentence).isEmpty &&
          hasTermApp t[3] "wrapPred" 2
      unless ok do
        throwError "expected Arta.toSentence containing Arta.defineTermSentence applying `wrapPred` to 2 arguments"

  expectProofReading "r736_1_flat_define_unique_regression"
    `Arta.StatementPeriodControls.r736_flat_define_unique
    ("Theorem r736_flat_define_unique\n" ++
     "  ∃ u : Nat, u = 0\n" ++
     "Proof\n" ++
     "  We have (0 : Nat) = 0\n" ++
     "    := rfl\n" ++
     "  Define u to be the unique u ∈ Nat such that\n" ++
     "      u = 0\n" ++
     "    := ⟨0, rfl, fun _ h ↦ h⟩\n" ++
     "  Define v to be the unique v ∈ Nat such that\n" ++
     "      v = u\n" ++
     "    Then ∃ value : Nat, value = u ∧ ∀ other : Nat, other = u → other = value, as desired\n" ++
     "      := ⟨u, rfl, fun _ h ↦ h⟩\n" ++
     "  We have v = 0\n" ++
     "    := Eq.trans ‹v = u› ‹u = 0›\n" ++
     "  Then ∃ u : Nat, u = 0, as desired\n" ++
     "    := ⟨v, ‹v = 0›⟩\n")
    (fun info => checkTypeEq `r736_flat_define_unique info do
      Term.elabType (← `(∃ u : Nat, u = 0)))
    fun cmds => do
      let defs := cmds.flatMap (findSyntaxKind · `Arta.defineSentence)
      let hasSent := defs.any fun ds => !(findSyntaxKind ds `Arta.definePropertiesSentence).isEmpty
      let hasBlk := defs.any fun ds => !(findSyntaxKind ds `Arta.definePropertiesBlock).isEmpty
      unless defs.size == 2 && hasSent && hasBlk do
        throwError "expected 2 flat Arta.defineSentence nodes (one justification, one construction block)"

  -- 7. Leading-comment sibling trees and wrapped bindings:
  --    saving `Layout.lineMarginPos` before `boundedEndChecked` lets a leading block comment
  --    pull the margin left and silently regroup aligned sibling sentences (`Let`, `Choose` into
  --    `scopedSentence`; `thus` into a `consequence`). Pin each theorem with its leading comment
  --    against equal-width spaces to the exact same parsed syntax tree and sibling structure.
  let checkProofSiblings (expected : Nat) (cmds : Array Syntax) : CommandElabM Unit := do
    let seqs := cmds.flatMap (findSyntaxKind · ``Lean.Parser.Tactic.tacticSeq1Indented)
    let some topSeq := seqs[0]?
      | throwError "expected proof tacticSeq1Indented"
    let n := topSeq[0].getSepArgs.size
    unless n == expected do
      throwError "expected {expected} sibling proof sentences, got {n}"

  -- 7a. `r741_plain` (`Let` sibling tree, `/-π-/` vs 8 spaces).
  expectEqualProofReadings "r741_let_comment_vs_spaces"
    `Arta.StatementPeriodControls.r741_plain
    ("Theorem r741_plain\n" ++
     "  ∀ x y : Nat, x = x ∧ y = y\n" ++
     "Proof\n" ++
     "        Let x\n" ++
     "  /-π-/ Let y\n" ++
     "        Then x = x ∧ y = y, as desired\n" ++
     "          := ⟨rfl, rfl⟩\n")
    ("Theorem r741_plain\n" ++
     "  ∀ x y : Nat, x = x ∧ y = y\n" ++
     "Proof\n" ++
     "        Let x\n" ++
     "        Let y\n" ++
     "        Then x = x ∧ y = y, as desired\n" ++
     "          := ⟨rfl, rfl⟩\n")
    (fun info => checkTypeEq `r741_plain info do
      Term.elabType (← `(∀ x y : Nat, x = x ∧ y = y)))
    fun cmds => do
      checkProofSiblings 3 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let lets := cmds.flatMap (findSyntaxKind · `Arta.letSentence)
      let gens := cmds.flatMap (findSyntaxKind · `Arta.generalSentence)
      unless scopedNodes.isEmpty && lets.size == 2 && gens.size == 1 do
        throwError "expected 3 siblings (2 letSentence, 1 generalSentence, 0 scopedSentence), got lets={lets.size}, gens={gens.size}, scoped={scopedNodes.size}"

  -- 7b. `r741_paired` (`thus` sibling tree, `/- α -/` vs 10 spaces).
  expectEqualProofReadings "r741_thus_comment_vs_spaces"
    `Arta.StatementPeriodControls.r741_paired
    ("Theorem r741_paired\n" ++
     "  (0 : Nat) = 0 ∧ (0 : Nat) = 0\n" ++
     "Proof\n" ++
     "  /- α -/ We have (0 : Nat) = 0\n" ++
     "            := rfl\n" ++
     "          thus (0 : Nat) = 0 ∧ (0 : Nat) = 0, as desired\n" ++
     "            := ⟨this, this⟩\n")
    ("Theorem r741_paired\n" ++
     "  (0 : Nat) = 0 ∧ (0 : Nat) = 0\n" ++
     "Proof\n" ++
     "          We have (0 : Nat) = 0\n" ++
     "            := rfl\n" ++
     "          thus (0 : Nat) = 0 ∧ (0 : Nat) = 0, as desired\n" ++
     "            := ⟨this, this⟩\n")
    (fun info => checkTypeEq `r741_paired info do
      Term.elabType (← `((0 : Nat) = 0 ∧ (0 : Nat) = 0)))
    fun cmds => do
      checkProofSiblings 2 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let gens := cmds.flatMap (findSyntaxKind · `Arta.generalSentence)
      let cons := cmds.flatMap (findSyntaxKind · `Arta.consequence)
      unless scopedNodes.isEmpty && gens.size == 2 && cons.isEmpty do
        throwError "expected 2 sibling generalSentence nodes (0 consequence, 0 scopedSentence), got gens={gens.size}, cons={cons.size}, scoped={scopedNodes.size}"

  -- 7c. `Choose` sibling tree (`/-π-/` vs 8 spaces).
  expectEqualProofReadings "r741_choose_comment_vs_spaces"
    `Arta.StatementPeriodControls.r741_choose
    ("Theorem r741_choose\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "        We have (0 : Nat) = 0\n" ++
     "          := rfl\n" ++
     "  /-π-/ Choose x ∈ X such that x = x\n" ++
     "          := ‹∃ x : X, x = x›\n" ++
     "        Then ∃ x : X, x = x, as desired\n" ++
     "          := ⟨x, rfl⟩\n")
    ("Theorem r741_choose\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "        We have (0 : Nat) = 0\n" ++
     "          := rfl\n" ++
     "        Choose x ∈ X such that x = x\n" ++
     "          := ‹∃ x : X, x = x›\n" ++
     "        Then ∃ x : X, x = x, as desired\n" ++
     "          := ⟨x, rfl⟩\n")
    (checkExistsSelf `r741_choose)
    fun cmds => do
      checkProofSiblings 3 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let chooses := cmds.flatMap (findSyntaxKind · `Arta.chooseSentence)
      let gens := cmds.flatMap (findSyntaxKind · `Arta.generalSentence)
      unless scopedNodes.isEmpty && chooses.size == 1 && gens.size == 2 &&
          chooses.all (hasBinderPred · "∈" "X") do
        throwError "expected 3 siblings (1 chooseSentence with `∈ X`, 2 generalSentence, 0 scopedSentence), got chooses={chooses.size}, gens={gens.size}, scoped={scopedNodes.size}"

  -- 7d. Comment-prefixed sentences whose bindings wrap to a later line (`Let`, first-line `Let`, `Choose`).
  expectEqualProofReadings "r741_let_wrapped_binding_vs_spaces"
    `Arta.StatementPeriodControls.r741_let_wrap
    ("Theorem r741_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x y : X, x = x ∧ y = y\n" ++
     "Proof\n" ++
     "        Let x ∈ X\n" ++
     "  /-π-/ Let y\n" ++
     "          ∈ X\n" ++
     "        Then x = x ∧ y = y, as desired\n" ++
     "          := ⟨rfl, rfl⟩\n")
    ("Theorem r741_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x y : X, x = x ∧ y = y\n" ++
     "Proof\n" ++
     "        Let x ∈ X\n" ++
     "        Let y\n" ++
     "          ∈ X\n" ++
     "        Then x = x ∧ y = y, as desired\n" ++
     "          := ⟨rfl, rfl⟩\n")
    (fun info => checkTypeEq `r741_let_wrap info do
      Term.elabType (← `(∀ (X : Type), ∀ x y : X, x = x ∧ y = y)))
    fun cmds => do
      checkProofSiblings 3 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let lets := cmds.flatMap (findSyntaxKind · `Arta.letSentence)
      unless scopedNodes.isEmpty && lets.size == 2 && lets.all (hasBinderPred · "∈" "X") do
        throwError "expected 3 siblings (2 letSentence with `∈ X`, 0 scopedSentence), got lets={lets.size}, scoped={scopedNodes.size}"

  expectEqualProofReadings "r741_first_let_wrapped_binding_vs_spaces"
    `Arta.StatementPeriodControls.r741_first_let_wrap
    ("Theorem r741_first_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  /- α -/ Let x\n" ++
     "            ∈ X\n" ++
     "          Then x = x, as desired\n" ++
     "            := rfl\n")
    ("Theorem r741_first_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "          Let x\n" ++
     "            ∈ X\n" ++
     "          Then x = x, as desired\n" ++
     "            := rfl\n")
    (checkForallSelf `r741_first_let_wrap)
    fun cmds => do
      checkProofSiblings 2 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let lets := cmds.flatMap (findSyntaxKind · `Arta.letSentence)
      unless scopedNodes.isEmpty && lets.size == 1 && lets.all (hasBinderPred · "∈" "X") do
        throwError "expected 2 siblings (1 letSentence with `∈ X`, 0 scopedSentence), got lets={lets.size}, scoped={scopedNodes.size}"

  expectEqualProofReadings "r741_choose_wrapped_binding_vs_spaces"
    `Arta.StatementPeriodControls.r741_choose_wrap
    ("Theorem r741_choose_wrap\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "        We have (0 : Nat) = 0\n" ++
     "          := rfl\n" ++
     "  /-π-/ Choose x\n" ++
     "          ∈ X\n" ++
     "          such that x = x\n" ++
     "          := ‹∃ x : X, x = x›\n" ++
     "        Then ∃ x : X, x = x, as desired\n" ++
     "          := ⟨x, rfl⟩\n")
    ("Theorem r741_choose_wrap\n" ++
     "  Let X : Type\n" ++
     "  Suppose ∃ x : X, x = x\n" ++
     "  Then ∃ x : X, x = x\n" ++
     "Proof\n" ++
     "        We have (0 : Nat) = 0\n" ++
     "          := rfl\n" ++
     "        Choose x\n" ++
     "          ∈ X\n" ++
     "          such that x = x\n" ++
     "          := ‹∃ x : X, x = x›\n" ++
     "        Then ∃ x : X, x = x, as desired\n" ++
     "          := ⟨x, rfl⟩\n")
    (checkExistsSelf `r741_choose_wrap)
    fun cmds => do
      checkProofSiblings 3 cmds
      let scopedNodes := cmds.flatMap (findSyntaxKind · ``Arta.scopedSentence)
      let chooses := cmds.flatMap (findSyntaxKind · `Arta.chooseSentence)
      unless scopedNodes.isEmpty && chooses.size == 1 && chooses.all (hasBinderPred · "∈" "X") do
        throwError "expected 3 siblings (1 chooseSentence with `∈ X`, 0 scopedSentence), got chooses={chooses.size}, scoped={scopedNodes.size}"

  -- 8. Continuation-line contained sentences (as in `Corpus/OpenAIMath/F132Composition.lean`):
  --    a contained sentence (`unread = false`) has no margin of its own; its forms see the
  --    enclosing block-level sentence's column projected onto the contained sentence's line
  --    (`Layout.marginPosOnLine c start savedCol`).
  let justIndentMsg : String := "justification is not indented more deeply than its sentence"

  -- 8a. Shape of `F132Composition.lean:41-43` (contained sentence on col 6, `:=` on col 4) vs one-line.
  expectEqualProofReadings "r744_f132_lines_41_43_shape"
    `Arta.StatementPeriodControls.r744_f132_41_43
    ("Theorem r744_f132_41_43\n" ++
     "  Suppose (0 : Nat) = 0, and call this h0\n" ++
     "  Then (0 : Nat) = 0\n" ++
     "Proof\n" ++
     "  To prove that (0 : Nat) = 0,\n" ++
     "      by h0, (0 : Nat) = 0, as desired\n" ++
     "    := h0\n")
    ("Theorem r744_f132_41_43\n" ++
     "  Suppose (0 : Nat) = 0, and call this h0\n" ++
     "  Then (0 : Nat) = 0\n" ++
     "Proof\n" ++
     "  To prove that (0 : Nat) = 0, by h0, (0 : Nat) = 0, as desired := h0\n")
    (fun info => checkTypeEq `r744_f132_41_43 info do
      Term.elabType (← `((0 : Nat) = 0 → (0 : Nat) = 0)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      let ok := tos.any fun t =>
        t[3].getKind == `Arta.generalSentence &&
          !(findSyntaxKind t[3] `Arta.byCited).isEmpty &&
          !(findSyntaxKind t[3] `Arta.justification).isEmpty
      unless ok do
        throwError "expected Arta.toSentence containing Arta.generalSentence with Arta.byCited and Arta.justification"

  -- 8b. Shape of `F132Composition.lean:48-53` (wrapped `To` and multi-line contained sentence, `:=` on col 4) vs one-line.
  expectEqualProofReadings "r744_f132_lines_48_53_wrapped_shape"
    `Arta.StatementPeriodControls.r744_f132_48_53
    ("Theorem r744_f132_48_53\n" ++
     "  Suppose (0 : Nat) + 0 = 0 + 0, and call this h0\n" ++
     "  Then (0 : Nat) + 0 = 0 + 0\n" ++
     "Proof\n" ++
     "  To prove that (0 : Nat) + 0 =\n" ++
     "      0 + 0,\n" ++
     "      by h0,\n" ++
     "        (0 : Nat) + 0 =\n" ++
     "          0 + 0, as desired\n" ++
     "    := h0\n")
    ("Theorem r744_f132_48_53\n" ++
     "  Suppose (0 : Nat) + 0 = 0 + 0, and call this h0\n" ++
     "  Then (0 : Nat) + 0 = 0 + 0\n" ++
     "Proof\n" ++
     "  To prove that (0 : Nat) + 0 = 0 + 0, by h0, (0 : Nat) + 0 = 0 + 0, as desired := h0\n")
    (fun info => checkTypeEq `r744_f132_48_53 info do
      Term.elabType (← `((0 : Nat) + 0 = 0 + 0 → (0 : Nat) + 0 = 0 + 0)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      let ok := tos.any fun t =>
        t[3].getKind == `Arta.generalSentence &&
          !(findSyntaxKind t[3] `Arta.byCited).isEmpty &&
          !(findSyntaxKind t[3] `Arta.justification).isEmpty
      unless ok do
        throwError "expected wrapped Arta.toSentence containing Arta.generalSentence with Arta.byCited and Arta.justification"

  -- 8c. Continuation-line contained sentence whose formula wraps to col 4 (between container col 2
  --     and contained col 6): fails if forms save `Layout.lineMarginPos` (col 6) instead of
  --     `Layout.marginPosOnLine c start 2` (col 2).
  expectEqualProofReadings "r744_cont_contained_formula_wrap_between"
    `Arta.StatementPeriodControls.r744_cont_formula_wrap
    ("Theorem r744_cont_formula_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  To prove that wrapPred 1 1,\n" ++
     "      We have wrapPred 1\n" ++
     "    1, as desired\n" ++
     "    := rfl\n")
    ("Theorem r744_cont_formula_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  To prove that wrapPred 1 1, We have wrapPred 1 1, as desired := rfl\n")
    (fun info => checkTypeEq `r744_cont_formula_wrap info do
      Term.elabType (← `(wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => hasTermApp t[3] "wrapPred" 2) do
        throwError "expected Arta.toSentence whose continuation-line contained formula applies `wrapPred` to 2 arguments"

  -- 8d. Continuation-line contained `Let` whose binding wraps `∈ X` to col 4 (between container
  --     col 2 and contained col 6).
  expectEqualProofReadings "r744_cont_contained_let_binding_wrap_between"
    `Arta.StatementPeriodControls.r744_cont_let_wrap
    ("Theorem r744_cont_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  To prove that ∀ x : X, x = x,\n" ++
     "      Let x\n" ++
     "    ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    ("Theorem r744_cont_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  To prove that ∀ x : X, x = x, Let x ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r744_cont_let_wrap)
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.letSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected Arta.toSentence whose continuation-line contained Let has `∈ X`"

  -- 8e. Continuation-line contained comment-prefixed `Let` whose binding wraps between the comment
  --     (col 4) and `Let` (col 10), right of container (col 2), vs equal-width spaces.
  expectEqualProofReadings "r744_cont_contained_comment_let_wrap_vs_spaces"
    `Arta.StatementPeriodControls.r744_cont_comment_let_wrap
    ("Theorem r744_cont_comment_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  To prove that ∀ x : X, x = x,\n" ++
     "    /-π-/ Let x\n" ++
     "        ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    ("Theorem r744_cont_comment_let_wrap\n" ++
     "  Let X : Type\n" ++
     "  Then ∀ x : X, x = x\n" ++
     "Proof\n" ++
     "  To prove that ∀ x : X, x = x,\n" ++
     "          Let x\n" ++
     "        ∈ X\n" ++
     "  Then x = x, as desired\n" ++
     "    := rfl\n")
    (checkForallSelf `r744_cont_comment_let_wrap)
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => t[3].getKind == `Arta.letSentence && hasBinderPred t[3] "∈" "X") do
        throwError "expected Arta.toSentence whose continuation-line contained Let has `∈ X`"

  -- 8f. A `:=` at or left of the container's column is still refused with the present message.
  let justAtPre :=
    "Theorem r744_just_at_container_col\n" ++
    "  Suppose (0 : Nat) = 0, and call this h0\n" ++
    "  Then (0 : Nat) = 0\n" ++
    "Proof\n" ++
    "  To prove that (0 : Nat) = 0,\n" ++
    "      by h0, (0 : Nat) = 0, as desired\n" ++
    "  "
  expectCmdRefusal "r744_cont_contained_just_at_container_col_refused"
    (justAtPre ++ ":= h0\n") justIndentMsg (some justAtPre.utf8ByteSize)

  let justLeftPre :=
    "Theorem r744_just_left_of_container_col\n" ++
    "  Suppose (0 : Nat) = 0, and call this h0\n" ++
    "  Then (0 : Nat) = 0\n" ++
    "Proof\n" ++
    "    To prove that (0 : Nat) = 0,\n" ++
    "        by h0, (0 : Nat) = 0, as desired\n" ++
    "  "
  expectCmdRefusal "r744_cont_contained_just_left_of_container_col_refused"
    (justLeftPre ++ ":= h0\n") justIndentMsg (some justLeftPre.utf8ByteSize)

  -- 8g. Mid-line 736.1 case unchanged (reads to the exact same tree as the one-line spelling).
  expectEqualProofReadings "r744_midline_736_1_wrap_tree_eq"
    `Arta.StatementPeriodControls.r744_midline_wrap
    ("Theorem r744_midline_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  To prove that wrapPred 1 1, We have wrapPred 1\n" ++
     "    1, as desired\n" ++
     "    := rfl\n")
    ("Theorem r744_midline_wrap\n" ++
     "  wrapPred 1 1\n" ++
     "Proof\n" ++
     "  To prove that wrapPred 1 1, We have wrapPred 1 1, as desired := rfl\n")
    (fun info => checkTypeEq `r744_midline_wrap info do
      Term.elabType (← `(wrapPred 1 1)))
    fun cmds => do
      let tos := cmds.flatMap (findSyntaxKind · `Arta.toSentence)
      unless tos.any (fun t => hasTermApp t[3] "wrapPred" 2) do
        throwError "expected Arta.toSentence whose mid-line contained formula applies `wrapPred` to 2 arguments"

/-! ### 13. The period check: a sentence's own lines, `In each case,` blocks, and the comment margin

Part A: the period check covers one sentence's own lines, from its first token to the first
line of the block beneath it if it has one, else to its end; a block's sentences are checked as
they are read. So a final-period refusal never names a byte in a later sentence: not the decimal
point of `r752_mkTrue 1.` in a block beneath the sentence (the books below), and,
with one real final period in an inner sentence, that byte and no other. Part B: `In each case,`
reads a contained sentence only on the comma's line; later lines are its block. Part C:
the saved column a contained sentence sees on a line that begins with a block comment left of it,
pinned as it is today. -/

/-- Instrumented form, for Part C: the column of the position the sentence reader saved
for it (`c.savedPos?`), recorded as an atom, `none` if it saved none. Parse-only. -/
def r752SavedColumnFn : ParserFn := fun c s =>
  let column := match c.savedPos? with
    | some saved => toString (c.fileMap.toPosition saved).column
    | none => "none"
  s.pushSyntax (Syntax.atom .none column)

/-- The parser of `r752SavedColumnFn`. -/
def r752SavedColumn : Parser := { fn := r752SavedColumnFn }

/-- The recorded column is never printed. -/
@[combinator_formatter r752SavedColumn] def r752SavedColumn.formatter : PrettyPrinter.Formatter :=
  pure ()

/-- The recorded column is never parenthesized. -/
@[combinator_parenthesizer r752SavedColumn]
def r752SavedColumn.parenthesizer : PrettyPrinter.Parenthesizer := pure ()

/-- `Savedcolumn`: a sentence form that records its saved column (`r752SavedColumnFn`). -/
syntax (name := r752SavedColumnProbe) &"Savedcolumn" r752SavedColumn : arta_sentence

/-- A block at column `k` of three sentences whose last justification ends in a numeral and a dot,
`r752_mkTrue 1.`, and no final period; with `innerDot`, the second sentence has one real final
period, after `∧ True`. -/
private def r752Block (k : Nat) (innerDot : Bool := false) : String :=
  let i := indentSpaces k
  let j := indentSpaces (k + 2)
  i ++ "Remark: We have (0 : Nat) = 0\n" ++ j ++ ":= rfl\n" ++
  i ++ "Remark: We have (1 : Nat) = 1 ∧ True" ++ (if innerDot then "." else "") ++ "\n" ++
    j ++ ":= ⟨rfl, trivial⟩\n" ++
  i ++ "Then True, as desired\n" ++ j ++ ":= r752_mkTrue 1.\n"

/-- The byte of the real final period `r752Block _ true` writes. -/
private def r752InnerDotByte (src : String) : Nat :=
  substrByte src "∧ True." + "∧ True".utf8ByteSize

/-- Each form with block syntax of its own (`Case`; `In each case,` and `In the case …,`;
`Proof of …` and `Proof that …`; `We claim`; `Define … to be the unique …` with its construction)
and four scope openers (`Suppose`, `Let`, `Choose`, `First suppose`), as a theorem whose first
block is `r752Block 4 innerDot`. -/
private def r752Forms : List (String × (Bool → String)) := [
  ("case", fun d =>
    "Theorem r752_case\n  Let p : Prop\n  Then p ∨ ¬ p → True\nProof\n  Suppose p ∨ ¬ p\n" ++
    "  We consider the cases p and ¬ p\n    := this\n  Case p\n" ++ r752Block 4 d ++
    "  Case ¬ p\n" ++ r752Block 4),
  ("in_each_case", fun d =>
    "Theorem r752_in_each_case\n  Let p : Prop\n  Then p ∨ ¬ p → True\nProof\n" ++
    "  Suppose p ∨ ¬ p\n  We consider the cases p and ¬ p\n    := this\n  In each case,\n" ++
    r752Block 4 d),
  ("in_the_case", fun d =>
    "Theorem r752_in_the_case\n  Let p : Prop\n  Then p ∨ ¬ p → True\nProof\n" ++
    "  Suppose p ∨ ¬ p\n  We consider the cases p and ¬ p\n    := this\n  In the case p,\n" ++
    r752Block 4 d ++ "  In the case ¬ p,\n" ++ r752Block 4),
  ("proof_of", fun d =>
    "Theorem r752_proof_of\n  Let n ∈ Nat\n  Then ∀ x : Nat, True\nProof\n  We use induction on n\n" ++
    "  Proof of the base case\n    Let x ∈ Nat\n" ++ r752Block 4 d ++
    "  Proof of the inductive step\n    Let x ∈ Nat\n" ++ r752Block 4),
  ("proof_that", fun d =>
    "Theorem r752_proof_that\n  Let n ∈ Nat\n  Then ∀ x : Nat, True\nProof\n  We use induction on n\n" ++
    "  Proof that the base case\n    Let x ∈ Nat\n" ++ r752Block 4 d ++
    "  Proof of the inductive step\n    Let x ∈ Nat\n" ++ r752Block 4),
  ("we_claim", fun d =>
    "Theorem r752_we_claim\n  True\nProof\n  We claim that True\n" ++ r752Block 4 d ++
    "  Then True, as desired\n    := this\n"),
  ("define_unique", fun d =>
    "Theorem r752_define_unique\n  ∃ u : Nat, u = 0\nProof\n" ++
    "  Define u to be the unique u ∈ Nat such that u = 0\n" ++
    "    Remark: We have (0 : Nat) = 0\n      := rfl\n" ++
    "    Remark: We have (1 : Nat) = 1 ∧ True" ++ (if d then "." else "") ++
    "\n      := ⟨rfl, trivial⟩\n" ++
    "    Then ∃ value : Nat, value = 0 ∧ ∀ other : Nat, other = 0 → other = value, as desired\n" ++
    "      := r752_uniqueZero 1.\n" ++
    "  Then ∃ u : Nat, u = 0, as desired\n    := ⟨u, ‹u = 0›⟩\n"),
  ("suppose", fun d =>
    "Theorem r752_suppose\n  True → True\nProof\n  Suppose True\n" ++ r752Block 4 d ++
    "  This completes the proof\n"),
  ("let", fun d =>
    "Theorem r752_let\n  ∀ x : Nat, True\nProof\n  Let x ∈ Nat\n" ++ r752Block 4 d ++
    "  This completes the proof\n"),
  ("choose", fun d =>
    "Theorem r752_choose\n  Suppose ∃ x : Nat, x = x\n  Then True\nProof\n" ++
    "  Choose x ∈ Nat such that x = x\n    := ‹∃ x : Nat, x = x›\n" ++ r752Block 4 d ++
    "  This completes the proof\n"),
  ("first_suppose", fun d =>
    "Theorem r752_first_suppose\n  True ↔ True\nProof\n  First suppose True\n" ++ r752Block 4 d ++
    "  Conversely, suppose True\n" ++ r752Block 4)
]

/-- `input` is refused, some error names a final period, and every error that does names
`byte`: no final-period refusal names a byte in another sentence. -/
private def expectOnlyPeriodAt (label : String) (input : String) (byte : Nat)
    (options : Options := {}) (includeWarnings : Bool := false) : CheckM Unit :=
  recordCheck label do
    let (errs, _) ← runCommands input options (includeWarnings := includeWarnings)
      (runAfterOnError := true)
    let periods := errs.filter fun (_, msg) => (msg.splitOn finalPeriodMsg).length > 1
    let rendered := "\n  ".intercalate (errs.toList.map fun (p, m) => s!"@{p.map (·.byteIdx)}: {m}")
    if periods.isEmpty then
      throwError "expected a final-period refusal at byte {byte}, got:\n  {rendered}"
    unless periods.all (fun (p, _) => p.map (·.byteIdx) == some byte) do
      throwError "expected every final-period refusal at byte {byte}, got:\n  {rendered}"

/-- The sentences of the first block in `stx` (`tacticSeq1Indented`), in order. -/
private def r752BlockItems (stx : Syntax) : Array Syntax :=
  match (findSyntaxKind stx ``Lean.Parser.Tactic.tacticSeq1Indented)[0]? with
  | some block => block[0].getSepArgs
  | none => #[]

private def groupReaderFixR3 : CheckM Unit := do
  -- A. The probe's A1 and A2: the refusal names the period after `True`, not `1.`'s dot.
  let a1 :=
    "Theorem r752_a1\n  True → True\nProof\n  Suppose True\n    We have True.\n      := trivial\n" ++
    "    Then True, as desired\n      := r752_mkTrue 1.\n"
  let a2 := a1.replace "r752_mkTrue 1." "r752_mkTrue 1.0"
  let a1Dot := substrByte a1 "We have True." + "We have True".utf8ByteSize
  expectOnlyPeriodAt "r752_a1_names_true_period" a1 a1Dot
  expectOnlyPeriodAt "r752_a2_names_true_period" a2 a1Dot
  expectOnlyPeriodAt "r752_a1_collect_names_true_period" a1 a1Dot
    (options := Options.empty.setBool `arta.collectFailures true) (includeWarnings := true)

  -- A. Four books with no final period, whose block holds a justification ending in `1.`: accepted
  -- as at v0.4.1.
  let bBook (heading justification : String) : String :=
    "Theorem r752_b\n  Let n ∈ Nat\n  Then ∀ x : Nat, True\nProof\n  We use induction on n\n" ++
    "  " ++ heading ++ "\n    Remark: We have True\n      := trivial\n    Let x ∈ Nat\n" ++
    "    Then True, as desired\n      := " ++ justification ++ "\n  Case n + 1\n    Let x ∈ Nat\n" ++
    "    By the induction hypothesis, True, as desired\n      := ihn x\n"
  expectCmdOk "r752_b1_book_accepted" (bBook "Proof of the base case" "r752_mkTrue 1.")
  expectCmdOk "r752_b2_book_accepted" (bBook "Proof of the base case" "r752_mkTrue 1.0")
  expectCmdOk "r752_b3_book_accepted" (bBook "Case 0" "r752_mkTrue 1.")
  expectCmdOk "r752_b4_in_book_accepted" (bBook "In the case 0," "r752_mkTrue 1.")
  expectCmdOk "r752_b4_that_book_accepted" (bBook "Proof that the base case" "r752_mkTrue 1.")

  -- A. Each form with block syntax of its own, and four scope openers: a block whose last
  -- justification ends in `1.` is accepted; one real final period in an inner sentence is the
  -- byte named, and no other.
  for (label, form) in r752Forms do
    expectCmdOk s!"r752_{label}_numeral_dot_accepted" (form false)
    let dotted := form true
    expectOnlyPeriodAt s!"r752_{label}_inner_period_named" dotted (r752InnerDotByte dotted)

  -- A. The check still does its job: a single sentence with a real final period and its
  -- justification on a later line is refused at that period.
  let single := "Theorem r752_single\n  True\nProof\n  We have True.\n    := trivial\n"
  expectOnlyPeriodAt "r752_single_sentence_period_refused" single
    (substrByte single "True.\n" + "True".utf8ByteSize)

  -- B. `In each case,`: a later line is a block, with the block's column rules. In this
  -- book, `Then` at column 6: `:=` at 4 and 6 refused at the `:=`, at 8 accepted.
  let justIndentMsg : String := "justification is not indented more deeply than its sentence"
  let eachOr (justColumn : Nat) : String :=
    "Theorem r752_each_or\n  ∀ p : Prop, (p ∨ p) → p\nProof\n  Let p\n  Suppose p ∨ p\n" ++
    "  We consider the cases p and p\n    := this\n  In each case,\n      Then p, as desired\n" ++
    indentSpaces justColumn ++ ":= this\n"
  for justColumn in [4, 6] do
    let src := eachOr justColumn
    expectCmdRefusal s!"r752_each_case_just_col{justColumn}_refused" src justIndentMsg
      (some (secondSubstrByte src ":= this"))
  expectCmdOk "r752_each_case_just_col8_accepted" (eachOr 8)

  -- B. The inline form keeps its contained sentence.
  expectProofReading "r752_each_case_inline" `Arta.StatementPeriodControls.r752_each_inline
    ("Theorem r752_each_inline\n  ∀ p : Prop, (p ∨ p) → p\nProof\n  Let p\n  Suppose p ∨ p\n" ++
     "  We consider the cases p and p\n    := this\n  In each case, Then p, as desired\n" ++
     "    := this\n")
    (fun info => checkTypeEq `r752_each_inline info do
      Term.elabType (← `(∀ p : Prop, (p ∨ p) → p)))
    fun cmds => do
      let each := cmds.flatMap (findSyntaxKind · `Arta.eachCaseSentence)
      unless each.size == 1 && each[0]![3].getKind == `Arta.generalSentence do
        throwError "expected one Arta.eachCaseSentence whose fourth part is the contained \
          Arta.generalSentence, got {each.map (·[3].getKind)}"

  -- B. For `p ∧ p`, the aligned `We have p` and `thus p ∧ p` are two siblings of the block, the
  -- same sentences as in explicit `Case` arms, and no consequence.
  let andBlock :=
    "    We have p\n      := this\n    thus p ∧ p, as desired\n      := ⟨this, this⟩\n"
  let andHead :=
    "  ∀ p : Prop, (p ∨ p) → p ∧ p\nProof\n  Let p\n  Suppose p ∨ p\n" ++
    "  We consider the cases p and p\n    := this\n"
  let eachAnd := "Theorem r752_each_and\n" ++ andHead ++ "  In each case,\n" ++ andBlock
  let armsAnd := "Theorem r752_arms_and\n" ++ andHead ++ "  Case p\n" ++ andBlock ++ "  Case p\n" ++
    andBlock
  let checkAnd (name : Name) (info : ConstantInfo) : CommandElabM Unit :=
    checkTypeEq name info do Term.elabType (← `(∀ p : Prop, (p ∨ p) → p ∧ p))
  let noConsequence (cmds : Array Syntax) : CommandElabM Unit := do
    let cons := cmds.flatMap (findSyntaxKind · `Arta.consequence)
    unless cons.isEmpty do throwError "expected no Arta.consequence, got {cons.size}"
  expectProofReading "r752_each_case_and_siblings" `Arta.StatementPeriodControls.r752_each_and
    eachAnd (checkAnd `r752_each_and) fun cmds => do
      noConsequence cmds
      let each := cmds.flatMap (findSyntaxKind · `Arta.eachCaseSentence)
      unless each.size == 1 && (r752BlockItems each[0]!).size == 2 do
        throwError "expected one Arta.eachCaseSentence with a block of 2 sentences, got \
          {each.map (r752BlockItems · |>.size)}"
  expectProofReading "r752_case_arms_and_siblings" `Arta.StatementPeriodControls.r752_arms_and
    armsAnd (checkAnd `r752_arms_and) noConsequence
  recordCheck "r752_each_case_and_same_sentences_as_arms" do
    match ← parseCommandList eachAnd, ← parseCommandList armsAnd with
    | .ok each, .ok arms =>
      let eachItems := (each.flatMap (findSyntaxKind · `Arta.eachCaseSentence)).flatMap r752BlockItems
      let armItems := (arms.flatMap (findSyntaxKind · `Arta.caseSentence)).map r752BlockItems
      unless armItems.size == 2 && armItems.all (· == eachItems) do
        throwError "expected each Case arm's sentences to equal the In each case block's \
          ({eachItems.size} sentences), got {armItems.map (·.size)}"
    | .error msg, _ | _, .error msg => throwError "parse failed: {msg}"

  -- C. Pinned as the reader is today: a contained
  -- sentence on a line beginning with a block comment left of it sees the comment's column, 0,
  -- where the Definition (a comment is whitespace) and the same line with spaces give the
  -- container's, 2.
  let savedColumnOf (expected : String) (stx : Syntax) : CommandElabM Unit := do
    let probes := findSyntaxKind stx `Arta.StatementPeriodControls.r752SavedColumnProbe
    unless probes.size == 1 && probes[0]![1].getAtomVal == expected do
      throwError "expected one Savedcolumn recording column {expected}, got \
        {probes.map (·[1].getAtomVal)}"
  expectParserOk "r752_r2f2_comment_line_saved_column_0" Arta.proofSentence
    "  To do this,\n/-λ-/ Savedcolumn" (savedColumnOf "0")
  expectParserOk "r752_r2f2_spaces_line_saved_column_2" Arta.proofSentence
    "  To do this,\n      Savedcolumn" (savedColumnOf "2")


/-! ### 14. Period advice confirmed by reading

The reader says "Delete the final period" at a byte only when the sentence reads as written and
that byte ends its own text by the form's own syntax, or when it does not read and the same text
without that one byte reads completely. Otherwise it reports the failure it has. Each input
is a book for which an earlier reader gave the advice at a wrong byte or withheld it. -/

private def groupReaderFixR4 : CheckM Unit := do
  let collect := Options.empty.setBool `arta.collectFailures true
  -- A numeral and a dot ending the supposition's own text, after a `show`
  -- whose `by` is part of the formula, not the sentence's block, is refused at that dot.
  let atom :=
    "Theorem r755_atom\n  True → True\nProof\n" ++
    "  Suppose (show Float → Prop by exact fun _ ↦ True) 2.\n" ++
    "  Then True, as desired\n    := this\n"
  let atomDot := substrByte atom "True) 2." + "True) 2".utf8ByteSize
  expectOnlyPeriodAt "r755_atom_show_by_period_refused" atom atomDot
  expectOnlyPeriodAt "r755_atom_show_by_period_refused_collect" atom atomDot
    (options := collect) (includeWarnings := true)
  expectCmdOk "r755_atom_without_period_accepted" (atom.replace "True) 2." "True) 2")
  -- Guard: an ordinary parenthesized `by` term, refused at baseline and head alike.
  let atomBy :=
    "Theorem r755_atom_by\n  True → True\nProof\n" ++
    "  Suppose (by exact (fun _ ↦ True : Float → Prop)) 2.\n" ++
    "  Then True, as desired\n    := this\n"
  expectOnlyPeriodAt "r755_atom_paren_by_period_refused" atomBy
    (substrByte atomBy "Prop)) 2." + "Prop)) 2".utf8ByteSize)

  -- No final period. The block of `We claim` begins at a lowercase `we`,
  -- and `1.` ends a justification inside it, which is no sentence's own text.
  let mixed :=
    "Theorem r755_mixed\n  True\nProof\n  We claim that True\n" ++
    "    we have (0 : Nat) = 0\n      := rfl\n" ++
    "    we have (0 : Nat) = 0 ∧ True\n      := r755_mkBoth this 1.\n" ++
    "    Then True, as desired\n      := this.2\n" ++
    "  Then True, as desired\n    := this\n"
  expectCmdOk "r755_mixed_accepted" mixed
  -- Guards: three variants of that book, accepted before and after the fix.
  expectCmdOk "r755_mixed_first_we_capitalized_accepted"
    (mixed.replace "    we have (0 : Nat) = 0\n" "    We have (0 : Nat) = 0\n")
  expectCmdOk "r755_mixed_then_lowercased_accepted"
    (mixed.replace "    Then True, as desired\n      := this.2" "    then True, as desired\n      := this.2")
  expectCmdOk "r755_mixed_decimal_accepted" (mixed.replace "this 1.\n" "this 1.0\n")

  -- The block's sentence `Let y ∈ Nat.` is refused at its period, and
  -- that refusal survives the reading of the whole text as one supposition.
  let unread :=
    "Theorem r755_unread\n  True → ∀ y : Nat, y = y\nProof\n  Suppose True\n" ++
    "    Let y ∈ Nat.\n    Then y = y, as desired\n      := rfl\n" ++
    "  This completes the proof\n"
  let unreadDot := substrByte unread "Nat.\n" + "Nat".utf8ByteSize
  expectOnlyPeriodAt "r755_unread_block_period_survives" unread unreadDot
  expectOnlyPeriodAt "r755_unread_block_period_survives_collect" unread unreadDot
    (options := collect) (includeWarnings := true)
  expectCmdOk "r755_unread_without_period_accepted" (unread.replace "Nat.\n" "Nat\n")
  -- Guard (`Continue.lean`): a genuine argument on the next line is read as the supposition's.
  expectCmdOk "r755_continue_accepted"
    ("Theorem r755_continue\n  ∀ P : Nat → Prop, P 0 → P 0\nProof\n  Let P\n  Suppose P\n" ++
     "    (0 : Nat)\n  Then P 0, as desired\n    := this\n")

  -- `we claim` contained in `To do this,`; the real period after
  -- `∧ True` is named, not the dot of `1.` in a later sentence's justification.
  let nested :=
    "Theorem r755_nested\n  True\nProof\n  To do this, we claim that True\n" ++
    "    Remark: We have (0 : Nat) = 0\n      := rfl\n" ++
    "    Remark: We have (1 : Nat) = 1 ∧ True.\n      := ⟨rfl, trivial⟩\n" ++
    "    Then True, as desired\n      := r752_mkTrue 1.\n" ++
    "  Then True, as desired\n    := this\n"
  let nestedDot := substrByte nested "∧ True.\n" + "∧ True".utf8ByteSize
  expectOnlyPeriodAt "r755_nested_names_inner_period" nested nestedDot
  expectOnlyPeriodAt "r755_nested_names_inner_period_collect" nested nestedDot
    (options := collect) (includeWarnings := true)
  expectCmdOk "r755_nested_without_period_accepted" (nested.replace "∧ True.\n" "∧ True\n")

  -- A labelled sentence whose label Lean's parenthesized tactic also
  -- reads; the real period after `True` is named, not the dot of `1.`.
  let label :=
    "Theorem r755_label\n  True ∧ True\nProof\n  (2.3) We have True.\n" ++
    "    := r752_mkTrue 1.\n  By 2.3, True ∧ True, as desired\n    := ⟨this, this⟩\n"
  let labelDot := substrByte label "We have True." + "We have True".utf8ByteSize
  expectOnlyPeriodAt "r755_label_names_true_period" label labelDot
  expectOnlyPeriodAt "r755_label_names_true_period_collect" label labelDot
    (options := collect) (includeWarnings := true)
  expectCmdOk "r755_label_without_period_accepted" (label.replace "We have True." "We have True")

elab "#test_statement_period_controls" : command => do
  let groups : List (String × CheckM Unit) := [
    ("preservation", groupPreservation),
    ("accepted_forms", groupAcceptedForms),
    ("final_period_refusals", groupFinalPeriodRefusals),
    ("proof_parity", groupProofParity),
    ("same_line_and_joined", groupSameLineAndJoined),
    ("scan_exhaustion", groupScanExhaustion),
    ("updated_diagnostics", groupUpdatedDiagnostics),
    ("review_r1_regressions", groupReviewR1Regressions),
    ("review_r2_regressions", groupReviewR2Regressions),
    ("review_r3_regressions", groupReviewR3Regressions),
    ("known_wrong_readings", groupKnownWrongReadings),
    ("proof_layout_position", groupProofLayoutPosition),
    ("reader_fix_r3", groupReaderFixR3),
    ("reader_fix_r4", groupReaderFixR4)
  ]
  let mut passed := 0
  let mut failed := 0
  let mut parts : Array String := #[]
  for (name, body) in groups do
    let (_, st) ← runGroup name body
    let total := st.passed + st.failed
    passed := passed + st.passed
    failed := failed + st.failed
    parts := parts.push s!"{name}={st.passed}/{total}"
  let total := passed + failed
  let breakdown := ", ".intercalate parts.toList
  logInfo m!"PERIOD_CONTROLS_SUMMARY: {passed}/{total} passed ({failed} failed) [{breakdown}]"

#test_statement_period_controls

end Arta.StatementPeriodControls
