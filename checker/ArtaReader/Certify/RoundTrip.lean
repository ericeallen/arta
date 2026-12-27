import Lean
import ArtaReader
import ArtaSemantics.Printer
import ArtaReader.Certify.Tokens
import ArtaReader.Certify.Core

/-!
# The round trip, structure only

 of the certified check: each ArtaReader proof
translated to the core text (`Arta.Certify.Core.text`), printed (`ArtaSemantics.Text.print`),
and compared, token by token, with the source's tokens (`Arta.Certify.tokenizeCommand`).

Formulas are not yet elaborated. The stub slots (`sourceSlots`) carry each formula as its source
text, held by an opaque term (`sourceTerm`), so that formulas compare by text identity; and each
implicit item as the text of the tokenizer's hole for it (`Hole.spelling`), from which the
comparison fills the hole (`fillHole`): what is compared is the structure, every token but the
formulas' terms. What a name depends on, the stub answers as the elaborator does: the constant a
cited name resolves to, in the command's scope, as the tokenizer resolves it (decision F). No
reading depends on the context: the syntax decides what each sentence does.

This module is not part of the `ArtaReader` library, as the other certified-check modules are not.
-/

namespace Arta.Certify.RoundTrip

open Lean Elab
open ArtaSemantics (Tok Token Phrase Punct)
open Arta.Certify.Core (Slots ImplicitSlot Refusal RefusalKind Translated CasePattern)

/-! ## The stub slots -/

/-- The constant the stub's opaque terms apply, which no text cites. -/
def sourceTextName : Name := `Arta.Certify.RoundTrip.sourceText

/-- A formula as its source text, in an opaque term. -/
def sourceTerm (text : String) : ArtaSemantics.Term :=
  .app (.ref (.const sourceTextName)) (.strLit text)

/-- The source text an opaque term holds. -/
def sourceText? : ArtaSemantics.Term → Option String
  | .app (.ref (.const n)) (.strLit text) => if n == sourceTextName then some text else none
  | _ => none

/-- The stub's monad: the command's scope, and the translator's refusals. -/
abbrev StubM := ExceptT Refusal CoreM

/-- The source text `stx` reads, as the tokenizer reads a formula's. -/
def textAt (stx : Syntax) : CoreM String := do
  let source := (← getFileMap).source
  match spanOf? stx with
  | some span => return String.Pos.Raw.extract source ⟨span.start⟩ ⟨span.stop⟩
  | none => return ""

/-- The constant a name or a number cited resolves to in the command's scope, as the tokenizer
resolves it (`citedName`, `numberName`), the written name where it resolves to none. -/
def resolveCited (stx : Syntax) : CoreM Name := do
  if let some number := stx.isLit? scientificLitKind then
    return (← Numbering.resolve? number).getD (.mkSimple number)
  -- An item of another statement, `1.34(b)`: the statement its number names.
  if stx.getKind == `Arta.crossCited then
    return (← Numbering.crossCitedName? stx).getD (.mkSimple (← textAt stx))
  -- As the elaborator resolves the name it cites (`Arta.citedConstant`).
  Arta.citedConstant (identName stx)

/-- A hole's text as the stub's opaque term. -/
def holeTerm (h : Hole) : ArtaSemantics.Term := sourceTerm h.spelling

/-- The stub slots: each formula its source text, each implicit item its hole's text, and a name
cited as the command's scope resolves it. -/
def sourceSlots : Slots StubM where
  «elab» slot := textAt slot.stx >>= fun text => return sourceTerm text
  implicit
    | .goal _ => return holeTerm .goal
    | .negatedGoal _ => return holeTerm .negatedGoal
    | .condition c _ => return holeTerm (.condition c)
    | .equivalence cs _ => return holeTerm (.equivalence cs)
    | .pattern stx => do
      return CasePattern.constructor (.mkSimple (Hole.pattern (← textAt stx)).spelling) []
    | .binderNames _ => return [Name.mkSimple Hole.binderNames.spelling]
    | .binderTypes _ => return ArtaSemantics.BinderTypes.each [holeTerm .binderTypes]
    | .property .. | .nounProperty .. | .hypothesis .. => return some (holeTerm .property)
    | .generalizedProperty _ => return some (holeTerm .generalizedProperty)
    | .generalizedType x => return holeTerm (.generalizedType x.getId)
    | .witnessType _ _ i => return holeTerm (.witnessType i)
    | .asType _ | .choiceType _ | .nounType _ => return some (holeTerm .asType)
    | .eachPointwise _ => return holeTerm .eachPointwise
    | .eachDefinitionType _ => return holeTerm .eachDefinitionType
    | .sizeOf stx => do return holeTerm (.sizeOf (← textAt stx))
    | .uniqueType source => do
      let (x, _, _, _) := Arta.propertyDefinitionParts (← getEnv) source
      return holeTerm (.uniqueType x.getId)
    | .uniquePredicate source => do
      let (x, _, _, _) := Arta.propertyDefinitionParts (← getEnv) source
      return holeTerm (.uniquePredicate x.getId)
    | .namedPremise descriptor =>
      return holeTerm (.namedPremise (" ".intercalate (Arta.atomsOf descriptor)))
    | .cited stx => resolveCited stx
    | .operation stx => do
      let some call := Arta.operationCall? stx
        | throwThe Refusal { kind := .unread, ref := stx, why := "not a declared operation" }
      return (operationSourceNames (← getEnv) call).1

/-- How the comparison fills a hole: the tokens the print of the stub's answer for it has there
(`sourceSlots`). A gap fills nothing: no core text prints it. -/
def fillHole : Hole → Option (List (Tok String))
  | .name _ global => some [.name global]
  | .operation names => names.head?.map fun name => [.name name]
  | .pattern text => some [.name (.mkSimple (Hole.pattern text).spelling)]
  | .binderNames => some [.name (.mkSimple Hole.binderNames.spelling), .punct .comma]
  | .binderTypes =>
    some [.phrase .ofTheTypes, .formula Hole.binderTypes.spelling, .punct .comma]
  | .property => some [.phrase .suchThat, .formula Hole.property.spelling]
  | .generalizedProperty => some [.phrase .suchThat, .formula Hole.generalizedProperty.spelling]
  | .asType => some [.phrase .asTheType, .formula Hole.asType.spelling]
  | .gap _ => none
  | h => some [.formula h.spelling]

/-! ## Comparing -/

/-- A printed token as the source reads it: each formula its source text. A term not from the
source, which only the translator could have built, reads as such, and agrees with nothing. -/
def sourceToken : Token → Tok String
  | .formula t => .formula ((sourceText? t).getD "⟨a term not from the source⟩")
  | .word w => .word w | .phrase p => .phrase p | .relation r => .relation r
  | .punct p => .punct p | .lead w => .lead w | .name n => .name n | .number n => .number n
  | .part c => .part c | .condition c => .condition c | .factLabel h => .factLabel h
  | .selection kind => .selection kind
  | .display n => .display n | .draft => .draft | .implied => .implied | .stop => .stop
  | .indent => .indent | .dedent => .dedent

/-- How a token reads in a report. -/
def spell (t : Tok String) : String :=
  t.spelling fun f => s!"`{oneLineText f}`"

/-- Where the print and the source first differ. -/
structure Difference where
  /-- The source's line there. -/
  line : Nat
  /-- The source's token there, or the end of the proof. -/
  expected : String
  /-- The print's token there, or its end. -/
  printed : String
  /-- How many printed tokens agreed before it. -/
  agreed : Nat
  deriving Inhabited

/-- What agrees: the number of tokens. -/
structure Agreement where
  tokens : Nat

/-- The comparison's state: the printed tokens not yet compared, how many agreed, the source line
reached. -/
structure Cursor where
  printed : List (Tok String)
  agreed : Nat := 0
  line : Nat

/-- The source line of the first of `spans`, if any. -/
def lineOf (fileMap : FileMap) (spans : List Span) (line : Nat) : Nat :=
  match spans.head? with
  | some s => (fileMap.toPosition ⟨s.start⟩).line
  | none => line

/-- Compare one expected token with the next printed one. -/
def expect (c : Cursor) (t : Tok String) : Except Difference Cursor :=
  match c.printed with
  | p :: ps => if p == t then .ok { c with printed := ps, agreed := c.agreed + 1 }
    else .error { line := c.line, expected := spell t, printed := spell p, agreed := c.agreed }
  | [] =>
    .error { line := c.line, expected := spell t, printed := "the end of the print",
             agreed := c.agreed }

/-- Compare the items with the print from the cursor on: each token the next printed one, and each
hole its filling. -/
partial def agreeItems (fileMap : FileMap) (items : List Item) (c : Cursor) :
    Except Difference Cursor := do
  match items with
  | [] => return c
  | .dropped spans :: rest => agreeItems fileMap rest { c with line := lineOf fileMap spans c.line }
  | .tok t spans :: rest =>
    agreeItems fileMap rest (← expect { c with line := lineOf fileMap spans c.line } t)
  | .hole h spans :: rest =>
    let c := { c with line := lineOf fileMap spans c.line }
    let unfilled : Difference :=
      { line := c.line, expected := (Item.spelling (.hole h [])).getD "",
        printed := (c.printed.head?.map spell).getD "the end of the print", agreed := c.agreed }
    let some ts := (match h, c.printed.head? with
      | .operation names, some (.name name) =>
        if names.contains name then some [(Tok.name name : Tok String)] else none
      | _, _ => fillHole h) | throw unfilled
    agreeItems fileMap rest (← ts.foldlM expect c)

/-- Compare a proof's items with the printed tokens: they agree when every item agrees and nothing
of the print is left. -/
def agree (fileMap : FileMap) (items : List Item) (printed : List Token) (line : Nat) :
    Except Difference Agreement := do
  let c ← agreeItems fileMap items { printed := printed.map sourceToken, line }
  match c.printed with
  | [] => return { tokens := c.agreed }
  | p :: _ =>
    throw { line := c.line, expected := "the end of the proof", printed := spell p,
            agreed := c.agreed }

/-- A refusal of the source's byte coverage or its independent structural round trip. -/
inductive SourceFailure where
  | tokens (why : String)
  | core (why : String)

/-- Check the original source block before using any elaborated formulas. Both the token spans
and the independent syntax-to-core print are required; agreement alone cannot establish tiling. -/
def checkSource (block : Syntax) : CoreM (Except SourceFailure Unit) := do
  let ss := blockSentences block
  let fileMap ← getFileMap
  let (items, state) ← (sentences sentence ss).run {}
  unless state.problems.isEmpty do
    return .error (.tokens ((state.problems.map (·.message)).toList |> String.intercalate "; "))
  unless (ss.flatMap positionless).isEmpty do
    return .error (.tokens "the source contains a positionless token")
  let start := ((ss[0]?.bind (·.getPos?)).getD 0).byteIdx
  let stop := ((ss.back?.bind (·.getTailPos?)).getD 0).byteIdx
  let holes := untiled fileMap.source start stop (spansOfItems items.toList)
  unless holes.isEmpty do
    return .error (.tokens ((holes.map (·.message)).toList |> String.intercalate "; "))
  match ← (Core.text ss sourceSlots).run with
  | .error e => return .error (.core e.why)
  | .ok text =>
    match agree fileMap items.toList (ArtaSemantics.Text.print text) (fileMap.toPosition ⟨start⟩).line with
    | .ok _ => return .ok ()
    | .error d => return .error (.core s!"source/print disagreement at line {d.line}: expected {d.expected}, printed {d.printed}")

/-! ## A command's proofs -/

/-- A proof's verdict. -/
inductive Verdict where
  /-- Its tokens do not tile it (`arta tokens` says where). -/
  | untiled
  /-- The translator refused it, at a line. -/
  | refused (kind : RefusalKind) (line : Nat) (why : String)
  /-- The print differs from the source. -/
  | differs (d : Difference)
  /-- The print is the source. -/
  | agrees (a : Agreement)

/-- How one sentence fared, at any depth, for the table by form. -/
inductive Outcome where
  | agrees
  /-- It differs, and every sentence within it agrees. -/
  | differs
  /-- A sentence within it differs. -/
  | differsWithin
  /-- It is refused, of its own. -/
  | refused (kind : RefusalKind)
  /-- A sentence within it is refused. -/
  | refusedWithin
  deriving BEq, Inhabited

/-- One sentence's form and outcome. -/
structure FormRecord where
  kind : Name
  outcome : Outcome

/-- A proof's report. -/
structure ProofReport where
  name : Name
  verdict : Verdict
  /-- The translated text's print, as the source reads it, if the translator read it. -/
  printed : Option (List (Tok String))
  forms : Array FormRecord

/-- The bytes a sentence reads, as a key. -/
def key (stx : Syntax) : Option (Nat × Nat × Name) := do
  return ((← stx.getPos?).byteIdx, (← stx.getTailPos?).byteIdx, stx.getKind)

/-- Whether `inner` is within `outer` and not it. -/
def within (inner outer : Nat × Nat × Name) : Bool :=
  outer.1 ≤ inner.1 && inner.2.1 ≤ outer.2.1 && inner != outer

/-- The tokenizer's reading of a sentence, recording each sentence it reads, at any depth. -/
partial def recordTokens (log : IO.Ref (Array (Syntax × SentenceItems))) (stx : Syntax) :
    TokM SentenceItems := do
  let items ← match clauses.find? (·.1 == stx.getKind) with
    | some (_, clause) => clause (recordTokens log) stx
    | none => sentence stx
  log.modify (·.push (stx, items))
  return items

/-- The translator's reading of a sentence, recording each sentence it reads, at any depth. -/
partial def recordCore (log : IO.Ref (Array (Syntax × Except Refusal Translated)))
    (stx : Syntax) : Core.TransM StubM Translated := do
  try
    let t ← Core.translateWith (recordCore log) stx
    log.modify (·.push (stx, .ok t))
    return t
  catch e : Refusal =>
    log.modify (·.push (stx, .error e))
    throwThe Refusal e

/-- A sentence's own tokens, as the tokenizer reads it: its frames, and the rest and its end. -/
def _root_.Arta.Certify.SentenceItems.all (s : SentenceItems) : List Item :=
  if s.frameOnly then s.frames.toList else (s.frames ++ s.body).toList ++ [.tok .stop []]

/-- What a sentence read prints. -/
def _root_.Arta.Certify.Core.Translated.print : Translated → List Token
  | .sentence s => ArtaSemantics.Print.sentence s
  | .frames fs => ArtaSemantics.Print.frames fs

/-- Each sentence's outcome, at any depth, from both readings' records. -/
def outcomes (fileMap : FileMap) (tokens : Array (Syntax × SentenceItems))
    (core : Array (Syntax × Except Refusal Translated)) : Array FormRecord := Id.run do
  let tokensAt : Std.HashMap (Nat × Nat × Name) SentenceItems :=
    tokens.foldl (init := {}) fun m (stx, items) =>
      match key stx with
      | some k => m.insert k items
      | none => m
  -- Each sentence's own verdict: none if refused, otherwise whether its print agrees.
  let read := core.filterMap fun (stx, r) => (key stx).map fun k =>
    let agrees? : Option Bool := match r with
      | .error _ => none
      | .ok t => some (tokensAt[k]?.any fun items =>
          (agree fileMap items.all t.print 0).toOption.isSome)
    (k, stx, r, agrees?)
  return read.map fun (k, stx, r, agrees?) =>
    let inner := read.filter (within ·.1 k) |>.map (·.2.2.2)
    let outcome := match r, agrees? with
      | .error e, _ => if inner.any (·.isNone) then .refusedWithin else .refused e.kind
      | _, some true => .agrees
      | _, _ => if inner.any (· != some true) then .differsWithin else .differs
    { kind := stx.getKind, outcome }

/-- The reports of the command `cmd`'s ArtaReader proofs, read in its scope. -/
def coreCommand (cmd : Syntax) : CoreM (Array ProofReport) := do
  let fileMap ← getFileMap
  let line (pos : Nat) : Nat := (fileMap.toPosition ⟨pos⟩).line
  let proofs ← tokenizeCommand cmd
  let env ← getEnv
  let blocks := (byBlocks cmd).filter fun b => (blockSentences b[1]).any (isArtaSentence env)
  let slots := sourceSlots
  (proofs.zip blocks).mapM fun (proof, b) => do
    let ss := blockSentences b[1]
    -- Each sentence's readings, for the table by form, each top-level sentence apart, so that a
    -- refusal does not hide the outcomes of the sentences after it; a sentence read as several,
    -- piece by piece, as the proof's text reads it (`Arta.splitSentence?`).
    let tokenLog ← IO.mkRef #[]
    let coreLog ← IO.mkRef #[]
    let pieces := ss.flatMap Arta.sentencePieces
    discard <| (pieces.mapM (recordTokens tokenLog)).run {}
    let mut state : Core.State := {}
    for s in pieces do
      match ← ((recordCore coreLog s).run { slots } |>.run state).run with
      | .ok (_, state') => state := state'
      | .error _ => pure ()
    let forms := outcomes fileMap (← tokenLog.get) (← coreLog.get)
    let refusedAt (e : Refusal) : Nat := line ((e.ref.getPos?.getD ⟨proof.start⟩).byteIdx)
    let translated ← (Core.text ss slots).run
    let printed := translated.toOption.map fun t => (ArtaSemantics.Text.print t).map sourceToken
    let verdict := if !proof.failures.isEmpty then .untiled else
      match translated with
      | .error e => .refused e.kind (refusedAt e) e.why
      | .ok t =>
        let printed := ArtaSemantics.Text.print t
        match agree fileMap proof.items.toList printed (line proof.start) with
        | .ok a => .agrees a
        | .error d => .differs d
    return { name := proof.name, verdict, printed, forms }

/-! ## Reports -/

/-- The first line of the source at line `l`, trimmed. -/
def sourceLine (fileMap : FileMap) (l : Nat) : String :=
  let start := fileMap.lineStart l
  let stop := fileMap.lineStart (l + 1)
  (String.Pos.Raw.extract fileMap.source start stop).trimAscii.toString

/-- A proof's verdict, on one line, and where the print differs, the sentence. -/
def ProofReport.verdictLines (p : ProofReport) (fileMap : FileMap) : List String :=
  match p.verdict with
  | .untiled => [s!"{p.name}: does not tile its proof (arta tokens says where)"]
  | .refused .gap l why => [s!"{p.name}: refused at line {l}, a gap in the core: {why}"]
  | .refused .unread l why => [s!"{p.name}: refused at line {l}, unread by the translator: {why}"]
  | .differs d =>
    [s!"{p.name}: differs at line {d.line}, after {d.agreed} tokens: expected {d.expected}, \
      printed {d.printed}", s!"  in `{sourceLine fileMap d.line}`"]
  | .agrees a => [s!"{p.name}: agrees, {a.tokens} tokens"]

/-- The tokens of a print, one line for each sentence, as `arta tokens` renders its own. -/
def renderPrint (ts : List (Tok String)) : List String :=
  Arta.Certify.render (ts.map (Item.tok · [])).toArray

/-- `#core cmd`: elaborate the command, then report each of its ArtaReader proofs' verdict and the
print of its translation, as `arta core` does. -/
syntax (name := coreTextCommand) "#core " command : command

@[command_elab coreTextCommand] def elabCoreText : Command.CommandElab := fun stx => do
  Command.elabCommand stx[1]
  let reports ← Command.liftCoreM (coreCommand stx[1])
  let fileMap ← getFileMap
  logInfo (String.intercalate "\n" (reports.toList.flatMap fun r =>
    r.verdictLines fileMap ++ (r.printed.map renderPrint).getD []))

/-! ## What each formula's slot asks

What the walk will need to elaborate each formula:
the tests show it for each form, as the translator asks it. -/

open Arta.Certify.Core (FormulaSlot BinderSpec BinderDomain Expected FromReading SlotPoint)

/-- A slot's syntax as its source text, in backquotes, for a description. -/
def quoted (stx : Syntax) : CoreM String := do return s!"`{oneLineText (← textAt stx)}`"

/-- What a binder ranges over, as a description says it. -/
def _root_.Arta.Certify.Core.BinderDomain.describe : BinderDomain → CoreM String
  | .type τ => return s!": {← quoted τ}"
  | .bound r side => return s!"{firstAtomText r} {← quoted side}"
  | .binding form => return s!"bound by {← quoted form}"
  | .inferred form => return s!"inferred from {← quoted form}"
  | .goal => return "from the goal"
  | .step => return "a value of a stated motive"
  | .eachFunction _ => return "the function of a pointwise choice"
  | .eachIndex _ => return "the index of a pointwise choice"
  | .eachDefinition _ => return "the function of a pointwise definition"

/-- What a formula is elaborated against, as a description says it. -/
def _root_.Arta.Certify.Core.Expected.describe : Expected → CoreM String
  | .none => return "none"
  | .prop => return "Prop"
  | .sort => return "a sort"
  | .ofSlot τ => return s!"the type {← quoted τ}"
  | .typeOf t => return s!"the type of {← quoted t}"
  | .sideOf none => return "the sides' type of the equation above"
  | .sideOf (some f) => return s!"the sides' type of {← quoted f}"
  | .functionOn none => return "a function on the sides of the equation above"
  | .functionOn (some f) => return s!"a function on the sides of {← quoted f}"
  | .multiplier none right =>
    return s!"a multiplier on the {if right then "right" else "left"} of the equation above"
  | .multiplier (some f) right =>
    return s!"a multiplier on the {if right then "right" else "left"} of {← quoted f}"
  | .operationOperand op => return s!"the declared operation operand in {← quoted op}"
  | .boundBy none x => return s!"the type of {← quoted x} in the equation above"
  | .boundBy (some f) x => return s!"the type of {← quoted x} in {← quoted f}"
  | .namedWitness statement name =>
    return s!"the existential {← quoted name} in {← quoted statement}, under its leading universals"
  | .fromReading (.witness i) => return s!"the goal's existential {i}"
  | .fromReading (.letBound relation) =>
    return s!"a side `{relation}` relates to the variable the goal's `∀` binds"

/-- One slot, described: its role, its text, what it is elaborated against, the binders it is
under, what it continues, and where in its case. -/
def _root_.Arta.Certify.Core.FormulaSlot.describe (slot : FormulaSlot) : CoreM String := do
  let under ← slot.under.mapM fun b => return s!"{b.name} {← b.domain.describe}"
  let underText := if under.isEmpty then "" else s!", under {", ".intercalate under}"
  let whole ← match slot.whole? with
    | some w => pure s!", continuing {← quoted w.previous} by {firstAtomText w.relation}"
    | none => pure ""
  let point := if slot.point == .caseBranch then ", in the case's branch" else ""
  let role := match slot.role with
    | .statement => "statement" | .value => "value" | .type => "type"
    | .justification => "justification" | .fact => "fact" | .judgment => "judgment"
    | .inducted => "inducted expression"
  return s!"{role} {← quoted slot.stx}: {← slot.expected.describe}{underText}{whole}{point}"

/-- The stub slots, each formula slot asked described in `log`. -/
def recordingSlots (log : IO.Ref (Array String)) : Slots StubM :=
  { sourceSlots with «elab» := fun slot => do
      log.modify (·.push (← slot.describe))
      sourceSlots.«elab» slot }

/-- `#core_slots cmd`: elaborate the command, then list each formula slot its ArtaReader proofs'
translation asks, in order. -/
syntax (name := coreSlotsCommand) "#core_slots " command : command

@[command_elab coreSlotsCommand] def elabCoreSlots : Command.CommandElab := fun stx => do
  Command.elabCommand stx[1]
  let lines ← Command.liftCoreM do
    let env ← getEnv
    let blocks := (byBlocks stx[1]).filter fun b =>
      (blockSentences b[1]).any (isArtaSentence env)
    let log ← IO.mkRef #[]
    for b in blocks do
      if let .error e ← (Core.text (blockSentences b[1]) (recordingSlots log)).run then
        log.modify (·.push s!"refused: {e.why}")
    log.get
  logInfo (String.intercalate "\n" lines.toList)

end Arta.Certify.RoundTrip
