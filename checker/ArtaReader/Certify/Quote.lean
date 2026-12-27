import Lean
import ArtaReader
import ArtaSemantics.Printer
import ArtaReader.Certify.Tokens
import ArtaReader.Certify.Core
import ArtaReader.Certify.RoundTrip

/-!
# Checked quotations of ArtaReader's text

`⟪Hence q := j⟫` is the core sentence (arta-semantics' `Sentence`) that the ArtaReader sentence
`Hence q := j` translates to, its formulas the Lean terms of type `ArtaSemantics.Term` that
`q` and `j` denote where the quotation is written. A quotation of several
sentences, one on each line at the first one's column, is the core text, a `Text`; of one
sentence, it is that sentence, or, where a `Text` is expected, the text of that sentence.

A quotation checks itself where it is elaborated:
1. **Parse.** The quoted text is read as ArtaReader sentences, as a proof's are, up to the `⟫` that
   closes it.
2. **Translate.** The translator (`Arta.Certify.Core.text`) reads it as the core text, each
   formula a slot that holds its source text, as the round trip's stub does
   (`Arta.Certify.RoundTrip.sourceSlots`).
3. **Check.** `Text.print` of the core text must be the quoted source's tokens
   (`Arta.Certify.sentences`), compared as the round trip compares a proof
   (`Arta.Certify.RoundTrip.agree`), so that the quotation denotes exactly what it shows. A
   difference is an error, which says where.

Then each antiquotation, `«R»`, is replaced by its value (below, "Antiquotations"), and each
formula's slot by the formula elaborated as a `ArtaSemantics.Term`.

A quotation inside a ArtaReader sentence's formula stays on one line: the sentence's layout bounds
the quoted text.

What a sentence leaves implicit and the core records, the quotation leaves to unification: the
goal of `The desired result follows`, the negated goal of `Suppose not`, a condition's or an
equivalence's statement, a bound's property and its set as a type, and the others
`ImplicitSlot` lists that are terms, each a metavariable of type `ArtaSemantics.Term`, one for
each hole's spelling. The readings the syntax leaves to the elaborator are those of the rules of `Suppose v ∈ S` supposes, never introduces, and `Let x : τ = t`
defines. A cited name is the constant the scope resolves it to, or else the name written. Two
implicit items cannot be quoted yet, and are refused: a case's pattern (`Case app g a`), which
the elaborator resolves to a constructor and its fields, and the names `If p, then q` binds.

This module is not part of the `ArtaReader` library, as the other certified-check modules are not.
-/

namespace Arta.Certify.Quote

open Lean Parser Elab Term Meta
open Arta.Certify.Core (Slots ImplicitSlot Refusal RefusalKind FormulaSlot)
open Arta.Certify.RoundTrip (sourceTerm sourceText? holeTerm agree textAt resolveCited)

/-! ## The core as Lean terms -/

deriving instance ToExpr for ArtaSemantics.Ref
deriving instance ToExpr for ArtaSemantics.Term

/-- The derived quotation of a term, which recurses into every occurrence of a shared subterm. -/
def quoteTermTree (term : ArtaSemantics.Term) : Expr := toExpr term

/-- The derived quotation, computed once per shared object. A proof term is a DAG, and quoting it
as a tree before `ShareCommon` re-shared the result made a 350-line paper's certificate data
outgrow 50 GB in the annotation oracle. The cache belongs to one call and keys immutable inputs
by pointer; sharing changes no expression node. -/
unsafe def quoteTermSharedImpl (term : ArtaSemantics.Term) : Expr :=
  (go term).run' (mkPtrMap 1024)
where
  go (term : ArtaSemantics.Term) : StateM (PtrMap ArtaSemantics.Term Expr) Expr := do
    if let some quoted := (← get).find? term then return quoted
    let quoted ← match term with
      | .ref reference => pure (mkApp (mkConst ``ArtaSemantics.Term.ref) (toExpr reference))
      | .bvar index => pure (mkApp (mkConst ``ArtaSemantics.Term.bvar) (toExpr index))
      | .app fn arg => pure (mkApp2 (mkConst ``ArtaSemantics.Term.app) (← go fn) (← go arg))
      | .lam name type body => pure (mkApp3 (mkConst ``ArtaSemantics.Term.lam)
          (toExpr name) (← go type) (← go body))
      | .pi name type body => pure (mkApp3 (mkConst ``ArtaSemantics.Term.pi)
          (toExpr name) (← go type) (← go body))
      | .letE name type value body => pure (mkApp4 (mkConst ``ArtaSemantics.Term.letE)
          (toExpr name) (← go type) (← go value) (← go body))
      | .proj name index body => pure (mkApp3 (mkConst ``ArtaSemantics.Term.proj)
          (toExpr name) (toExpr index) (← go body))
      | .natLit value => pure (mkApp (mkConst ``ArtaSemantics.Term.natLit) (toExpr value))
      | .strLit value => pure (mkApp (mkConst ``ArtaSemantics.Term.strLit) (toExpr value))
      | .sort => pure (mkConst ``ArtaSemantics.Term.sort)
    modify (·.insert term quoted)
    return quoted

@[implemented_by quoteTermSharedImpl, inherit_doc quoteTermSharedImpl]
def quoteTermShared (term : ArtaSemantics.Term) : Expr := quoteTermTree term

/-- Terms, and every structure derived below that holds them, quote with sharing. -/
instance (priority := high) sharedTermToExpr : ToExpr ArtaSemantics.Term where
  toExpr := quoteTermShared
  toTypeExpr := mkConst ``ArtaSemantics.Term

deriving instance ToExpr for ArtaSemantics.Word
deriving instance ToExpr for ArtaSemantics.Relation
deriving instance ToExpr for ArtaSemantics.Cited
deriving instance ToExpr for ArtaSemantics.LatestSelection
deriving instance ToExpr for ArtaSemantics.Reason
deriving instance ToExpr for ArtaSemantics.BinderTypes
deriving instance ToExpr for ArtaSemantics.Binders
deriving instance ToExpr for ArtaSemantics.Label
deriving instance ToExpr for ArtaSemantics.Completed
deriving instance ToExpr for ArtaSemantics.Principle
deriving instance ToExpr for ArtaSemantics.MotiveCase
deriving instance ToExpr for ArtaSemantics.Replay
deriving instance ToExpr for ArtaSemantics.Aim
deriving instance ToExpr for ArtaSemantics.CaseSelector
deriving instance ToExpr for ArtaSemantics.InductionClause
deriving instance ToExpr for ArtaSemantics.ShownEnding
deriving instance ToExpr for ArtaSemantics.Inducted
deriving instance ToExpr for ArtaSemantics.Discharge, ArtaSemantics.Obligation,
  ArtaSemantics.Ending, ArtaSemantics.Link, ArtaSemantics.Chain,
  ArtaSemantics.Consequence, ArtaSemantics.Supposition, ArtaSemantics.Split,
  ArtaSemantics.Move, ArtaSemantics.Frame, ArtaSemantics.Sentence

/-! ## Parsing -/

/-- The position of the `⟫` that closes the quotation whose text begins at `start`, quotations
nested within it counted, if it closes before `stop`. -/
def closeOf (input : String) (start stop : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let mut pos := start
  let mut depth := 0
  -- Bounded by the bytes, each step consuming a character.
  for _ in [0:stop.byteIdx - start.byteIdx + 1] do
    if pos ≥ stop then return none
    let c := pos.get input
    if c == '⟫' then
      if depth == 0 then return some pos
      depth := depth - 1
    else if c == '⟪' then depth := depth + 1
    pos := pos.next input
  return none

/-- The text of a quotation, up to the `⟫` that closes it: ArtaReader's sentences, as a proof's
sentences are read, the input ending at the `⟫`, so that the layout that ends a sentence at the
end of its line ends it there. -/
def quotedTextFn : ParserFn := fun c s =>
  match closeOf c.inputString s.pos c.endPos with
  | none => s.mkError "the `⟫` that closes the quotation"
  | some close =>
    if h : close ≤ c.inputString.rawEndPos then
      let read := Tactic.tacticSeq.fn (c.setEndPos close h) s
      if read.hasError then read
      else if read.pos < close then read.mkUnexpectedErrorAt "the quotation goes on past its \
        sentences" read.pos
      else read
    else s.mkError "the `⟫` that closes the quotation"

/-- The text of a quotation: ArtaReader's sentences up to its `⟫`. -/
def quotedText : Parser :=
  { fn := quotedTextFn, info := Tactic.tacticSeq.info }

/-- A quotation's text prints as a tactic sequence does. -/
@[combinator_formatter quotedText] def quotedText.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `tactic

/-- A quotation's text parenthesizes as a tactic sequence does. -/
@[combinator_parenthesizer quotedText]
def quotedText.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `tactic 0

/-- `⟪S⟫`: the core sentence, or text, that the ArtaReader text `S` translates to, checked to print
as `S` reads (see the module's description). -/
syntax (name := quotation) "⟪" quotedText "⟫" : term

/-! ## Translating -/

/-- The slots of a quotation: each formula its source text, recorded with its syntax; each
implicit term its hole's spelling; a cited name as the scope resolves it; the readings of the
rules ; and a case's pattern and the names `If p` binds refused. -/
def quotationSlots (formulas : IO.Ref (Std.HashMap String Syntax)) :
    Slots RoundTrip.StubM where
  «elab» slot := do
    let text ← textAt slot.stx
    formulas.modify (·.insert text slot.stx)
    return sourceTerm text
  implicit
    | .goal _ => return holeTerm .goal
    | .negatedGoal _ => return holeTerm .negatedGoal
    | .condition c _ => return holeTerm (.condition c)
    | .equivalence cs _ => return holeTerm (.equivalence cs)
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
    | .operation stx => RoundTrip.sourceSlots.implicit (.operation stx)
    | .pattern stx => throwThe Refusal { kind := .unread, ref := stx, why := "a case's pattern \
        cannot be quoted: the elaborator resolves it to a constructor and its fields" }
    | .binderNames stx => throwThe Refusal { kind := .unread, ref := stx, why := "the names \
        `If p` binds cannot be quoted: the elaborator finds them, those of `p` not in scope" }
    | .binderTypes stx => throwThe Refusal { kind := .unread, ref := stx, why := "the types of \
        the names that a claim's binding lists cannot be quoted: the elaborator finds them" }

/-! ## Antiquotations

`⟪By «R», q := j⟫` marks `R` as a general part of the quoted text: `R` is a
Lean term in scope, and the quotation stands for the sentence with, in place of the smallest part
of `R`'s type that contains `«R»`, the value `R`. So with `R : List Reason` the sentence's reasons
are `R`, with `R : Reason` they are `[R]`, and with `R : Cited` they are `[.cited [R]]`; with
`l : Link`, `⟪By «R», «l»⟫` is a claim of the one link `l`, and with `more : List Link`,
`⟪Then «a» = «b» = «more»⟫` a chain of the links `a`, `b`, and then `more`. The part's own fixed
words, as `By` before a list of reasons, read as the part.

An antiquotation is an identifier written in guillemets where the grammar reads a name or a whole
formula; what the guillemets enclose is read as a term, `«first :: second :: more»` a list. It is checked as the rest is: the quotation's core text, with the antiquotation's name or
text in its place, must print as the source reads, so that an antiquoted part prints as itself.
And the part it stands for must hold nothing else of the source: `⟪By «R» and X, q := j⟫` is
refused, as the reasons `R` stand for would drop `X`. A formula's letters are the lemma's own
variables, unmarked; guillemets inside a larger formula are Lean's, `f «d»` being `f d`. -/

/-- An antiquotation: the name written in guillemets, its syntax, and whether it is a whole
formula, held in the core as the formula's source text, or a name, held as itself. -/
structure Antiquote where
  name : Name
  stx : Syntax
  formula : Bool

/-- How an antiquotation is written: its name in guillemets. -/
def Antiquote.spelling (a : Antiquote) : String :=
  s!"«{a.name.toString (escape := false)}»"

/-- The source text `stx` spans, if it has a position. -/
def spelling? (stx : Syntax) : CoreM (Option String) := do
  let some start := stx.getPos? | return none
  let some stop := stx.getTailPos? | return none
  return some (String.Pos.Raw.extract (← getFileMap).source start stop)

/-- The identifiers of `stx`, in order. -/
partial def identifiers (stx : Syntax) : Array Syntax :=
  if stx.isIdent then #[stx] else stx.getArgs.flatMap identifiers

/-- Whether `inner`'s bytes are within `outer`'s. -/
def within (inner outer : Syntax) : Bool :=
  match inner.getPos?, inner.getTailPos?, outer.getPos?, outer.getTailPos? with
  | some a, some b, some c, some d => c ≤ a && b ≤ d
  | _, _, _, _ => false

/-- The antiquotations of the quoted text `seq`, given the formulas the translator read: each
identifier spelled in guillemets that is not inside a larger formula. A name both antiquoted and
written bare is refused, as the core would not tell the two apart. -/
def antiquotes (seq : Syntax) (formulas : Std.HashMap String Syntax) : TermElabM (Array Antiquote) := do
  let mut found := #[]
  let mut bare := #[]
  for id in identifiers seq do
    let some text ← spelling? id | continue
    let formula? := formulas.toList.find? fun (_, f) => within id f
    if text.startsWith "«" then
      match formula? with
      | some (ftext, _) =>
        if ftext == text then found := found.push { name := id.getId, stx := id, formula := true }
      | none => found := found.push { name := id.getId, stx := id, formula := false }
    else if formula?.isNone then bare := bare.push id.getId
  for a in found do
    if !a.formula && bare.contains a.name then
      throwErrorAt a.stx "`{a.spelling}` is antiquoted and `{a.name}` written bare in one \
        quotation"
  return found

/-- What a quotation reads: its core text, each formula's syntax by its source text, its
antiquotations, the names its source writes, and the quoted source's tokens. -/
structure Read where
  text : ArtaSemantics.Text
  formulas : Std.HashMap String Syntax
  antiquotes : Array Antiquote
  names : Array Name
  items : Array Item

/-- Translate and tokenize the quotation `stx`, refusing what the translator refuses and what the
tokenizer cannot read. -/
def read (stx : Syntax) : TermElabM Read := do
  let ss := blockSentences stx[1]
  if ss.isEmpty then throwErrorAt stx "a quotation quotes at least one sentence"
  let formulas ← IO.mkRef {}
  let translated ← (Core.text ss (quotationSlots formulas)).run
  let text ← match translated with
    | .ok t => pure t
    | .error e =>
      let whose := if e.kind == .gap then "the core cannot record it" else "the translator cannot \
        read it"
      throwErrorAt e.ref "this cannot be quoted, as {whose}: {e.why}"
  let (items, state) ← (sentences sentence ss).run {}
  if let some p := state.problems[0]? then
    throwErrorAt p.ref "this cannot be quoted, as the tokenizer cannot read it: {p.message}"
  let formulas ← formulas.get
  return { text, formulas, antiquotes := ← antiquotes stx[1] formulas,
           names := (identifiers stx[1]).map (·.getId), items }

/-- Check that `text`, printed, is the quoted source's tokens `items`: the quotation denotes exactly
what it shows. A draft printed right after the formula of an antiquotation that stands for more
than a term, as `«l»` for a link, is that part's own, which the antiquotation leaves general: the
source writes no justification there, and the part's print is the antiquotation's. -/
def checkPrint (ref : Syntax) (items : Array Item) (text : ArtaSemantics.Text)
    (parts : Array String := #[]) : TermElabM Unit := do
  let fileMap ← getFileMap
  let line := (fileMap.toPosition (ref.getPos?.getD 0)).line
  let rec own : List ArtaSemantics.Token → List ArtaSemantics.Token
    | .formula t :: .draft :: rest =>
      if (sourceText? t).any parts.contains then .formula t :: own rest
      else .formula t :: own (.draft :: rest)
    | t :: rest => t :: own rest
    | [] => []
  match agree fileMap items.toList (own (ArtaSemantics.Text.print text)) line with
  | .ok _ => pure ()
  | .error d =>
    throwErrorAt ref "the quotation does not denote what it shows: its core text prints \
      {d.printed} where the quoted source has {d.expected}, after {d.agreed} tokens that agree"

/-! ## Elaborating -/

/-- A formula's syntax as a term: the translator reads some formulas, as the variable of
`Substituting e for x`, inside a node of one argument, a `null` or `group` node, which holds the
term. -/
partial def unwrapNull (stx : Syntax) : Syntax :=
  if (stx.isOfKind nullKind || stx.isOfKind groupKind) && stx.getNumArgs == 1 then
    unwrapNull stx[0]
  else stx

/-- The term a formula's or a hole's slot stands for: the formula elaborated as a
`ArtaSemantics.Term`, or, for a hole, a metavariable of that type, one for each hole's
spelling. -/
def slotTerm (formulas : Std.HashMap String Syntax) (holes : IO.Ref (Std.HashMap String Expr))
    (text : String) : TermElabM Expr := do
  let termType := Lean.mkConst ``ArtaSemantics.Term
  match formulas[text]? with
  | some stx => elabTermEnsuringType (unwrapNull stx) termType
  | none =>
    if let some e := (← holes.get)[text]? then return e
    let e ← mkFreshExprMVar termType (userName := .mkSimple text)
    holes.modify (·.insert text e)
    return e

/-- The source text a slot's term holds, `toExpr (sourceTerm text)`, if `e` is one. -/
def slotText? (e : Expr) : Option String := do
  let (f, a) ← e.app2? ``ArtaSemantics.Term.app
  let r ← f.app1? ``ArtaSemantics.Term.ref
  guard (r == toExpr (ArtaSemantics.Ref.const RoundTrip.sourceTextName))
  let .lit (.strVal text) ← a.app1? ``ArtaSemantics.Term.strLit | none
  return text

/-- `e` with each slot's term replaced by what it stands for (`slotTerm`). -/
partial def fillSlots (fill : String → TermElabM Expr) (e : Expr) : TermElabM Expr := do
  if let some text := slotText? e then return ← fill text
  match e with
  | .app f a => return .app (← fillSlots fill f) (← fillSlots fill a)
  | _ => return e

/-- Whether `e` holds the antiquotation `a`: the core's term for its text, or its name. -/
def holds (a : Antiquote) (e : Expr) : Bool :=
  if a.formula then slotText? e == some a.spelling else e == toExpr a.name

/-- Whether `e` holds anything of the source but `a`: a formula, or a name the source writes. -/
def holdsOther (r : Read) (a : Antiquote) (e : Expr) : Bool :=
  (e.find? fun sub =>
    !holds a sub && ((slotText? sub).isSome || r.names.any (sub == toExpr ·))).isSome

/-- `e` with its smallest part of type `type` that holds `a` replaced by `value`, if it has one. -/
partial def replaceSmallest (a : Antiquote) (type value : Expr) (e : Expr) :
    MetaM (Option (Expr × Expr)) := do
  unless (e.find? (holds a)).isSome do return none
  if let .app f x := e then
    if let some (f', part) ← replaceSmallest a type value f then return some (.app f' x, part)
    if let some (x', part) ← replaceSmallest a type value x then return some (.app f x', part)
  if ← isDefEq (← inferType e) type then return some (value, e) else return none

/-- Each antiquotation with its value, elaborated where the quotation is, and the value's type.
What the guillemets enclose is read as a term, so that `«first :: second :: more»` antiquotes the
list. -/
def antiquoteValues (r : Read) : TermElabM (Array (Antiquote × Expr × Expr)) :=
  r.antiquotes.mapM fun a => withRef a.stx do
    let term ← match Parser.runParserCategory (← getEnv) `term (a.name.toString (escape := false)) with
      | .ok t => pure t
      | .error e => throwError "`{a.spelling}` does not antiquote a term: {e}"
    let value ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    return (a, value, ← instantiateMVars (← inferType value))

/-- `e` with each part an antiquotation holds replaced by the antiquoted value. -/
def fillAntiquotes (r : Read) (values : Array (Antiquote × Expr × Expr)) (e : Expr) :
    TermElabM Expr := do
  let mut e := e
  for (a, value, type) in values do
    -- Each occurrence, the leftmost first; each replacement removes one.
    for _ in [0:e.approxDepth.toNat * 4 + 16] do
      unless (e.find? (holds a)).isSome do break
      match ← replaceSmallest a type value e with
      | none => throwErrorAt a.stx "no part of the quoted text of type {type} holds `{a.spelling}`"
      | some (e', part) =>
        if holdsOther r a part then
          throwErrorAt a.stx "the part of type {type} that `{a.spelling}` stands for holds more \
            of the quoted text than `{a.spelling}`, which it would drop"
        e := e'
  return e

/-- The quotation `stx`, checked: of one sentence, the core sentence, unless a text is expected;
of several, the core text. Its antiquotations are filled first, then its formulas. `tamper`
changes the core text before the check, so that a test can show the check refusing a text that
does not print as the source reads. -/
def elabWith (stx : Syntax) (expected? : Option Expr)
    (tamper : ArtaSemantics.Text → ArtaSemantics.Text := id) : TermElabM Expr := do
  let r ← read stx
  let text := tamper r.text
  let values ← antiquoteValues r
  -- The formulas that stand for more than a term.
  let parts := values.filterMap fun (a, _, type) =>
    if a.formula && !type.isConstOf ``ArtaSemantics.Term then some a.spelling else none
  checkPrint stx r.items text parts
  let holes ← IO.mkRef {}
  let fill := slotTerm r.formulas holes
  -- One sentence is a sentence, unless a text is expected; several are a text.
  let textExpected ← match expected? with
    | some t => pure ((← whnfR t).isAppOfArity ``List 1)
    | none => pure false
  let core := match text, textExpected with
    | [s], false => toExpr s
    | _, _ => toExpr text
  fillSlots fill (← fillAntiquotes r values core)

@[term_elab quotation] def elabQuotation : TermElab := fun stx expected? =>
  elabWith stx expected?

end Arta.Certify.Quote
