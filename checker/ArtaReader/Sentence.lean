import ArtaReader.Layout
import ArtaReader.Modes
import ArtaReader.Notation

/-!
# Sentences

ArtaReader's sentences are a syntax category of their own, `arta_sentence`, and one parser,
`sentence`, chooses among them; Lean's tactic parser sees only `proofSentence`, which reads a
sentence as `sentence` does. So no tactic of Lean or Mathlib competes with a sentence: Lean's
tactics begin with a keyword, and no word of a sentence is one. A
sentence inside another, as in "To prove that p, note that q", is read by `sentence` too, never
as a tactic.

A sentence is its first line and every later line of code indented more deeply than its
block's sentences (`Layout.sentenceEnd`). Every form is tried on exactly that text, and a form
reads the sentence only if it reads all of it. Of the forms that do, the one of highest
priority is the sentence, as "Conversely, suppose q" is the converse's supposition rather than
the lead `Conversely` with the supposition `suppose q` (the general sentence, of the lowest
priority). Two of the same priority are an
ambiguity in the grammar, never resolved by which reads further: the sentence is then both
readings, a `choice` as Lean makes of a tie, which `rejectAmbiguousSentence` reports. However
many forms are tried, each sentence is read once ("Reading each sentence once"), so that reading
a proof takes time linear in its length at any depth.

Collecting failures (`arta.collectFailures`), a sentence of a proof that does not parse is
not an error that ends the module's build: since layout alone says where its block ends, the
sentence and the rest of its block are read as one `unreadSentence`, which records the error,
and the proof's parse goes on after the block (`ArtaReader/Collect.lean` admits its goal).
-/

namespace Arta

open Lean Parser

/-- ArtaReader's sentences. A form is declared `syntax (name := …) … : arta_sentence`, and
read only by `sentence`. -/
declare_syntax_cat arta_sentence (behavior := both)
@[term_parser high] def artaSentenceQuot : Parser := Layout.categoryQuot `arta_sentence

/-- A sentence's lead (G5): words that begin a sentence and assert nothing, `Then`, `Note that`,
`Now`, before its reasons and its move. Read only by `generalSentence`. -/
declare_syntax_cat arta_lead (behavior := both)
@[term_parser high] def artaLeadQuot : Parser := Layout.categoryQuot `arta_lead

/-- A sentence's reasons (G6), before its move: `By X,`, `Because p,`, a reason word such as
`Thus`, or a subject, `3.21 implies that`. Each asserts what the proof of the move's obligations
uses. Read only by `generalSentence`, in order, as many as the text gives. -/
declare_syntax_cat arta_reason (behavior := both)
@[term_parser high] def artaReasonQuot : Parser := Layout.categoryQuot `arta_reason

/-- A sentence's move (G7) that is no sentence of its own: the claim, which a lead or a reason
begins (`Then q`, `By X, q`). Every sentence form of `arta_sentence` is a move too, read after
a lead or a reason (`By X, there exist …`). Read only by `generalSentence`'s chooser
(`moveFn`). -/
declare_syntax_cat arta_move (behavior := both)
@[term_parser high] def artaMoveQuot : Parser := Layout.categoryQuot `arta_move

/-- One thing a reason cites (G6's `Cited`): a name, a number, a fact in words. A list of them
is `Arta.citedList`, in every place a reason cites. -/
declare_syntax_cat arta_cited (behavior := both)
@[term_parser high] def artaCitedQuot : Parser := Layout.categoryQuot `arta_cited

/-- What `proofSentence` reads in place of a sentence that does not parse, collecting failures:
never parsed from text, so this category is never read. -/
declare_syntax_cat arta_unread

/-- A sentence that does not parse, with the rest of its block, read so while failures are
collected (`arta.collectFailures`): its text, and the parse error, an atom placed where the
error is. No text is read as this form; `proofSentence` builds it. -/
syntax (name := unreadSentence) &"unread" &"sentence" : arta_unread

/-- The forms that may begin at `s.pos`: those indexed by the token there, and those with no
first token, highest priority first. -/
def sentenceForms (c : ParserContext) (s : ParserState) : List (Parser × Nat) :=
  match getCategory (parserExtension.getState c.env).categories `arta_sentence with
  | none => []
  | some category =>
    let (_, indexedForms) := indexed category.tables.leadingTable c s category.behavior
    (indexedForms ++ category.tables.leadingParsers).mergeSort (·.2 ≥ ·.2)

/-- The transparent sentence families, including their definition modes. Tools that inspect
sentence syntax use the same list as the parser's production actions. -/
def sentenceModeCategories : List Name :=
  [`arta_supposition, `arta_reduction, `arta_induction, `arta_case_split,
    `arta_ending, `arta_definition]

/-- All sentence and mode syntax kinds registered in an environment. -/
def sentenceFormKinds (env : Environment) : List Name :=
  let categories := (parserExtension.getState env).categories
  (`arta_sentence :: sentenceModeCategories).flatMap fun name =>
    (categories.find? name).map (·.kinds.toList.map (·.1)) |>.getD []

/-- The grammar nodes whose sole child selects a mode. -/
def productionKinds : List Name :=
  [`Arta.suppositionProduction, `Arta.reductionProduction,
    `Arta.inductionProduction, `Arta.caseSplitProduction, `Arta.endingProduction]

/-- A family's production returns its mode's syntax, retaining the original tokens and
positions. The category is transparent to every downstream reader. -/
def productionMode (stx : Syntax) : Syntax :=
  if productionKinds.contains stx.getKind then stx[0] else stx

/-- Preserve a parser's result while exposing a production's selected mode. -/
def exposeProduction (s : ParserState) : ParserState :=
  if s.hasError then s else
    let node := s.stxStack.back
    let mode := productionMode node
    if mode == node then s else s.popSyntax.pushSyntax mode

/-! ## Reading each sentence once

A sentence is read in a parser cache of its own, empty when its reading begins, and the outer
cache is restored when it ends, with the reading added to it under the sentence's key
(`sentenceKey`): its position, the end of the input it is given, and the parts of the context
Lean keys its own cache on. Lean's cache does not key on where the input ends
(`ParserContext.setEndPos`), so a term cached under one end could be taken for one read under
another; a sentence read in its own cache depends on nothing its key leaves out, so its reading
can be replayed wherever its key recurs. The readers that try several forms from one state
(`tryForms`, `readSentenceFn`) give each later attempt the sentence readings the earlier ones made
(`withReadingsOf`) and nothing else they cached.

So a sentence is read once, however many forms of the sentences around it read its block, and no
attempt copies a cache larger than its own sentence's: reading a proof takes time linear in its
length, at any depth, whether it reads or fails. -/

/-- The root of the names under which sentence readings are kept in the parser cache. -/
def sentenceReadingRoot : Name := `Arta.sentenceReading

/-- The parser-cache key of the reading of the sentence at `s.pos`, `unread` as `readSentenceFn`
has it: the cacheable context Lean keys its cache on, and, in the name, where the input ends,
since the sentence's own end is found within it and a sentence read while failures are collected
takes the rest of its block, and the precedence the reading starts after. -/
def sentenceKey (c : ParserContext) (s : ParserState) (unread : Bool) : ParserCacheKey :=
  { c.toCacheableParserContext with
    parserName := .num (.num sentenceReadingRoot c.endPos.byteIdx)
      (2 * s.lhsPrec + if unread then 1 else 0)
    pos := s.pos }

/-- Whether a parser-cache key's name is a sentence reading's (`sentenceKey`). -/
def isSentenceReading (name : Name) : Bool :=
  name.getPrefix.getPrefix == sentenceReadingRoot

/-- `read`, the reading of the sentence at `s.pos`, run in a cache of its own and kept in the
outer one under the sentence's key (`sentenceKey`); or, if the outer cache keeps it, replayed: the
nodes it pushed, where it ended, and its error. A reading that dropped nodes it did not push, or
recovered from errors, is not kept, since replaying it could not restore them. -/
def readOnceFn (unread : Bool) (read : ParserFn) : ParserFn := fun c s =>
  let key := sentenceKey c s unread
  match s.cache.parserCache[key]? with
  | some kept =>
    { s with stxStack := s.stxStack ++ kept.stx.getArgs, lhsPrec := kept.lhsPrec,
             pos := kept.newPos, errorMsg := kept.errorMsg }
  | none =>
    let outer := s.cache.parserCache
    let size := s.stxStack.size
    let errors := s.recoveredErrors.size
    let r := read c { s with cache.parserCache := {} }
    let restored := { r with cache.parserCache := outer }
    if r.stxStack.size < size || r.recoveredErrors.size != errors then restored else
    let kept : ParserCacheEntry :=
      { stx := mkNullNode (r.stxStack.extract size r.stxStack.size), lhsPrec := r.lhsPrec,
        newPos := r.pos, errorMsg := r.errorMsg }
    { restored with cache.parserCache := outer.insert key kept }

/-- `base`, with the sentence readings `r` keeps (`readOnceFn`) added to its cache: what a later
attempt from `base` may reuse of an earlier one, `r`, that started from it. -/
def withReadingsOf (base r : ParserState) : ParserState :=
  if r.cache.parserCache.size == base.cache.parserCache.size then base else
  let readings := r.cache.parserCache.fold (init := base.cache.parserCache)
    fun kept key reading => if isSentenceReading key.parserName then kept.insert key reading
      else kept
  { base with cache.parserCache := readings }

/-- Run each of `forms` (a parser, its priority, and its place in the caller's order), highest
priority first, from the state `s` in the context `c`, each with the sentence readings of the
forms before it (`withReadingsOf`) and nothing else they cached, and return each result with its
form's priority and place, in the order run. Once a form reads to `stop`, the forms of lower
priority are not run: none of them could be chosen, since a form of higher priority reads all of
it, and a tie is only among forms of one priority. So the general sentence, of the lowest, is read
only where no other form reads the sentence. -/
def tryForms (forms : List (Parser × Nat × Nat)) (c : ParserContext) (s : ParserState)
    (stop : String.Pos.Raw) : List (Nat × Nat × ParserState) :=
  -- `previous?`, the attempt before, whose readings the next attempt is given only if it runs.
  let rec go : List (Parser × Nat × Nat) → Option Nat → ParserState → Option ParserState →
      List (Nat × Nat × ParserState)
    | [], _, _, _ => []
    | (form, priority, place) :: rest, best?, base, previous? =>
      if best?.any (priority < ·) then [] else
      let base := match previous? with
        | some r => withReadingsOf base r
        | none => base
      let r := exposeProduction (form.fn c base)
      let best? := if best?.isNone && !r.hasError && r.pos ≥ stop then some priority else best?
      (priority, place, r) :: go rest best? base (some r)
  go forms none s none

/-- The kind of the node a form pushed, for messages. -/
def formKind (s : ParserState) : Name :=
  s.stxStack.back.getKind

/-- Whether the token at `s.pos` is a word that only ArtaReader's sentences begin with: one that
begins a sentence form and no tactic, as `We` or `Hence`, so that the text there is a sentence
even where no form reads it. Lean reads `exact` as an identifier too, and `let` begins both a
tactic and a sentence; neither is such a word. `ArtaReader/Clashes.lean` reports a tactic that
begins with a sentence's word. Leaves no trace in `s`. -/
def beginsWithSentenceWord (c : ParserContext) (s : ParserState) : Bool :=
  let read := tokenFn [] c s
  if read.hasError then false else
  let text := Layout.tokenText read.stxStack.back
  let word := Name.mkSimple text
  let categories := (parserExtension.getState c.env).categories
  let begins (category : Name) : Bool :=
    (categories.find? category).any fun cat => (cat.tables.leadingTable.get? word).isSome
  -- A lead or a reason begins a sentence too (`generalSentence`), and a subject reason begins
  -- with what it cites, capitalized, as `This implies that` and `Our induction hypothesis
  -- implies that` begin with `this` and the induction hypothesis (`arta_cited`).
  (begins `arta_sentence || begins `arta_lead || begins `arta_reason ||
    (text.front.isUpper && begins `arta_cited)) && !begins `tactic

/-- Whether the token at `s.pos` is a word a lead or a reason word begins with (`arta_lead`,
the word forms of `arta_reason`), as `Then` or `Thus`. Leaves no trace in `s`. -/
def beginsLeadOrReasonWord (c : ParserContext) (s : ParserState) : Bool :=
  let read := tokenFn [] c s
  if read.hasError || !read.stxStack.back.isIdent then false else
  let word := Name.mkSimple (Layout.tokenText read.stxStack.back)
  let categories := (parserExtension.getState c.env).categories
  let begins (category : Name) : Bool :=
    (categories.find? category).any fun cat => (cat.tables.leadingTable.get? word).isSome
  begins `arta_lead || begins `arta_reason

/-- In place of the sentence at `start`, which `failure` says does not parse: an
`unreadSentence` holding the text from `start` to the end of its block, so that the parse goes
on after it, and the error, placed where `failure` is. The text up to the block's end, not the
sentence's alone: the sentences after it in its block act on the goal it would have changed. -/
def unreadSentenceFn (c : ParserContext) (s : ParserState) (start : String.Pos.Raw)
    (failure : ParserState) : ParserState :=
  let stop := Layout.blockEnd c s start (Layout.blockColumn c start)
  let text := (String.Pos.Raw.extract c.inputString start stop).trimAsciiEnd.toString
  let textEnd : String.Pos.Raw := ⟨start.byteIdx + text.utf8ByteSize⟩
  let info := SourceInfo.original (c.mkEmptySubstringAt start) start
    { str := c.inputString, startPos := textEnd, stopPos := stop } textEnd
  let error := match failure.errorMsg with
    | some error => toString error
    | none => "no form reads it"
  let errorAt := SourceInfo.synthetic failure.pos failure.pos
  -- The node carries the text's position itself, so that its first and last tokens are the
  -- text's, not the error's, which has no whitespace after it: the next sentence is on a line
  -- of its own only if the whitespace after this one's last token has a line break.
  let node := Syntax.node info ``unreadSentence #[.atom info text, .atom errorAt error]
  (s.pushSyntax node).setPos stop

/-- The failure that got furthest, if it got beyond `beyond`: its error says most. -/
def failedFurthest (tried : List (Nat × ParserState)) (beyond : String.Pos.Raw) :
    Option ParserState :=
  tried.foldl (init := none) fun best (_, r) =>
    if !r.hasError || r.pos < beyond then best
    else match best with
      | some b => if r.pos > b.pos then some r else some b
      | none => some r

/-- Read the text from `s.pos` to `stop` as one sentence (see the module's description): the
form of highest priority that reads all of it, or, of two of one priority, both, a `choice`.
Quoted, the forms that read furthest are compared, `stop` being the input's end. An error if no
form reads all of it, the failure that says most. -/
def readFormsFn (c : ParserContext) (s : ParserState) (stop : String.Pos.Raw) : ParserState :=
  let start := s.pos
  let quoted := c.quotDepth > 0
  if h : stop ≤ c.inputString.rawEndPos then
    let within := c.setEndPos stop h
    -- Each form from the same state, so that none sees what another cached.
    let tried := if quoted then (sentenceForms c s).map fun (form, priority) =>
        (priority, exposeProduction (form.fn within s))
      else (tryForms ((sentenceForms c s).zipIdx.map fun ((form, priority), i) =>
        (form, priority, i)) within s stop).map fun (priority, _, r) => (priority, r)
    let read := tried.filter fun (_, r) => !r.hasError
    let furthest := read.foldl (fun p (_, r) => if r.pos > p then r.pos else p) start
    match read.filter (·.2.pos == furthest) with
    | (priority, chosen) :: others =>
      if !quoted && furthest < stop then
        -- No form reads the whole sentence.
        match failedFurthest tried furthest with
          | some failed => failed
          | none => chosen.mkUnexpectedErrorAt s!"this sentence goes on past the end of the form \
              {formKind chosen}, and no form reads all of it" furthest
      else match others.filter (·.1 == priority) with
        | [] => chosen
        | tied =>
          -- Every reading, as Lean keeps a tie, for `rejectAmbiguousSentence` to report.
          let readings := (chosen :: tied.map (·.2)).map (·.stxStack.back)
          chosen.popSyntax.pushSyntax (mkNode choiceKind readings.toArray)
    | [] => (failedFurthest tried start).getD (s.mkErrorAt "a sentence" start)
  else s.mkErrorAt "a sentence" start

/-! ## A scope's block

Every form that opens a scope (`scopeOpeners`) may take an indented block, as a claim and a case
always do: its scope is then the block, and it ends where the block's indentation ends. Without a block, its scope is the rest of the block it is in.
Which of the two the text must write is the rule of `ArtaReader/Scopes.lean`, which checks the layout
against the scopes the elaborator computes from the goals. Here the reader only reads the block:
a proof's sentence whose later lines hold a block is the opening sentence and the block, one
`scopedSentence`, which the elaborator runs as the opener and then the block, focused on the
scope's goal. Every reader of a proof's sentences reads the two as the opener followed by the
block's sentences (`Blocks.sentencesOf`), so the proof means what the same sentences mean flat. -/

/-- The forms that open a scope with a body of their own, the goal the sentences after them
prove: what they introduce or suppose holds there. A claim and a case
open one too, with the block they always take; a definition, `Take`, and a split into cases or
steps open none, since what a split leaves is the goals of its branches. -/
def scopeOpeners : List Name :=
  [`Arta.letSentence, `Arta.chooseSentence, `Arta.choiceMove,
    `Arta.existSentence, `Arta.eachChoose, `Arta.supposeSentence,
    `Arta.supposeContradiction, `Arta.supposeCondition, `Arta.firstSuppose,
    `Arta.converselySuppose, `Arta.wlogSentence, `Arta.strongInductionSentence,
    `Arta.sizeInductionSentence, `Arta.stepSentence]

/-- The forms that hold a sentence as their main part, with where it is: the general sentence's
move after its lead and reasons, the sentence a part's label or a display's number begins, and
the sentence `To prove that p, S` gives. -/
def sentenceHolders : List (Name × Nat) :=
  [(`Arta.generalSentence, 2), (`Arta.numberedDisplay, 3), (`Arta.partSentence, 3),
    (`Arta.toSentence, 3)]

/-- Whether the sentence `stx` opens a scope: it is a form of `scopeOpeners`, or holds one as its
main part (`sentenceHolders`), as `By 2.28, choose c such that p` holds its move. A sentence that
holds a block, as `In each case,` does, opens none by what the block holds. -/
partial def opensScope (stx : Syntax) : Bool :=
  if scopeOpeners.contains stx.getKind then true
  else if stx.isOfKind choiceKind then stx.getArgs.all opensScope
  else match sentenceHolders.lookup stx.getKind with
    | some i =>
      let held := stx[i]
      if held.isOfKind nullKind then held.getArgs.any opensScope else opensScope held
    | none => false

/-- The readers of a proof never parse this category: `scopedSentence` is its only form. -/
declare_syntax_cat arta_scoped

/-- A sentence that opens a scope, with its scope's block indented beneath it, as
`First suppose u - v = 0` with the sentences proving that direction. Never parsed from text by
this syntax: `proofSentence` builds it, from a proof's sentence whose later lines hold the block
(`readScopedFn`). -/
syntax (name := scopedSentence) arta_sentence Lean.Parser.Tactic.tacticSeq1Indented :
  arta_scoped

/-- A block's item as the sentences it holds, in order: a scoped sentence's opener, then its
block's sentences, each read so; any other item, itself. -/
partial def scopedItems (item : Syntax) : Array Syntax :=
  if item.isOfKind ``scopedSentence then #[item[0]] ++ item[1][0].getSepArgs.flatMap scopedItems
  else #[item]

/-- Whether the line of code `line` may begin a block of sentences: its first token is a
capitalized word only a sentence begins with, or the bracket of a label, `(a)` or `(5.56)`. A
lowercase word continues the sentence before it, as a consequence's `so q` does. -/
def mayBeginBlock (c : ParserContext) (s : ParserState) (line : Layout.Line) : Bool :=
  match line.words.head? with
  | some "(" => true
  | some word =>
    -- A sentence's word, a form's of `arta_sentence` or of one of its modes, as `Suppose`.
    let categories := (parserExtension.getState c.env).categories
    let begins (category : Name) : Bool :=
      (categories.find? category).any fun cat =>
        (cat.tables.leadingTable.get? (Name.mkSimple word)).isSome
    word.front.isUpper && (beginsWithSentenceWord c (s.setPos line.begins) ||
      sentenceModeCategories.any begins)
  | none => false

/-- Whether `stx` holds an empty block: a form whose block is part of it, as a case's or a
claim's, read without its block. -/
partial def holdsEmptyBlock (stx : Syntax) : Bool :=
  (stx.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented && stx[0].getNumArgs == 0) ||
    stx.getArgs.any holdsEmptyBlock

/-- Whether the token at `s.pos` begins a plain Lean tactic and no Arta sentence/mode/lead/reason,
so that proof-sentence period checks never intercept ordinary Lean tactics inside `:= by` blocks. -/
def isPureLeanTactic (c : ParserContext) (s : ParserState) : Bool :=
  let read := tokenFn [] c s
  if read.hasError then false else
  let text := Layout.tokenText read.stxStack.back
  if text == "(" then false else
  let word := Name.mkSimple text
  let categories := (parserExtension.getState c.env).categories
  let begins (category : Name) : Bool :=
    (categories.find? category).any fun cat => (cat.tables.leadingTable.get? word).isSome
  let isArta := begins `arta_sentence || begins `arta_lead || begins `arta_reason ||
    (text.front.isUpper && begins `arta_cited) || sentenceModeCategories.any begins
  begins `tactic && !isArta

/-- Whether the token at `pos` may open a second proof sentence on the same line. -/
def isProofSentenceOpener (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) : Bool :=
  let read := tokenFn [] c (s.setPos pos)
  if read.hasError then false else
  let text := Layout.tokenText read.stxStack.back
  if text == "(" then true else
  let word := Name.mkSimple text
  let categories := (parserExtension.getState c.env).categories
  let begins (category : Name) : Bool :=
    (categories.find? category).any fun cat => (cat.tables.leadingTable.get? word).isSome
  text.front.isUpper && (beginsWithSentenceWord c (s.setPos pos) ||
    sentenceModeCategories.any begins)

/-! ## Period advice

The reader says "Delete the final period. A sentence ends by layout." at a byte `b` in two cases
only, and in each a reading confirms it.

1. The sentence reads as written, and `b` is the last byte of its own text: the end of the words or
   formula its form read, before a justification or the block beneath it (`ownTextEnds`). Those
   ends are taken from the syntax the form produced. A `by` inside a term, of either kind
   (`byKinds`), is part of the term, never the sentence's block (`ownFinalPeriod?`).
2. The sentence does not read as written, `b` is a period at the end of one of its lines (or
   before a justification's `:=` on its line, which ends the line's text as a line break does),
   and the same text with `b` removed and nothing else changed reads completely as that sentence,
   its block included (`readsWithoutByte`). The candidates are tried in order, at most
   `periodCandidateBound` of them, and the first that reads is named (`confirmedPeriod?`).

Otherwise the reader reports the failure it has: the refusal of a sentence of its block if one was
refused, else the parse failure. No check runs over text before it has been read. A final-period
refusal of an inner sentence is kept even where the whole text reads another way (`Scoped`'s
`unreadBlock`). -/

/-- The kinds of `by`, a term's tactic block: part of a formula or a justification, never a
sentence's block. The same kinds as `ArtaReader/Opaque.lean`'s. -/
def byKinds : Array Name := #[``Lean.Parser.Term.byTactic, ``Lean.Parser.Term.byTactic']

/-- Whether `stx` is a block of sentences: a nonempty indented one (`tacticSeq1Indented`) or a
bracketed one. Its readers never look for one inside a `by` (`byKinds`). -/
def isSentenceBlock (stx : Syntax) : Bool :=
  (stx.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented && stx[0].getNumArgs > 0) ||
    stx.isOfKind ``Lean.Parser.Tactic.tacticSeqBracketed

/-- Where the sentence `stx`'s own text ends: the end of the last token of each stretch of its
words and formulas that a justification (`Arta.justification`) or the block beneath it
(`isSentenceBlock`) follows, and of its last stretch, in order. A justification's term and a
block's sentences are not its own text. A `by` inside a term (`byKinds`) is part of the term, and
its tactics are not searched for a block. Of a `choice`, the readings span the same text: the
first is read. -/
partial def ownTextEnds (stx : Syntax) : Array String.Pos.Raw :=
  let (ends, last?) := go stx (#[], none)
  match last? with
  | some last => ends.push last
  | none => ends
where
  /-- `stx`'s tokens added to `acc`: the ends found so far, and the end of the current stretch. -/
  go (stx : Syntax) (acc : Array String.Pos.Raw × Option String.Pos.Raw) :
      Array String.Pos.Raw × Option String.Pos.Raw :=
    let (ends, current) := acc
    if stx.isOfKind `Arta.justification || isSentenceBlock stx then
      match current with
      | some last => (ends.push last, none)
      | none => acc
    else if byKinds.contains stx.getKind || stx.isAtom || stx.isIdent then
      match stx.getTailPos? with
      | some tail => (ends, some tail)
      | none => acc
    else if stx.isOfKind choiceKind then
      if stx.getNumArgs > 0 then go stx[0] acc else acc
    else stx.getArgs.foldl (fun acc arg => go arg acc) acc

/-- Case 1: the first end of the read sentence `stx`'s own text (`ownTextEnds`) whose last byte is
a period, that byte. -/
def ownFinalPeriod? (c : ParserContext) (stx : Syntax) : Option String.Pos.Raw :=
  (ownTextEnds stx).findSome? fun tail =>
    if tail.byteIdx == 0 then none else
    let last := String.Pos.Raw.prev c.inputString tail
    if String.Pos.Raw.get c.inputString last == '.' then some last else none

/-- Where the block the sentence `stx` reads by its own syntax begins (`isSentenceBlock`), as
`Case p`'s, `In each case,`'s, a claim's, or a scoped sentence's; not inside a justification or a
`by` (`byKinds`). `none` if it reads none. -/
partial def ownBlockStart? (stx : Syntax) : Option String.Pos.Raw :=
  if stx.isOfKind `Arta.justification || byKinds.contains stx.getKind then none
  else if isSentenceBlock stx then stx.getPos?
  else if stx.isOfKind choiceKind then (stx.getArgs[0]?).bind ownBlockStart?
  else stx.getArgs.findSome? ownBlockStart?

/-- The most candidates case 2 tries for one sentence (`confirmedPeriod?`). -/
def periodCandidateBound : Nat := 16

/-- The option set while case 2 reads a sentence with a byte removed (`readsWithoutByte`): the
sentences read then give no case-2 advice of their own, so that the trial reads each once. -/
def confirmingPeriodOption : Name := `arta.confirmingPeriod

/-- Whether case 2's trial reading is running (`confirmingPeriodOption`). -/
def confirmingPeriod (options : Options) : Bool :=
  options.getBool confirmingPeriodOption

/-- Whether `read`, from `s.pos`, reads without error in the input with the byte at `b` removed and
nothing else changed: the positions after `b`, the end of the input and the saved position move
back by one. The reading starts from an empty cache, collects no failures, and is run with
`confirmingPeriodOption`; nothing of it is kept but the verdict. -/
def readsWithoutByte (read : ParserFn) (c : ParserContext) (s : ParserState)
    (b : String.Pos.Raw) : Bool :=
  let input := c.inputString
  let after := String.Pos.Raw.next input b
  let edited :=
    String.Pos.Raw.extract input 0 b ++ String.Pos.Raw.extract input after input.rawEndPos
  let shift (pos : String.Pos.Raw) : String.Pos.Raw :=
    if pos ≥ after then ⟨pos.byteIdx - (after.byteIdx - b.byteIdx)⟩ else pos
  let endPos := shift c.endPos
  if h : endPos ≤ edited.rawEndPos then
    let ictx := InputContext.mk edited c.fileName endPos h
    let options := (c.options.setBool confirmingPeriodOption true).setBool
      `arta.collectFailures false
    let trial := adaptUncacheableContextFn (fun core =>
      { core with toInputContext := ictx, options := options,
                  savedPos? := core.savedPos?.map shift }) read
    !(trial c { s with cache := initCacheForInput edited, errorMsg := none }).hasError
  else false

/-- The periods that end a line of the text from `start` to `stop`, in order: the last byte of a
token that its line's code ends with, or that a justification's `:=` follows on its line, by
Lean's own lexer. Fails explicitly with `scanFuelMessage` if the scan runs out of fuel with input
pending. -/
partial def lineEndPeriodsChecked (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw) (fuel : Nat := Layout.scanFuel) :
    Except String (Array String.Pos.Raw) :=
  let within := Layout.contextUpTo c stop
  go within (whitespace within (s.setPos start)) #[] fuel
where
  go (within : ParserContext) (s : ParserState) (found : Array String.Pos.Raw) :
      Nat → Except String (Array String.Pos.Raw)
    | 0 =>
      if !s.hasError && s.pos < stop && !within.atEnd s.pos then .error Layout.scanFuelMessage
      else .ok found
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || within.atEnd s.pos then .ok found else
      let read := tokenFn [] within s
      if read.hasError then
        let next := String.Pos.Raw.next within.inputString s.pos
        go within (whitespace within (s.setPos next)) found fuel
      else
        let token := read.stxStack.back
        let next := read.popSyntax
        let endsLine := Layout.endsLine token || next.pos ≥ stop || within.atEnd next.pos
        -- A justification on the same line ends the line's text as a line break does.
        let beforeJustification :=
          let after := tokenFn [] within next
          !after.hasError && Layout.tokenText after.stxStack.back == ":="
        let found := match token.getTailPos? (canonicalOnly := false) with
          | some tail =>
            if (endsLine || beforeJustification) && tail.byteIdx > 0 &&
                String.Pos.Raw.get within.inputString (String.Pos.Raw.prev within.inputString tail)
                  == '.' then
              found.push (String.Pos.Raw.prev within.inputString tail)
            else found
          | none => found
        go within next found fuel

/-- Case 2: of the periods that end the lines of the sentence from `start` to `stop`
(`lineEndPeriodsChecked`), the first, of at most `periodCandidateBound`, without which `read`
reads (`readsWithoutByte`). `none` if none does, or if the scan runs out of fuel. -/
def confirmedPeriod? (read : ParserFn) (c : ParserContext) (s : ParserState)
    (start stop : String.Pos.Raw) : Option String.Pos.Raw :=
  match lineEndPeriodsChecked c s start stop with
  | .error _ => none
  | .ok candidates =>
    (candidates.toList.take periodCandidateBound).find? (readsWithoutByte read c (s.setPos start))

/-- A period between two sentences on one line, from `start` to `stop`: one followed on its line
by a word that begins a sentence (`isProofSentenceOpener`), confirmed by reading: the text from
`start` to it reads as a sentence. -/
def sameLinePeriod? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw) :
    Option String.Pos.Raw :=
  match Layout.findSameLineDotCandidatesChecked c s start stop isProofSentenceOpener with
  | .error _ => none
  | .ok candidates => candidates.find? fun dotPos =>
    let codeEnd := (Layout.lastTokenEndChecked c s start dotPos).toOption.join.getD dotPos
    let r := readFormsFn c (s.setPos start) dotPos
    !r.hasError && r.pos ≥ codeEnd

/-- Whether `s` failed with a final-period refusal. -/
def isPeriodRefusal (s : ParserState) : Bool :=
  s.errorMsg.any (·.unexpected == Layout.finalPeriodMessage)

/-- What the lines after a proof's sentence hold (`readScopedFn`). -/
inductive Scoped where
  /-- The sentence opens a scope, and the lines are its block: the two, read. -/
  | block (read : ParserState)
  /-- The lines are a block of sentences, but beneath a sentence that opens no scope: the
  error, should the sentence not read whole. -/
  | stray (error : ParserState)
  /-- The text before the block reads as a sentence that opens a scope, but the block does not
  read: where it fails. A final-period refusal there is kept, however else the text reads. -/
  | unreadBlock (failure : ParserState)
  /-- The lines could not be scanned (`Layout.scanFuelMessage`). -/
  | refused (error : ParserState)
  /-- The lines hold no block. -/
  | none

/-- For each of `lines`, the least column of the lines after it, `none` for the last. -/
def leastColumnsAfter (lines : Array Layout.Line) : Array (Option Nat) :=
  (lines.foldr (init := ([], none)) fun line (after, least) =>
    (least :: after, some (min (least.getD line.column) line.column))).1.toArray

/-- Read the proof's sentence from `s.pos` to `stop` as an opening sentence and its block, if its
later lines hold one. Where the block would begin is found by layout alone: at the first line that
may begin a block (`mayBeginBlock`), no later line of the sentence left of it. The sentence is the
opener and its block if the text before that line reads as a form that opens a scope
(`opensScope`) and the text from it to `stop` reads as a block of sentences; else it is read
whole. Returns the `Scoped` verdict and the state the whole reading starts from
(`withReadingsOf`). No period is checked here: the reading is (`readSentenceFn`). -/
def readScopedFn (c : ParserContext) (s : ParserState) (stop : String.Pos.Raw) :
    Scoped × ParserState :=
  match Layout.linesAfterChecked c s s.pos stop with
  | .error msg => (.refused (s.mkUnexpectedErrorAt msg s.pos), s)
  | .ok lines =>
    let first? := (lines.zip (leastColumnsAfter lines)).find? fun (line, least) =>
      least.all (line.column ≤ ·) && mayBeginBlock c s line
    match first? with
    | none => (.none, s)
    | some (line, _) =>
      let head := readFormsFn c s line.begins
      let base := withReadingsOf s head
      if head.hasError || head.pos < line.begins || holdsEmptyBlock head.stxStack.back then
        (.none, base)
      else if h : stop ≤ c.inputString.rawEndPos then
        let block := Lean.Parser.Tactic.tacticSeq1Indented.fn (c.setEndPos stop h) head
        if block.hasError || block.pos < stop then
          if opensScope head.stxStack.back && block.hasError then
            (.unreadBlock block, withReadingsOf base block)
          else (.none, withReadingsOf base block)
        else if opensScope head.stxStack.back then
          -- Read: the whole reading is not tried, so nothing is carried to it.
          let node := mkNode ``scopedSentence #[head.stxStack.back, block.stxStack.back]
          (.block ((block.popSyntax.popSyntax).pushSyntax node), s)
        else
          -- A sentence and a block of sentences beneath it, but a sentence that opens no scope.
          let written := ((String.Pos.Raw.extract c.inputString s.pos line.begins).splitOn "\n").head!
          (.stray (s.mkUnexpectedErrorAt s!"`{written.trimAscii}` opens no scope, so the \
            sentences after it stay at its level: only `Let`, `Choose`, `Suppose` in all its \
            modes, a strong induction and a step open a scope that may be indented, as a claim's \
            and a case's always is" line.begins), withReadingsOf base block)
      else (.none, base)

/-- Read the sentence at `s.pos` (see the module's description). In a syntax quotation, as
`` `(tactic| Let $x ∈ $s) ``, written inline in code where layout means nothing, a sentence has
no region of its own: of the forms that read it, those reading furthest are compared. Outside
quotations, `readOnceFn` and `Layout.boundedEndChecked` keep the incoming block context so the
sentence's end is found from the block's column (even when the sentence's line begins with a
block comment or is a contained sentence on a continuation line); once `.ok stop` is found, the
saved layout position is set once before any form runs (`readScopedFn` and `readFormsFn`): for a
block-level sentence (`unread = true`), `Layout.lineMarginPos c start`; for a contained sentence
(`unread = false`, reached only through `Arta.sentence`), the incoming saved position's column
projected onto the contained sentence's own line (`Layout.marginPosOnLine c start (column of
c.savedPos?)`), or `Layout.lineIndentPos c start` when no saved position is set, so a contained
sentence inherits its enclosing block-level sentence's margin on both same-line and
continuation-line starts. With `unread`, as a proof's sentence, a sentence that opens a scope may
take its block (`readScopedFn`), and while failures are collected a sentence beginning with a
sentence's word that does not parse is read as an `unreadSentence` (`unreadSentenceFn`).

Period advice follows "Period advice" above. A sentence that reads is refused at the period
that ends its own text, if one does (case 1, `ownFinalPeriod?`), or at a period that separates it
from a second sentence on one line, if the text before that period reads as a sentence
(`sameLinePeriod?`). A sentence that does not read reports a final-period refusal it already
has, as a sentence of its block's; else the period at the end of one of its lines without which it
reads (case 2, `confirmedPeriod?`), not while such a trial is itself running; else a same-line
period as above; else the failure it has. -/
partial def readSentenceFn (unread : Bool) : ParserFn := fun c s =>
  let start := s.pos
  if c.quotDepth > 0 then readFormsFn c s c.endPos
  else if start ≥ c.endPos then
    -- A sentence a form contains that would begin past the form's own end, as after a label
    -- alone on its line: none, read without a token there, so that what it would have cached
    -- under that end, the end of the input, is not left for the sentence the next line begins.
    s.mkErrorAt "a sentence" start
  else
    readOnceFn unread (fun outer s =>
      -- The context the sentence is read in, before its margin is saved: case 2's trial reads
      -- the sentence again from it.
      let c := outer
      -- A sentence that does not parse, `failure`: an error, or, collecting failures, unread.
      let fail (failure : ParserState) : ParserState :=
        if unread && collecting c.env c.options && beginsWithSentenceWord c s then
          unreadSentenceFn c s start failure
        else failure
      match Layout.boundedEndChecked c s start with
      | .error msg => fail (s.mkUnexpectedErrorAt msg start)
      | .ok stop =>
        if (Layout.wordsAt c s stop).head? == some ":=" then
          -- A justification belongs to its sentence only indented more deeply, as the layout
          -- convention has it; here it would be read as a sentence of its own.
          fail (s.mkUnexpectedErrorAt "justification is not indented more deeply than its sentence"
            stop)
        else
          let marginPos :=
            if unread then Layout.lineMarginPos c start
            else match c.savedPos? with
              | some saved => Layout.marginPosOnLine c start (c.fileMap.toPosition saved).column
              | none => Layout.lineIndentPos c start
          Layout.withSavedPosFn marginPos (fun c s =>
            let checkPeriods := !(unread && isPureLeanTactic c s)
            -- The sentence read: case 1, then a period between two sentences on one line.
            let readWhole (read : ParserState) : ParserState :=
              if !checkPeriods then read else
              match ownFinalPeriod? c read.stxStack.back with
              | some period => fail (s.mkUnexpectedErrorAt Layout.finalPeriodMessage period)
              | none =>
                let ownStop := (ownBlockStart? read.stxStack.back).getD stop
                match sameLinePeriod? c s start ownStop with
                | some period => fail (s.mkUnexpectedErrorAt Layout.sameLinePeriodMessage period)
                | none => read
            -- The sentence not read, with the failure it has: a final-period refusal it already
            -- has; else case 2; else a period between two sentences on one line; else `failure`.
            let unreadWhole (failure : ParserState) : ParserState :=
              if !checkPeriods || isPeriodRefusal failure then fail failure else
              let confirmed := if confirmingPeriod c.options then none
                else confirmedPeriod? (readSentenceFn unread) outer s start stop
              match confirmed with
              | some period => fail (s.mkUnexpectedErrorAt Layout.finalPeriodMessage period)
              | none =>
                match sameLinePeriod? c s start stop with
                | some period => fail (s.mkUnexpectedErrorAt Layout.sameLinePeriodMessage period)
                | none => fail failure
            let (withBlock, base) :=
              if unread && checkPeriods then readScopedFn c s stop else (.none, s)
            match withBlock with
            | .block read => readWhole read
            | .refused error => fail error
            -- A sentence of the block refused at a final period: kept, however else the text
            -- reads.
            | .unreadBlock block =>
              if isPeriodRefusal block then fail block else
              let read := readFormsFn c base stop
              if read.hasError then unreadWhole block else readWhole read
            | .stray error =>
              let read := readFormsFn c base stop
              if read.hasError then unreadWhole error else readWhole read
            | .none =>
              let read := readFormsFn c base stop
              if read.hasError then unreadWhole read else readWhole read) c s) c s

/-- Read the sentence at `s.pos`, as a form's part that is a sentence, as in "To prove that p,
S", is read: one that does not parse is an error, so that the form does not read it. -/
def sentenceFn : ParserFn := readSentenceFn (unread := false)

/-- A sentence of ArtaReader (see the module's description), as a part of a form. -/
def sentence : Parser :=
  { fn := sentenceFn }

/-- A sentence of a proof, as Lean's tactic parser reads it: `sentence`, except that while
failures are collected, one that does not parse is read, with the rest of its block, as an
`unreadSentence`. -/
def proofSentence : Parser :=
  { fn := readSentenceFn (unread := true) }

/-- A sentence prints as its form does. -/
@[combinator_formatter sentence] def sentence.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `arta_sentence

/-- A sentence parenthesizes as its form does. -/
@[combinator_parenthesizer sentence] def sentence.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `arta_sentence 0

/-- A proof's sentence prints as its form does. -/
@[combinator_formatter proofSentence] def proofSentence.formatter : PrettyPrinter.Formatter :=
  sentence.formatter

/-- A proof's sentence parenthesizes as its form does. -/
@[combinator_parenthesizer proofSentence]
def proofSentence.parenthesizer : PrettyPrinter.Parenthesizer :=
  sentence.parenthesizer

attribute [run_parser_attribute_hooks, tactic_parser] proofSentence

/-! ## The general sentence (G5)

`Sentence ::= [Lead] {Reason} Move`: one form,
`generalSentence`, whose lead is a form of `arta_lead`, whose reasons are forms of
`arta_reason`, read in order as many as the text gives, and whose move is read by a chooser of
its own (`moveFn`), as `readSentenceFn` reads a sentence: every move is tried from the same state,
and of those that read furthest the one of highest priority is the move. So no pairing of a
reason and a move has a priority of its own: a move that spells
out words, as `there exist … such that` does, has the default priority, the claim, which can be
almost any words, a low one, and `By X, there exist x such that p` is the choice, never the claim
of the formula `there exist x such that p`. The reasons are read greedily, each committing once
its words are read: `Thus 3.21 implies that q` is the word `Thus`, the subject `3.21 implies
that`, and the claim `q`, never the claim of the application `3.21 implies that q` (A2).

The moves are the forms of `arta_move`, the claim, and, after a lead or a reason, every sentence
form of `arta_sentence` but this one: a sentence form is a move that may also stand alone. -/

/-- The forms of category `cat` indexed by the token at `s.pos`, each with its priority. -/
def indexedForms (cat : Name) (c : ParserContext) (s : ParserState) : List (Parser × Nat) :=
  match getCategory (parserExtension.getState c.env).categories cat with
  | none => []
  | some category => (indexed category.tables.leadingTable c s category.behavior).2

/-- The forms of category `cat` that may begin at `s.pos`: those indexed by the token there,
and those with no first token. -/
def categoryForms (cat : Name) (c : ParserContext) (s : ParserState) : List (Parser × Nat) :=
  match getCategory (parserExtension.getState c.env).categories cat with
  | none => []
  | some category => indexedForms cat c s ++ category.tables.leadingParsers

/-- Choose a mode from an independent attempt of each production alternative. Lean's
category parser shares term caches between alternatives; these bounded formula readers must
instead start from the same state, just as the outer sentence chooser does. -/
def modeCategory (category : Name) : Parser :=
  let original := categoryParser category 0
  { original with fn := fun c s =>
    let forms := (categoryForms category c s).mergeSort (·.2 ≥ ·.2)
    let run := if c.quotDepth > 0 then
        forms.map fun (p, priority) => (priority, p.fn c s)
      else (tryForms (forms.zipIdx.map fun ((p, priority), i) => (p, priority, i))
        c s c.endPos).map fun (priority, _, result) => (priority, result)
    let successful := run.filter (!·.2.hasError)
    let furthest := successful.foldl (fun pos (_, result) => max pos result.pos) s.pos
    let best := (successful.filter (·.2.pos == furthest)).mergeSort (·.1 ≥ ·.1)
    match best with
    | (priority, chosen) :: others =>
      let tied := others.filter (·.1 == priority)
      if tied.isEmpty then chosen
      else chosen.popSyntax.pushSyntax (mkNode choiceKind
        ((chosen :: tied.map (·.2)).map (·.stxStack.back)).toArray)
    | [] =>
      let failed := run.foldl (init := none) fun current (_, result) =>
        match current with
        | some (old : ParserState) => if result.pos > old.pos then some result else current
        | none => some result
      failed.getD (s.mkError "a sentence mode") }

@[combinator_formatter modeCategory] def modeCategory.formatter (category : Name) :
    PrettyPrinter.Formatter := PrettyPrinter.Formatter.categoryParser.formatter category
@[combinator_parenthesizer modeCategory] def modeCategory.parenthesizer (category : Name) :
    PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.categoryParser.parenthesizer category 0

/-- Whether a word formula (`ArtaReader.WordFormulas`, the category `arta_word_formula`) may
begin at `s.pos`: `There exist`, `For all`, `If`, `The desired result`. -/
def beginsWordFormula (c : ParserContext) (s : ParserState) : Bool :=
  !(indexedForms `arta_word_formula c s).isEmpty

/-- The syntax kind of the general sentence, which its own move never is. -/
def generalSentenceKind : Name := `Arta.generalSentence

/-- Read a sentence's move at `s.pos` (see "The general sentence"), `prefixed` if a lead or a
reason precedes it. Without one, a move of `arta_move`, the claim, is read only where a word
formula begins, as in `There exist x such that p, as desired`, whose ending makes it the claim of
the existential (A7): a sentence never begins with a name, which Lean would weigh against its own
tactics, and a sentence form that stands alone is read as itself, not as a move. -/
def moveFn (prefixed : Bool) : ParserFn := fun c s =>
  let start := s.pos
  let moves := (categoryForms `arta_move c s).map ((·, true))
  let forms := if prefixed then moves ++ (categoryForms `arta_sentence c s).map ((·, false))
    else if beginsWordFormula c s then moves else []
  -- Each form from the same state, so that none sees what another cached; highest priority
  -- first, each with its place in `forms`.
  let placed := forms.zipIdx.map fun (((form, priority), _), i) => (form, priority, i)
  let sorted := placed.mergeSort (·.2.1 ≥ ·.2.1)
  let run := if c.quotDepth > 0 then sorted.map fun (form, priority, i) => (priority, i, exposeProduction (form.fn c s))
    else tryForms sorted c s c.endPos
  let tried := run.map fun (priority, _, r) => (priority, r)
  let read := tried.filter fun (_, r) =>
    !r.hasError && r.stxStack.back.getKind != generalSentenceKind
  let furthest := read.foldl (fun p (_, r) => if r.pos > p then r.pos else p) start
  match (read.filter (·.2.pos == furthest)).mergeSort (·.1 ≥ ·.1) with
  | (priority, chosen) :: others =>
    match others.filter (·.1 == priority) with
    | [] => chosen
    | tied =>
      -- Both readings, as Lean keeps a tie, for `rejectAmbiguousSentence` to report.
      let readings := (chosen :: tied.map (·.2)).map (·.stxStack.back)
      chosen.popSyntax.pushSyntax (mkNode choiceKind readings.toArray)
  | [] =>
    -- The failure that got furthest says most; of several as far, the first of `forms`, the
    -- moves before the sentence forms, whatever order they were tried in.
    let failed := (run.mergeSort (·.2.1 ≤ ·.2.1)).foldl (init := none) fun best (_, _, r) =>
      if !r.hasError then best
      else match best with
        | some (b : ParserState) => if r.pos > b.pos then some r else some b
        | none => some r
    failed.getD (s.mkErrorAt "a move" start)

/-- Read the move of the general sentence being read: `prefixed` if the lead and the reasons
before it, the last two nodes on the stack (an optional lead, the reasons), are not both
empty. -/
def sentenceMoveFn : ParserFn := fun c s =>
  let n := s.stxStack.size
  let prefixed := n ≥ 2 &&
    ((s.stxStack.get! (n - 1)).getNumArgs + (s.stxStack.get! (n - 2)).getNumArgs) > 0
  moveFn prefixed c s

/-- The move of the general sentence (`moveFn`). -/
def sentenceMove : Parser :=
  { fn := sentenceMoveFn }

/-- A move prints as its form does. -/
@[combinator_formatter sentenceMove] def sentenceMove.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `arta_move

/-- A move parenthesizes as its form does. -/
@[combinator_parenthesizer sentenceMove]
def sentenceMove.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `arta_move 0

/--
The general sentence (G5): a lead, its reasons, and its move. `Then q`, `Thus q`, `By X, q`,
`Then, by 3.21 and 3.22, there exist x such that p := j`, `Because p, it suffices to show q`. The
lead asserts nothing; each reason asserts what the proof of the move's obligations uses, and a
move with no obligation takes none. The elaborator, the validator, the translator and the
tokenizer read the reasons and the move through registries, by their syntax kinds, so that a
library adds a reason or a move in its own module.
-/
syntax (name := generalSentence) (priority := low) (atomic(arta_lead))?
  (atomic(arta_reason))* sentenceMove :
  arta_sentence

end Arta
