import ArtaReader.Reserved
import ArtaReader.Pattern
import ArtaReader.LineStart
import ArtaReader.Points
import ArtaReader.Bounds
import Lean.Meta.Coe

/-!
# Binders

One binder grammar for every slot that binds names:

    Binders ::= Group { "and" Group } ["such that" Prop]
    Group::= Name { "," Name } [ ":" Type | Rel Term ]          Rel ∈ ∈ ∉ ⊆ ⊂ ⊇ ⊃ < ≤ > ≥ ≠
              | Name { "," Name } "be" NounPhrase                  "V be a vector space over F"
              | Det NounWords Name { "," Name } NounRest           "a basis v of V", "bases v, w of V"
    Prefix::= "For each" Binders ","                             before Define and Choose

The slots: a statement's `Let` and `Throughout` (`Arta.Preamble.bindings`), the words `for all
B, φ` and `there exist B such that φ` (`ArtaReader.WordFormulas`), and in proofs `Let`, `Choose` and
`There exist`, `If B, then q`, a claim's range `q for every B`, an induction's `, for every B`, and
the `For each B,` prefix. A group is a statement's binding (`Arta.Preamble.binding`: names, then a
type, a binder predicate, or nothing) or a noun phrase in scope (`arta_noun_binder`, whose forms
`ArtaReader.NounBinders` declares once the noun phrases of definitions and structures exist). Groups are
joined by `and`, the next group's determiner repeated or not (`and every a : τ`); a comma ends the
binders, as it ends `for all x ∈ S, φ`.

What a group says of a name it binds (`Group.bound`) is read once here, for every slot: nothing,
a type, `x ∈ S` (over a type `T`, `x : T`), `x > 0`, or the noun phrase's proposition, `v is a basis
of V`; `such that p` is said of all the names together, after them.

The statement's grammar (`binding`, `bindings`, `rangeBindings`) and the readers that bound a
formula by its sentence's layout end are here too, under their `ArtaReader.Preamble` names, which B5's
`Throughout`, B6's definitions and B7's structures read.
-/

namespace Arta.Preamble

open Lean Parser

/-! ## Reading a sentence up to its layout boundary -/

/-- The end of the last code token from `start` to `stop` (`Layout.lastTokenEndChecked`). -/
def lastTokenEnd? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw) :
    Option String.Pos.Raw :=
  (Layout.lastTokenEndChecked c s start stop).toOption.join

/-- The column of the first token of the line `pos` is on: the line's indentation. -/
def lineIndentation (c : ParserContext) (pos : String.Pos.Raw) : Nat :=
  (c.fileMap.toPosition (Layout.lineIndentPos c pos)).column

/-- Where the authored code of the statement sentence being read ends: the end of its last code
token within its layout region (`Layout.boundedEndChecked`), failing explicitly if either
100,000-token scan runs out of fuel with input pending. -/
def sentenceBoundChecked (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) :
    Except String String.Pos.Raw := do
  let start := c.savedPos?.getD pos
  let margin := Layout.lineIndentPos c start
  let scanStart :=
    if (c.fileMap.toPosition start).line == (c.fileMap.toPosition pos).line then pos
    else start
  let stop ← Layout.boundedEndChecked c s scanStart (some margin)
  match ← Layout.lastTokenEndChecked c s pos stop with
  | none => return stop
  | some last => return last

/-- Best-effort sentence bound for non-parsing callers; parsers use `sentenceBoundChecked`. -/
def sentenceBound (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) : String.Pos.Raw :=
  (sentenceBoundChecked c s pos).toOption.getD c.endPos

/-- `p` from where the state is, with the position saved at `pos` (`withPosition`'s, for
`checkColGt` and the sentence's end). -/
def atSavedPosition (pos : String.Pos.Raw) (p : ParserFn) : ParserFn := fun c s =>
  (withPosition { fn := fun c' s' => p c' (s'.setPos s.pos) }).fn c (s.setPos pos)

/-- `p`, read only before the end of its statement sentence (`sentenceBoundChecked`), and, with
`slot`, before the first of the slot's stop phrases outside brackets before which `p` reads: a
stop phrase inside the formula, as the `such that` of `there exists x such that q`, belongs to
it. Where `p` reads before none, the failure is the one before the first. Inside syntax quotations
(`c.quotDepth > 0`), layout bounds are bypassed so inline quotations stay unaffected. -/
def boundedFn (slot? : Option StopSlot) (p : ParserFn) : ParserFn := fun c s =>
  let withinBound (bound : String.Pos.Raw) : ParserState :=
    -- The formula's later lines are its sentence's, indented more deeply than the sentence's line,
    -- wherever on the line the formula begins: an application's arguments there are its own
    -- (`checkColGt`), as in `Suppose ∀ p, f p = g` with `(h p)` on the next line.
    let start := c.savedPos?.getD s.pos
    let p := if c.quotDepth > 0 then p else atSavedPosition (Layout.lineIndentPos c start) p
    let within (stop : String.Pos.Raw) : ParserState :=
      -- `endPos` is absent from Lean's parser-cache key: a term parsed under another
      -- formula boundary cannot be reused here or left behind for an outer reader.
      let read := if h : stop ≤ c.inputString.rawEndPos then
          withResetCacheFn p (c.setEndPos stop h) s
        else p c s
      -- The artificial formula boundary may precede the sentence's trailing whitespace/comments.
      -- Restore the ordinary token-parser position before a following clause or next sentence reads.
      if read.hasError then read else
        let resumed := whitespace c read
        let trailing := c.substring (startPos := read.pos) (stopPos := resumed.pos)
        resumed.popSyntax.pushSyntax (read.stxStack.back.addTrailing trailing)
    match slot? with
    | none => if c.quotDepth > 0 then p c s else within bound
    | some slot =>
      -- From `start`, the reading before the next stop phrase, or before a later one where that
      -- fails; `fuel` bounds the phrases tried.
      let rec before (start : String.Pos.Raw) : Nat → ParserState
        | 0 => if c.quotDepth > 0 then p c s else within bound
        | fuel + 1 => match phraseStart? c s start bound slot.phrases with
          | none => if c.quotDepth > 0 then p c s else within bound
          | some (phrase, words) =>
            let read := within phrase
            if !read.hasError then read else
            let later := before (Layout.afterWords c s phrase words.length) fuel
            if later.hasError then read else later
      before s.pos 64
  if c.quotDepth > 0 then withinBound c.endPos
  else match sentenceBoundChecked c s s.pos with
    | .error msg => s.mkUnexpectedErrorAt msg s.pos
    | .ok bound => withinBound bound

/-- `p`, bounded within its statement sentence (`boundedFn`). -/
def bounded (slot? : Option StopSlot) (p : Parser) : Parser :=
  { p with fn := boundedFn slot? p.fn }

/-- `bounded slot? p` prints as `p` does. -/
@[combinator_formatter bounded] def bounded.formatter (_ : Option StopSlot)
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `bounded slot? p` parenthesizes as `p` does. -/
@[combinator_parenthesizer bounded] def bounded.parenthesizer (_ : Option StopSlot)
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- A formula of a statement sentence: a term ending at the sentence's layout boundary. -/
@[run_parser_attribute_hooks] def sentenceTerm : Parser :=
  bounded none (termParser 0)

/-- A binding's set or type, or a supposition: a term ending at the sentence's layout boundary and
before `and` or `such that` (`StopSlot.statement`). -/
@[run_parser_attribute_hooks] def statementTerm : Parser :=
  bounded (some .statement) (termParser 0)

/-- A binder predicate, its relation then its side, whose side `slot`'s stop phrase leaves
empty, as `x ∈ such that p`: refused, saying to bracket the term. -/
def emptySideFn (slot : StopSlot) (p : ParserFn) : ParserFn := fun c s =>
  let relation := tokenFn [] c s
  -- A word is no relation, as `be` of `Let x be such that p` is not: the predicate is not there.
  if relation.hasError || relation.stxStack.back.isIdent then p c s else
  let side := relation.pos
  match phraseStart? c s side c.endPos slot.phrases with
  | some (stop, words) =>
    if stop == side then
      s.mkErrorAt s!"a term before `{StopSlot.phraseText words}`, which ends {slot.description} \
        outside brackets; a term with these words is bracketed, `(…)`" side
    else p c s
  | none => p c s

/-- `p`, a binder predicate, refused where its side is empty (`emptySideFn`). -/
def emptySide (slot : StopSlot) (p : Parser) : Parser :=
  { p with fn := emptySideFn slot p.fn }

/-- `emptySide slot p` prints as `p` does. -/
@[combinator_formatter emptySide] def emptySide.formatter (_ : StopSlot)
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `emptySide slot p` parenthesizes as `p` does. -/
@[combinator_parenthesizer emptySide] def emptySide.parenthesizer (_ : StopSlot)
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- A binding's predicate, `∈ S`, `≤ d`: Lean's binder predicate, bounded as `statementTerm`, its
side not empty (`emptySide`). -/
@[run_parser_attribute_hooks] def statementBinderPred : Parser :=
  emptySide .statement (bounded (some .statement) (categoryParser `binderPred 0))

/-- Whether the token at `pos` may open a second statement sentence on the same line. -/
def isStatementOpener (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) : Bool :=
  match Layout.wordsAt c s pos with
  | word :: _ =>
    ["Let", "Suppose", "By", "Note", "Then", "Under", "Define", "The", "A", "An", "Proof"].contains word
  | [] => false

/-- Whether `pos` opens an actual top-level command in context `c` within `[pos, c.endPos)`. -/
def isBookCommandOpener (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) : Bool :=
  Layout.isCommandAt c s pos c.endPos

/-- `p`, a form of a statement's sentence or a book's command, read to the end of its text: an error
where `p` stops short of it. A space or comment after the last token is that token's. -/
def toEndFn (isBookCommand : Bool) (p : ParserFn) : ParserFn := fun c s =>
  let r := p c s
  if r.hasError then r else
  let r' := whitespace c r
  if r'.pos < c.endPos then
    let message := if isBookCommand then
        Layout.joinedCommandMessage ((Layout.wordsAt c r' r'.pos).headD "command")
      else "unexpected input before the end of the sentence"
    r'.mkUnexpectedErrorAt message r'.pos
  else if r'.pos > r.pos && r.stxStack.size > s.stxStack.size then
    let trailing := c.substring (startPos := r.pos) (stopPos := r'.pos)
    r'.popSyntax.pushSyntax (r.stxStack.back.addTrailing trailing)
  else r'

/-- The first command joined to the book's command `p` that begins at `s.pos`, in the text of `c`:
where it begins, and its first word. The text before it reads as `p`; for a command with a slot of raw
wording, `rawWording?` gives the parser of its words before the slot and the lengths its wording may
have. -/
def joinedCommandChecked? (c : ParserContext) (s : ParserState) (p : ParserFn)
    (rawWording? :
      Option (ParserFn × (ParserContext → Array (String.Pos.Raw × String) → Array Nat))) :
    Except String (Option (String.Pos.Raw × String)) :=
  match rawWording? with
  | some (guardFn, candidateSplits) =>
    let g := withResetCacheFn guardFn c s
    if g.hasError then .ok none
    else Layout.findJoinedCommandSplitsChecked c s g.pos c.endPos candidateSplits
  | none =>
    let skipTokens : List String :=
      [",", ":", "=", "∈", "⊆", "and", "or", "such", "that", "be", "of", "by", "is", "proved", ")",
        "]", "}", "⟩"]
    Layout.findJoinedCommandChecked c s s.pos c.endPos fun c _ toks i =>
      let (splitPos, tokText) := toks[i]!
      if skipTokens.contains tokText then false else
      let before := Layout.contextUpTo c splitPos
      let r := withResetCacheFn p before s
      !r.hasError && (whitespace before r).pos ≥ splitPos

/-- Outer layout-boundary combinator for statement sentences and standalone book commands.
Computes the layout stop via `Layout.boundedEndChecked` using the grammar's bound (for book
commands, honoring any outer margin carried in `c.savedPos?` projected onto `start`'s line so
wrapped joined suffixes parse at the original command's margin with exact source bytes; for
`lineStartBoundary`, column 0; for statement sentences, `Layout.lineMarginPos` so an inline
statement on a heading's line preserves the heading's margin while each later line keeps its own
indentation), and reads `p` to that stop (`toEndFn`) with a reset parser cache. Whether it reads or
not, it is refused at its first point that means something (`Points.refusal?`), or, a book's command,
where another is joined to it (`joinedCommandChecked?`), whichever comes first. Bypasses layout
bounds inside syntax quotations (`c.quotDepth > 0`). -/
def statementSentenceFn (useLineStart isBookCommand : Bool) (p : ParserFn)
    (rawWording? :
      Option (ParserFn × (ParserContext → Array (String.Pos.Raw × String) → Array Nat)) := none) :
    ParserFn := fun c s =>
  if c.quotDepth > 0 then p c s
  else
    let start := s.pos
    let marginPos : String.Pos.Raw :=
      if useLineStart then Arta.lineStartOf c start
      else if isBookCommand then
        match c.savedPos? with
        | some saved => Layout.marginPosOnLine c start (c.fileMap.toPosition saved).column
        | none => Layout.lineIndentPos c start
      else Layout.lineMarginPos c start
    Layout.withSavedPosFn marginPos (fun c s =>
      let read := withResetCacheFn (toEndFn isBookCommand p)
      let begins := if isBookCommand then isBookCommandOpener else isStatementOpener
      let judged : Except String ParserState := do
        let stop ← Layout.boundedEndChecked c s start
        let c := Layout.contextUpTo c stop
        match ← if isBookCommand then joinedCommandChecked? c s p rawWording? else pure none with
        | some (joined, opener) =>
          return match ← Points.refusal? read begins .statement c s joined none with
            | some refusal => Points.refuse c s refusal
            | none => s.mkUnexpectedErrorAt (Layout.joinedCommandMessage opener) joined
        | none =>
          let whole := read c s
          let stx? := if whole.hasError then none
            else some (mkNullNode (whole.stxStack.extract s.stxStack.size whole.stxStack.size))
          return match ← Points.refusal? read begins .statement c s stop stx? with
            | some refusal => Points.refuse c s refusal
            | none => whole
      match judged with
      | .ok result => result
      | .error msg => s.mkUnexpectedErrorAt msg start) c s

/-- `p`, refused at the first number with a bare trailing point in what it read
(`Layout.bareDecimal?`). It stands around the choice among a heading's bodies, for what is no
sentence of theirs, as the item of a citation, `(cited: Source, Theorem 1.)`: a sentence has its own
points judged (`statementSentenceFn`). -/
def withoutBareDecimalFn (p : ParserFn) : ParserFn := fun c s =>
  let r := p c s
  if r.hasError || c.quotDepth > 0 then r else
  match (r.stxStack.extract s.stxStack.size r.stxStack.size).findSome? Layout.bareDecimal? with
  | some (number, written) => s.mkUnexpectedErrorAt (Layout.bareDecimalMessage written) number
  | none => r

/-- `p`, refused at a number with a bare trailing point (`withoutBareDecimalFn`). -/
def withoutBareDecimal : Parser → Parser := withFn withoutBareDecimalFn

@[combinator_formatter withoutBareDecimal] def withoutBareDecimal.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

@[combinator_parenthesizer withoutBareDecimal] def withoutBareDecimal.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- Enclose a statement sentence in its layout boundary (`statementSentenceFn`). -/
def statementBoundary : Parser → Parser := withFn (statementSentenceFn false false)

@[combinator_formatter statementBoundary] def statementBoundary.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

@[combinator_parenthesizer statementBoundary] def statementBoundary.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- Enclose a `structureSentence` (`withLineStart`, column 0 stop) in its layout boundary. -/
def lineStartBoundary : Parser → Parser := withFn (statementSentenceFn true false)

@[combinator_formatter lineStartBoundary] def lineStartBoundary.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

@[combinator_parenthesizer lineStartBoundary] def lineStartBoundary.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- Enclose a standalone book command guarded by `guard` so non-matching commands never interfere
with headings or sibling commands. Optional `rawSplits?` enumerates valid complete prefix split
indices for commands with a raw wording slot (`adoptApplication`, `adoptIdentification`). -/
def guardedBookBoundary (guard : Parser) (p : Parser)
    (rawSplits? : Option (ParserContext → Array (String.Pos.Raw × String) → Array Nat) := none) :
    Parser where
  fn c s :=
    if c.quotDepth > 0 then p.fn c s
    else
      let g := lookaheadFn guard.fn c s
      if g.hasError then g.setPos s.pos
      else
        let rawWording? := rawSplits?.map (guard.fn, ·)
        statementSentenceFn false true p.fn rawWording? c s
  info := p.info

@[combinator_formatter guardedBookBoundary] def guardedBookBoundary.formatter
    (_ : PrettyPrinter.Formatter) (p : PrettyPrinter.Formatter)
    (_ : Option (ParserContext → Array (String.Pos.Raw × String) → Array Nat) := none) :
    PrettyPrinter.Formatter := p

@[combinator_parenthesizer guardedBookBoundary] def guardedBookBoundary.parenthesizer
    (_ : PrettyPrinter.Parenthesizer) (p : PrettyPrinter.Parenthesizer)
    (_ : Option (ParserContext → Array (String.Pos.Raw × String) → Array Nat) := none) :
    PrettyPrinter.Parenthesizer := p

attribute [run_parser_attribute_hooks] guardedBookBoundary

/-- Enclose a `Throughout, let/suppose …` standing command with its opening guard so it never
interferes with `Throughout, we think of` or `Throughout, we apply`. -/
def throughoutBoundary : Parser → Parser := withFn fun f c s =>
  if c.quotDepth > 0 then f c s
  else
    let guard := nonReservedSymbol "Throughout" (includeIdent := true) >> symbol ", " >>
      (nonReservedSymbol "let" <|> nonReservedSymbol "Let" <|>
       nonReservedSymbol "suppose" <|> nonReservedSymbol "Suppose")
    let g := lookaheadFn guard.fn c s
    if g.hasError then g.setPos s.pos
    else statementSentenceFn false true f none c s

@[combinator_formatter throughoutBoundary] def throughoutBoundary.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

@[combinator_parenthesizer throughoutBoundary] def throughoutBoundary.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

initialize
  register_parser_alias statementBoundary { stackSz? := none }
  register_parser_alias lineStartBoundary { stackSz? := none }
  register_parser_alias throughoutBoundary { stackSz? := none }

/-! ## The grammar -/

/-- Whether the whitespace just before `pos` in `input` holds a line break. -/
partial def linebreakBefore (input : String) (pos : String.Pos.Raw) : Bool :=
  if pos.byteIdx == 0 then false else
  let before := String.Pos.Raw.prev input pos
  match String.Pos.Raw.get input before with
  | '\n' => true
  | ' ' | '\t' | '\r' => linebreakBefore input before
  | _ => false

/-- Succeed, reading nothing, where a line or bounded sentence ends (`c.atEnd` or
`linebreakBefore`). Lean's `checkLinebreakBefore` reads the syntax before, which a lookahead's
first parser has none of. -/
def lineBreakHere : Parser where
  fn c s :=
    if c.atEnd s.pos || linebreakBefore c.inputString s.pos ||
        (c.quotDepth > 0 && !c.atEnd s.pos && String.Pos.Raw.get c.inputString s.pos == ')') then s
    else s.mkError "the end of the line"

@[combinator_formatter lineBreakHere] def lineBreakHere.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer lineBreakHere] def lineBreakHere.parenthesizer :
    PrettyPrinter.Parenthesizer := pure ()

/-- The end of a name's line or bounded sentence: `Let x, y` ends at its last name at a line break,
at EOF, or at a `setEndPos` boundary. -/
@[run_parser_attribute_hooks] def lineEnds : Parser := lineBreakHere >> pushNone

/-- What may follow a binding's name when another name follows it in the same binding: a comma,
a type, a binder predicate (Lean's extensible `binderPred`, one list for every binding), `and`,
`such that` or `be such that`, or the end of the line/sentence. -/
syntax nameFollower := ", " <|> " : " <|> binderPred <|> &"and" <|> &"such" <|> &"be" <|> lineEnds

/-- A name a binding introduces, never the word `and`. -/
syntax bindingName := notFollowedBy(&"and") ident

/-- The comma between two names of one binding, as `d, n ∈ ℕ`: only where the next name is
followed by what may follow a name, so that `For all n, n + 0 = n` reads `n` once. -/
syntax nameSep := atomic(", " lookahead(bindingName nameFollower))

/-- A binding's type, `: τ`. -/
syntax typeBinding := " : " statementTerm

/-- A binding's predicate, `∈ S`, `≤ d`, read as Lean's binder predicates are. -/
syntax predicateBinding := statementBinderPred

/-- One binding: names, then a type `: τ`, a set `∈ S`, or another binder predicate, or none,
as `d, n ∈ ℕ`, `μ : Fin m → 𝐅`, `ℓ ≤ d`. -/
syntax binding := sepBy1(bindingName, ", ", nameSep) (typeBinding <|> predicateBinding)?

/-- What separates the items of a list: `,`, `, and`, or `and`. -/
syntax listSep := (", " (&"and")?) <|> &"and"

/-- A preamble's bindings, as `d, n ∈ ℕ and ε ∈ ℝ`. -/
syntax bindings := sepBy1(binding, ", ", listSep)

/-- A range's bindings, joined by `and`, as `x ∈ S and y ∈ T`: a comma there ends the range.
(The separator's text is `,`, which only printing uses, so that no splice token `and*` is
declared.) -/
syntax rangeBindings := sepBy1(binding, ", ", &"and")

/-- The bindings of a `rangeBindings` node (`x ∈ S and y ∈ T`). -/
def rangeBindingsList (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``rangeBindings && stx.getNumArgs > 0 then stx[0].getSepArgs else #[]

/-- The names and the type or predicate of a `binding`. -/
def bindingParts (binding : Syntax) : Array Ident × Option Syntax :=
  (binding[0].getSepArgs.map fun name => ⟨name[0]⟩, binding[1].getOptional?)

/-- Whether the predicate is membership or inclusion, `∈ S` or `⊆ S`, and if so which, with
`S`. -/
def boundedBy? (pred : Syntax) : Option (String × Term) :=
  if pred.getNumArgs == 2 && pred[0].isAtom then
    let relation := pred[0].getAtomVal.trimAscii.toString
    if relation == "∈" || relation == "⊆" then some (relation, ⟨pred[1]⟩) else none
  else none


end Arta.Preamble

namespace Arta.Binders

open Lean Parser

/-- A bound's domain used as a type, directly or through `CoeSort`. Collections keep their
membership meaning rather than becoming their coerced subtype. -/
def typeCarrier? (e : Expr) : MetaM (Option Expr) := do
  let type ← Meta.whnfR (← Meta.inferType e)
  if type.isSort then return some e
  let some carrier ← Meta.coerceToSort? e | return none
  let collection ← Meta.withNewMCtxDepth do
    let element ← Meta.mkFreshTypeMVar
    let membership := mkApp2 (← Meta.mkConstWithFreshMVarLevels ``Membership) element type
    return (← Meta.synthInstance? membership).isSome
  return if collection then none else some carrier

/-! ## The general grammar -/

/-- A binding by a noun phrase in scope: `a basis v of V`, `bases v, w of V`, `every basis v of
V`, and after names, `V be a vector space over F`, `v and w be bases of V`. The forms are declared
by `ArtaReader.NounBinders`, which reads the noun phrases of definitions and structures; before that
module, no group is a noun phrase. -/
declare_syntax_cat arta_noun_binder (behavior := both)
@[term_parser high] def artaNounBinderQuot : Parser := Layout.categoryQuot `arta_noun_binder

/-- The determiner of a group after `and`, repeated from the first: `for every v ∈ V and every
a : τ`. A name the text binds is never one of these words. -/
syntax determiner := &"every" <|> &"each" <|> &"all"

/-- A group of names with what they range over (`Arta.Preamble.binding`), after a determiner
if the slot's first has one. -/
syntax nameGroup := (atomic(determiner))? Arta.Preamble.binding

/-- One group of a binding: a noun phrase, or names with a type, a relation, or nothing. -/
syntax group := atomic(arta_noun_binder) <|> nameGroup

/-- The groups of a binding, joined by `and`: a comma ends them. (The separator's text is `,`,
which only printing uses, as `rangeBindings`'s is.) Its formulas end before its sentence ends,
and before `and` or `such that` (`StopSlot.statement`), wherever the slot is in the sentence: an
already active outer layout margin (`c.savedPos?`, e.g., an inline conclusion's margin) is
preserved, and otherwise the position is saved at the binding (`withPositionIfUnset`). -/
syntax groups := withPositionIfUnset(sepBy1(group, ", ", (atomic(", " &"and") <|> &"and")))

/-- What all the names of a binding are said to satisfy together, after them: `such that p`. -/
syntax suchThat := &"such" &"that" Arta.Preamble.sentenceTerm

/-- A binding: its groups, and what they are said to satisfy together. -/
syntax binders := groups (suchThat)?

/-- What separates the groups of a `Let`'s binding: `,`, `, and` or `and`, as a list is written,
but never before `let` or `suppose`, which begin the next part of a standing assumption. -/
syntax letSep := atomic(Arta.Preamble.listSep
  notFollowedBy(&"let" <|> &"Let" <|> &"suppose" <|> &"Suppose"))

/-- The groups of a `Let`'s binding, `letSep` between them, preserving any outer layout margin
already saved in `c.savedPos?` (such as a wrapped `Throughout` command's margin). -/
syntax letGroups := withPositionIfUnset(sepBy1(group, ", ", letSep))

/-- What a `Let`'s names are said to satisfy together, `such that p`, or `be such that p`, `be`
being the copula after `Let x`. -/
syntax letSuchThat := (&"be")? &"such" &"that" Arta.Preamble.sentenceTerm

/-- The binding of a `Let`, the one grammar of a statement's `Let`, a proof's, and `Throughout`'s
(G2): groups, as `d, n ∈ ℕ and ε ∈ ℝ`, `V be a vector space over F`, `x ∈ S, y > 0`, then perhaps
what they satisfy together, `such that p`. -/
syntax letBinders := letGroups (letSuchThat)?

/-! ## Reading a binding -/

/-- What a group says its names range over. -/
inductive Domain where
  /-- Nothing: the type is the slot's, or inferred. -/
  | none
  /-- A type, `x : τ`. -/
  | type (τ : Term)
  /-- A binder predicate, `x ∈ S`, `x > 0`: the predicate's node, its relation and its side. -/
  | pred (pred : Syntax) (relation : String) (side : Term)
  /-- A noun phrase, `a basis v of V`: the constant it means, whether it is plural, and the terms
  of its holes, in order. -/
  | noun (constant : Name) (plural : Bool) (holes : Array Term)
  deriving Inhabited

/-- One group: its names, what they range over, and its syntax. -/
structure Group where
  names : Array Ident
  domain : Domain
  ref : Syntax
  deriving Inhabited

/-- The relation atom of a binder predicate, `∈` in `∈ S`, if the predicate has one. -/
def predRelationAtom? (pred : Syntax) : Option Syntax :=
  if pred.getNumArgs == 2 && pred[0].isAtom then some pred[0] else none

/-- The relation and the side of a binder predicate, `∈ S`. -/
def predParts (pred : Syntax) : String × Term :=
  match predRelationAtom? pred with
  | some rel => (rel.getAtomVal.trimAscii.toString, ⟨pred[1]⟩)
  | none => ("", ⟨pred⟩)

/-- The group of a statement's binding (`Arta.Preamble.binding`). -/
def bindingGroup (binding : Syntax) : Group :=
  let (names, stated?) := Preamble.bindingParts binding
  let domain := match stated? with
    | none => .none
    | some stated =>
      if stated.getKind == ``Preamble.typeBinding then .type ⟨stated[1]⟩
      else
        let (relation, side) := predParts stated[0]
        .pred stated[0] relation side
  { names, domain, ref := binding }

/-- The node kinds of the noun phrase groups `ArtaReader.NounBinders` declares: the noun phrase first,
`a basis v of V`, and names first, `v be a basis of V`. -/
def nounFirstKind : SyntaxNodeKind := `Arta.NounBinders.nounFirst
@[inherit_doc nounFirstKind] def nounBeKind : SyntaxNodeKind := `Arta.NounBinders.nounBe

/-- The constant a noun phrase's node means, whether it is plural, and its holes, from the node
`Arta.Structures.nounPhrase` reads, or the same three children of a noun group: the constant
as the kind of a node whose empty children name the holes, then the number, words and holes. -/
def nounParts (constant number parts : Syntax) : Name × Bool × Array Term :=
  (constant.getKind, number.getKind == `plural, (parts.getArgs.filter (!·.isAtom)).map (⟨·⟩))

/-- The group a noun phrase binding reads. A `nounFirst` node is `determiner constant number
words names rest`; a `nounBe` node is `names be phrase`, its phrase a noun phrase's node. -/
def nounGroup? (stx : Syntax) : Option Group :=
  if stx.getKind == nounFirstKind then
    let (constant, plural, before) := nounParts stx[1] stx[2] stx[3]
    let (_, _, after) := nounParts stx[1] stx[2] stx[5]
    some { names := stx[4].getSepArgs.map (⟨·⟩), domain := .noun constant plural (before ++ after),
           ref := stx }
  else if stx.getKind == nounBeKind then
    let phrase := stx[2]
    let (constant, plural, holes) := nounParts phrase[0] phrase[1] phrase[2]
    some { names := stx[0].getSepArgs.map fun n => ⟨if n.isIdent then n else n[0]⟩,
           domain := .noun constant plural holes, ref := stx }
  else none

/-- The group `stx` is: a `group`, a `nameGroup`, a statement's binding, or a noun group. -/
def groupOf (stx : Syntax) : Group :=
  let stx := if stx.getKind == ``group then stx[0] else stx
  if stx.getKind == ``nameGroup then bindingGroup stx[1]
  else if stx.getKind == ``Preamble.binding then bindingGroup stx
  else (nounGroup? stx).getD { names := #[], domain := .none, ref := stx }

/-- The groups of a `groups` or `letGroups` node, or of a `binders` or `letBinders` node's. -/
def groupsOf (stx : Syntax) : Array Group :=
  let stx := if stx.getKind == ``binders || stx.getKind == ``letBinders ||
      stx.getKind == `Arta.proofLetBinders then stx[0] else stx
  stx[0].getSepArgs.map groupOf

/-- The condition body of a `suchThat` (`such that p`) or `letSuchThat` (`[be] such that p`) node. -/
def suchThatBody? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``suchThat && stx.getNumArgs ≥ 3 then some stx[2]
  else if stx.isOfKind ``letSuchThat && stx.getNumArgs ≥ 4 then some stx[3]
  else none

/-- What a `binders` or `letBinders` node says all its names satisfy together, `such that p`. -/
def suchThat? (stx : Syntax) : Option Term :=
  if stx.getKind == ``binders || stx.getKind == ``letBinders then
    stx[1].getOptional?.bind fun st => (suchThatBody? st).map (⟨·⟩)
  -- A proof's `Let` (`Arta.proofLetBinders`), its condition with what may follow it.
  else if stx.getKind == `Arta.proofLetBinders then
    if stx[1].getNumArgs == 0 then none else some ⟨stx[1][0][3]⟩
  else none

/-- What a name group states of its names, as the node a `Let` read it from: its `typeBinding`
(`: τ`), or its binder predicate's node (`∈ S`, `> 0`); none for a bare name or a noun phrase. -/
def Group.stated? (g : Group) : Option Syntax :=
  match g.domain with
  | .type _ => g.ref[1].getOptional?
  | .pred pred _ _ => some pred
  | _ => none

/-- The text of `stx` on one line, where the source has it. -/
def written? (stx : Syntax) : Option String := do
  let text ← stx.getSubstring? (withLeading := false) (withTrailing := false)
  return " ".intercalate <| (text.toString.split Char.isWhitespace).toList.map (·.toString)
    |>.filter (!·.isEmpty)

/-- How a `Let` binds the name `x` of the group, in the text's words: `x ∈ ℝ`, `f : ℝ → ℝ`, `V be a
vector space over F`, `a basis v of V`, or `x` alone. Of several names, a noun phrase is about no
one. -/
def Group.binds? (g : Group) (x : Ident) : Option String :=
  match g.domain with
  | .none => some x.getId.toString
  | .type _ | .pred .. => do return s!"{x.getId} {← written? (← g.stated?)}"
  | .noun .. => if g.names.size == 1 then written? g.ref else none

/-- What the group says of its name `x`, in the text's words: `x ∈ ℝ`, `x > 0`, `f : ℝ → ℝ`, `V is a
vector space over F`; none where it says nothing. -/
def Group.says? (g : Group) (x : Ident) : Option String :=
  match g.domain with
  | .none => none
  | .type _ | .pred .. => g.binds? x
  | .noun .. =>
    if g.names.size != 1 then none
    else if g.ref.isOfKind nounBeKind then do return s!"{x.getId} is {← written? g.ref[2]}"
    -- `a basis v of V`: its words before the name, then those after it.
    else do
      let before ← written? (mkNullNode (g.ref.getArgs.extract 0 4))
      return s!"{x.getId} is {before}" ++ ((written? g.ref[5]).map (" " ++ ·)).getD ""

/-- The names-list syntax node of a non-noun `Group` (`Preamble.binding`'s `sepBy1(bindingName)`). -/
def Group.namesSyntax? (g : Group) : Option Syntax :=
  if g.ref.isOfKind ``Preamble.binding && g.ref.getNumArgs > 0 then some g.ref[0] else none

/-- The `Arta.Preamble.nameSep` comma separators between names of a non-noun `Group`. -/
def Group.nameSeparators (g : Group) : Array Syntax :=
  match g.namesSyntax? with
  | some ns =>
    let args := ns.getArgs
    (List.range (args.size / 2)).toArray.map fun i => args[2 * i + 1]!
  | none => #[]

/-- Each binder name of a non-noun `Group` paired with its following `nameSep` comma (if any). -/
def Group.nameItems? (g : Group) : Option (Array (Ident × Option Syntax)) := do
  let ns ← g.namesSyntax?
  let args := ns.getArgs
  let n := (args.size + 1) / 2
  if n == 0 then none
  else
    some <| (List.range n).toArray.map fun i =>
      let item := args[2 * i]!
      let ident : Ident := ⟨if item.isIdent then item else item[0]⟩
      let sep? := args[2 * i + 1]?
      (ident, sep?)

/-- The `:` atom syntax of a typed `Group` (`x : τ`). -/
def Group.typeColon? (g : Group) : Option Syntax :=
  match g.domain with
  | .type _ => g.stated?.bind fun tb => if tb.getNumArgs ≥ 2 then some tb[0] else none
  | _ => none

/-- The relation atom syntax and spelling of a predicate `Group` (`x ∈ S`, `x ≤ n`). -/
def Group.predRelation? (g : Group) : Option (Syntax × String) :=
  match g.domain with
  | .pred pred rel _ => (predRelationAtom? pred).map (·, rel)
  | _ => none

/-- Every name a binding binds, in order. -/
def namesOf (groups : Array Group) : Array Ident :=
  groups.flatMap (·.names)

/-- Whether a noun phrase's number agrees with its names: a singular noun phrase binds one name,
a plural one several. -/
def nounNumberError? (g : Group) : Option String :=
  match g.domain with
  | .noun _ plural _ =>
    if plural && g.names.size == 1 then
      some "one name is bound by the singular noun phrase: `a basis v of V`, `v be a basis of V`"
    else if !plural && g.names.size > 1 then
      some "several names are bound by the plural noun phrase: `bases v, w of V`, `v and w be \
        bases of V`"
    else none
  | _ => none

/-- A noun group's holes bound to the argument names its reader retained. -/
def nounArguments (holes : Array Term) (ref : Syntax) : Option (Array Term) := do
  let constant ← if ref.getKind == nounFirstKind then some ref[1]
    else if ref.getKind == nounBeKind then some ref[2][0] else none
  Pattern.namedArguments (constant.getArgs.map Syntax.getKind) holes

/-- The proposition a noun phrase states, preserving its holes' argument names. -/
def nounProposition (constant : Name) (x : Term) (holes : Array Term) (ref : Syntax) : Term :=
  match nounArguments holes ref with
  | some arguments => ⟨Syntax.mkApp (mkCIdentFrom ref constant) (#[x] ++ arguments)⟩
  | none => ⟨Pattern.lostArguments ref "a noun phrase"⟩

/-- What the group says of `x`, a variable already in scope, as a proposition, if anything: `x ∈ S`
(or the binder predicate, `x > 0`), the noun phrase's `v is a basis of V`; nothing for a type or
nothing. The brackets say that `x` is in scope (`Bounds.readPredicateBefore`). -/
def Group.propertyTerm (g : Group) (x : Ident) : Option Term :=
  match g.domain with
  | .none | .type _ => none
  | .pred pred _ _ => some (Unhygienic.run `(satisfies_binder_pred% ($x) $(⟨pred⟩)))
  | .noun constant _ holes => some (nounProposition constant x holes g.ref)

/-- What the group says of its own name `x` (`Group.propertyTerm`), read before `x` is bound
(`Bounds.beforeVariable`). -/
def Group.bound (g : Group) (x : Ident) : Option Term :=
  (g.propertyTerm (Bounds.hiddenIdent x)).map fun p => Bounds.beforeVariable x fun _ => p

/-- The type the group gives its names, if it writes one: `x : τ`. -/
def Group.type? (g : Group) : Option Term :=
  match g.domain with
  | .type τ => some τ
  | _ => none

end Arta.Binders
