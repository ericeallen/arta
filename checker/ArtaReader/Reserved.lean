import ArtaReader.Layout

/-!
# Reserved words

A word is reserved where Lean code cannot use it as a name. ArtaReader reserves words of two
kinds, and these are all of them.

* **Keywords**: the tokens ArtaReader declares, reserved wherever ArtaReader is imported. They are
  the words of ArtaReader's directives, the commands that address the machine rather than the
  reader, a snake_case command word or a `#` command (`artaKeywords`); no word of a sentence
  or a heading is one, since English prose vocabulary is read by its text (`&"such"`,
  `&"Theorem"`), not lexed as tokens, so that ordinary identifiers stay usable.
* **Stop phrases**: the words that end a formula in one slot of one form, outside brackets, as
  `such that` ends the domain of `Choose x ∈ D such that p` (`StopSlot`). A phrase is reserved
  only there: elsewhere, and inside brackets there, Lean code may use its words.

The words a few forms share with Lean, as `using`, `for`, `in`, and `by`, are Lean's keywords,
reserved by Lean itself (`leanKeywordsUsed`). `arta vocabulary` prints all three lists into
the specification, and the reader tests pins ArtaReader's keywords, so that a word is
never reserved by accident.
-/

namespace Arta

open Lean Parser

/-- A formula slot of a form that ends before the form's next words: its stop phrase. -/
inductive StopSlot where
  /-- The domain of `Define x ∈ τ such that P`, and of the value `For each k, choose x k ∈ S such
  that p`. -/
  | domain
  /-- The supposition of `Suppose p, and call this h`. -/
  | naming
  /-- The function or term operated with in `Applying f to both sides of h` and
  `Adding t to both sides of h`. -/
  | bothSides
  /-- The factor of `Multiplying both sides of h by t on the left`. -/
  | factor
  /-- The divisor of `Dividing both sides of h by t`. -/
  | divisor
  /-- The value of `Taking x = t`. -/
  | value
  /-- The value of a replacement, `x with t`, before the next one, `and y with u`. -/
  | replacement
  /-- The term of `We consider how t was derived`. -/
  | derived
  /-- The term of `We consider how t was computed`. -/
  | computed
  /-- A set, type or supposition of a statement's `Let` and `Suppose`, the range of its `for all`
  and `there exist`, and of every binding (`ArtaReader/Binders.lean`), as the witnesses' of `Choose x ∈
  D such that p`, and of a proof's `Let` and `Suppose`, before the next binding or supposition,
  `and`, or the condition `such that p` (also `be such that p`, after `Let`'s names). -/
  | statement
  /-- The hypothesis of `If p, then q`, before a condition `such that p` or a next group `and …`
  of a binding written as `If x ∈ S such that p, then q` or `If x ∈ S and y > 0, then q`
  (`Arta.ifBinders`). -/
  | hypothesis
  /-- The last item of a segment of `the list a, …, b`, before what is said of the list. The comma
  of a phrase that begins with one is also no comma between segments (`listComma`). -/
  | listItem
  deriving DecidableEq, Repr, Inhabited

namespace StopSlot

/-- Every slot, in the order the specification lists them. -/
def all : List StopSlot :=
  [.domain, .naming, .bothSides, .factor, .divisor, .value, .replacement, .derived,
    .computed, .statement, .hypothesis, .listItem]

theorem mem_all (slot : StopSlot) : slot ∈ all := by cases slot <;> decide

/-- The words that lead from an operation to what it derives without a comma, as
`Taking x = t gives q`. -/
def operationLeads : List (List String) := [["gives"], ["produces"], ["yields"], ["shows", "that"]]

/-- What a sentence writes after a formula and its comma, as `Arta.clauseOpener` lists a claim's
clauses, and `, then`, `, where` and `, for every`. No segment of a list begins with one. -/
def commaClauses : List (List String) :=
  [["and"], ["so"], ["thus"], ["hence"], ["showing"], ["which"], ["taking"], ["since"],
    ["then"], ["where"], ["for"], ["as", "desired"], ["a", "contradiction"], ["contradicting"],
    ["completing", "the", "proof"], ["proving", "that"]]

/-- The phrases that end the slot's formula, each a list of words. -/
def phrases : StopSlot → List (List String)
  | .domain => [["such", "that"]]
  | .naming => [[",", "and", "call", "this"], [",", "and", "call", "it"]]
  | .bothSides => [["to", "both", "sides"]]
  | .factor => ["on", "the"] :: operationLeads
  | .divisor => operationLeads
  | .value => operationLeads
  | .replacement => [["and"]]
  | .derived => [["was", "derived"]]
  | .computed => [["was", "computed"]]
  | .statement => [["and"], ["such", "that"], ["be", "such", "that"]]
  | .hypothesis => [["such", "that"], ["and"]]
  | .listItem => [["is"], ["are"], ["has"]] ++ commaClauses.map ("," :: ·)

/-- Whether the slot's form may write its stop phrase more than once, as replacements are
joined by `and`. -/
def recurs : StopSlot → Bool
  | .replacement | .statement | .listItem => true
  | _ => false

/-- A stop phrase, as text. -/
def phraseText (words : List String) : String := " ".intercalate words

/-- The slot, as the specification names it. -/
def description : StopSlot → String
  | .domain => "the domain of `Define x ∈ τ such that P` and of the value of `For each k, choose \
      x k ∈ S such that p`"
  | .naming => "the supposition of `Suppose p, and call this h`, and of `First suppose`, \
      `Conversely, suppose`, and `Suppose for a contradiction that`; the claim of `We claim that p, \
      and call this h`"
  | .bothSides => "the term of `Applying f to both sides of h` and `Adding t to both sides of h`"
  | .factor => "the factor of `Multiplying both sides of h by t on the left`"
  | .divisor => "the divisor of `Dividing both sides of h by t`"
  | .value => "the value of `Taking x = t`"
  | .replacement => "the value of a replacement, `Replacing x with t and y with u in h`"
  | .derived => "the term of `We consider how t was derived`"
  | .computed => "the term of `We consider how t was computed`"
  | .hypothesis => "the hypothesis of `If p, then q`, before the condition or the next group of a \
      binding written `If x ∈ S such that p, then q` or `If x ∈ S and y > 0, then q`"
  | .statement => "a set, type or supposition of a statement's `Let` and `Suppose`, the range of \
      its `for all` and `there exist`, of a proof's `Let` and `Suppose`, and the set or type of every \
      binding, as of `Choose x ∈ D \
      such that p` and `There exist x ∈ D such that p`"
  | .listItem => "the last item of a segment of `the list a, …, b`; a phrase with a comma also ends \
      the list there, so that no further segment is read"

end StopSlot

/-- The position of the first token, from `start` to `stop`, outside every bracket opened
after `start`, at which one of `phrases` begins, and that phrase, by Lean's own lexer, so that
no comment or string is read as one. -/
partial def phraseStart? (c : ParserContext) (s : ParserState) (start stop : String.Pos.Raw)
    (phrases : List (List String)) : Option (String.Pos.Raw × List String) :=
  go (whitespace c (s.setPos start)) 0 100000
where
  /-- Whether `words` are the tokens from `s.pos` on. -/
  beginsHere (s : ParserState) : List String → Bool
    | [] => true
    | word :: rest =>
      let read := tokenFn [] c s
      !read.hasError && read.pos ≤ stop && Layout.tokenText read.stxStack.back == word &&
        beginsHere read.popSyntax rest
  /-- From the token at `s.pos`, inside `depth` brackets, at most `fuel` tokens more. -/
  go (s : ParserState) (depth : Int) : Nat → Option (String.Pos.Raw × List String)
    | 0 => none
    | fuel + 1 =>
      if s.hasError || s.pos ≥ stop || c.atEnd s.pos then none else
      match (if depth == 0 then phrases.find? (beginsHere s) else none) with
      | some words => some (s.pos, words)
      | none =>
        let read := tokenFn [] c s
        if read.hasError then none else
        let text := Layout.tokenText read.stxStack.back
        let depth := if !text.isEmpty && "([{⟨⦃⟪⌊⌈".contains text.back then depth + 1
          else if !text.isEmpty && ")]}⟩⦄⟫⌋⌉".contains text.front then depth - 1 else depth
        go read.popSyntax depth fuel

/-- A whole Lean term in `slot`, which ends before the slot's stop phrase outside brackets,
so that it needs no brackets of its own: `Choose a ∈ Fin m → F such that p`. A term that
contains the phrase outside brackets must bracket it, and the parser says so where it can
tell: where the phrase begins the slot, which leaves it empty, and where the phrase occurs
again later on its line, which in a form that writes it once means that the first cut a term
short. -/
def termBefore (slot : StopSlot) : Parser :=
  { termParser with
    fn := fun c s =>
      let start := (whitespace c s).pos
      match phraseStart? c s start c.endPos slot.phrases with
      | none => termParser.fn c s
      | some (stop, words) =>
        if stop == start then
          s.mkErrorAt s!"a term before `{StopSlot.phraseText words}`, which ends \
            {slot.description} outside brackets; a term with these words is bracketed, `(…)`" start
        else
          -- Again on the same line: a later line may be a block of the sentence's own, as
          -- the construction of `Define x ∈ τ such that P`, whose sentences may say it too.
          let again := phraseStart? c s (Layout.afterWords c s stop words.length)
            (Layout.lineEnd c stop) [words]
          match again with
          | some (again, _) =>
            if slot.recurs then termAt c s stop
            else s.mkUnexpectedErrorAt s!"`{StopSlot.phraseText words}` ends {slot.description} \
              at its first occurrence outside brackets, and occurs again here; bracket the term \
              that contains these words" again
          | none => termAt c s stop }
where
  /-- The term from `s`, read only as far as `stop`. -/
  termAt (c : ParserContext) (s : ParserState) (stop : String.Pos.Raw) : ParserState :=
    if h : stop ≤ c.inputString.rawEndPos then termParser.fn (c.setEndPos stop h) s
    else termParser.fn c s

/-- `termBefore slot` prints as a term does. -/
@[combinator_formatter termBefore] def termBefore.formatter (_ : StopSlot) :
    PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `term

/-- `termBefore slot` parenthesizes as a term does. -/
@[combinator_parenthesizer termBefore] def termBefore.parenthesizer (_ : StopSlot) :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `term 0

/-- The domain of `Define x ∈ τ such that P`, a whole term before `such that`. -/
@[run_parser_attribute_hooks] def domainTerm : Parser := termBefore .domain

/-- The supposition of `Suppose p, and call this h`, a whole term before `, and call this`. -/
@[run_parser_attribute_hooks] def namedTerm : Parser := termBefore .naming

/-- The term of `Applying f to both sides`, a whole term before `to both sides`. -/
@[run_parser_attribute_hooks] def bothSidesTerm : Parser := termBefore .bothSides

/-- The factor of `Multiplying both sides of h by t`, a whole term before `on the` or what it
gives. -/
@[run_parser_attribute_hooks] def factorTerm : Parser := termBefore .factor

/-- The divisor of `Dividing both sides of h by t`, a whole term before what it gives. -/
@[run_parser_attribute_hooks] def divisorTerm : Parser := termBefore .divisor

/-- The value of `Taking x = t`, a whole term before what it gives. -/
@[run_parser_attribute_hooks] def valueTerm : Parser := termBefore .value

/-- The value of a replacement, a whole term before `and`. -/
@[run_parser_attribute_hooks] def replacementTerm : Parser := termBefore .replacement

/-- The term of `We consider how t was derived`, a whole term before `was derived`. -/
@[run_parser_attribute_hooks] def derivedTerm : Parser := termBefore .derived

/-- The term of `We consider how t was computed`, a whole term before `was computed`. -/
@[run_parser_attribute_hooks] def computedTerm : Parser := termBefore .computed

/-- The last item of a segment of `the list a, …, b`, a whole term before what is said of the list:
`the list u, T u, …, (T ^ (m - 1)) u is linearly independent`. -/
@[run_parser_attribute_hooks] def listItemTerm : Parser := termBefore .listItem

/-- Fails, reading nothing, where one of `slot`'s phrases begins. -/
def notBeforePhrase (slot : StopSlot) : Parser where
  fn := fun c s =>
    if slot.phrases.any (phraseStart?.beginsHere c c.endPos s) then
      s.mkError s!"no phrase that ends {slot.description}"
    else s
  info := epsilonInfo

/-- `notBeforePhrase slot` prints nothing. -/
@[combinator_formatter notBeforePhrase] def notBeforePhrase.formatter (_ : StopSlot) :
    PrettyPrinter.Formatter := pure ()

/-- `notBeforePhrase slot` parenthesizes nothing. -/
@[combinator_parenthesizer notBeforePhrase] def notBeforePhrase.parenthesizer (_ : StopSlot) :
    PrettyPrinter.Parenthesizer := pure ()

/-- The comma between two segments of a list. A comma that begins a sentence's next clause, as
`, and call this h`, is not one, and the list ends before it. -/
@[run_parser_attribute_hooks] def listComma : Parser := notBeforePhrase .listItem >> symbol ", "

/-- Whether a token is a word, which a name could be, rather than a symbol, a quotation, or
the hole `_`: it has a letter, and begins with one, `_`, or `#`. -/
def wordLike (token : String) : Bool :=
  let token := token.trimAscii.toString
  let c := token.front
  token.any Char.isAlpha && (c.isAlpha || c == '_' || c == '#')

/-- The words that modules declare as tokens: those ArtaReader's modules declare, and those the
others declare or Lean's builtin parsers do (`builtin`, Lean's own tokens, which no module's
entries record). A ArtaReader parser that inlines one of Lean's declares its tokens again: the
headings of `ArtaReader.Theorems` inline `Term.whereDecls`, and with it the `finally` of Lean's
`where … finally`, which is Lean's word, not ArtaReader's. -/
def declaredWords (env : Environment) (builtin : TokenTable) : NameSet × NameSet := Id.run do
  let mut own : NameSet := {}
  let mut others : NameSet := {}
  for (module, idx) in env.header.moduleNames.zipIdx do
    for entry in PersistentEnvExtension.getModuleEntries parserExtension.ext env idx do
      let token ← match entry with
        | .global (.token token) | .scoped _ (.token token) => pure token
        | _ => continue
      let token := token.trimAscii.toString
      unless wordLike token do continue
      let arta := (`ArtaReader).isPrefixOf module
      if arta then own := own.insert (.mkSimple token)
      if !arta || (builtin.find? token).isSome then others := others.insert (.mkSimple token)
  return (own, others)

/-- ArtaReader's keywords: the words its modules declare as tokens that neither Lean nor a module it
imports declares. -/
def artaKeywords (env : Environment) : BaseIO (List String) := do
  let (own, others) := declaredWords env (← builtinTokenTable.get)
  return (own.toList.filter (!others.contains ·)).map toString |>.mergeSort

/-- Lean's keywords that ArtaReader's forms use, as `using`. -/
def leanKeywordsUsed (env : Environment) : BaseIO (List String) := do
  let (own, others) := declaredWords env (← builtinTokenTable.get)
  return (own.toList.filter others.contains).map toString |>.mergeSort

end Arta
