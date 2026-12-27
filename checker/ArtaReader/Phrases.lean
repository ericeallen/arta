import ArtaReader.PhraseTable
import ArtaReader.Clashes

/-!
# Phrases

A phrase is words with holes, its subject first: `T is injective`, `v is a basis of V over 𝐅`.
It is declared, never guessed: a constant's phrase is declared from a
pattern whose holes name the constant's arguments, including implicit arguments. The explicit
arguments occur in their order, the subject first,

```
attribute [phrase "f is injective"] Function.Injective
```

and `T is injective` then means `Function.Injective T`, wherever a proposition may stand in a
formula. An `is` / `are` phrase also reads
`is not` / `are not`, meaning `Not` applied to that same application. Singular verbs ending in `s` derive `does not` plus their base form;
base/plural verbs derive `do not`. Negative overrides are deferred. A definition's left
side declares its phrase through the same `declare`.

**One reader for every phrase.** A single trailing term parser (`phrase`) reads every phrase,
against the table of the phrases in scope (`phraseExtension`); no syntax is generated per phrase.
It reads after a subject at maximal precedence, a name, a parenthesized term or notation with
delimiters, and reads the words itself, so that a hyphenated word (`finite-dimensional`) and a
word Lean reserves (`at`, `from`) read as written. Of the phrases whose words follow, the one read
furthest is the phrase; two read equally far are an ambiguity, reported. The phrase is one node,
of the kind `phrase` whatever the phrase: its subject, a node whose kind is the constant it
means and whose empty children name the holes, a marker, and its words and holes. It expands to
the constant applied to the subject and holes by argument name.

**Scope.** A phrase declared `scoped` is read where its namespace is open, as Lean reads scoped
notation: inside the namespace, after `open N`, and in what an `open N in` governs. The parser
reads the namespaces open from its own context, which `open N in` sets, rather than from the
environment, whose scoped state Lean activates for notation alone there. `open N hiding c`
hides the phrases of `N`'s constant `c`, as it hides the name: the same import mechanism as for
names. A phrase is renamed by hiding it and declaring another for the same constant.

**Placement.** A phrase is a proposition with a relation's precedence, 50, as `=` and `∈` have:
`∧`, `∨`, `→`, `↔` and `¬` take it as an operand, as do quantifiers, conditions, set-builder
bodies and parentheses. Read anywhere tighter, as the operand of `∘` in `g ∘ f is injective`, it
is read all the same, so that the error can say what happened, and its expansion is an error
suggesting parentheses on the subject: `(g ∘ f) is injective`.
-/

namespace Arta.Phrases

open Lean Parser Elab

/-- Whether `c` may be part of a word: a letter, or a hyphen inside a word. -/
def isWordChar (c : Char) : Bool :=
  Pattern.isLetter c || c == '-'

/-- Read a word at `s.pos`, letters perhaps joined by hyphens, as an atom with its whitespace, as
written: Lean's tokenizer would read `finite-dimensional` as three tokens, and `at` as a
keyword. -/
def wordFn : ParserFn :=
  rawFn (takeWhile1Fn isWordChar "a word") (trailingWs := true)

/-- The word at `s.pos`, read without leaving a trace in `s`; none if there is none. -/
def peekWord (c : ParserContext) (s : ParserState) : Option String :=
  let read := wordFn c s
  if read.hasError then none else some read.stxStack.back.getAtomVal

/-- The precedence of a phrase: a relation's, as `=` and `∈` have. -/
def precedence : Nat := 50

/-- The kind of the marker the reader leaves in a phrase read where a term binds tighter than a
phrase, which its expansion reports. -/
def misplacedKind : SyntaxNodeKind := `Arta.Phrases.misplaced

/-- Mark a negated phrase without adding a token that was not written. -/
def negatedKind : SyntaxNodeKind := `Arta.Phrases.negated

/-- A negated phrase read where its subject needs parentheses. -/
def negatedMisplacedKind : SyntaxNodeKind := `Arta.Phrases.negatedMisplaced

/-- A successful but ambiguous reading: expansion must reject it, without parser fallback. -/
def ambiguousKind : SyntaxNodeKind := `Arta.Phrases.ambiguous

/-- The diagnostic of an ambiguous reading, also checked by consumers that elaborate a phrase
without expanding its ordinary macro. A malformed ambiguity marker must still be refused. -/
def ambiguityMessage? (marker : Syntax) : Option String :=
  if marker.isOfKind ambiguousKind then
    match marker[0].getKind with
    | .str .anonymous message => some message
    | _ => some "an ambiguous phrase cannot be elaborated"
  else none

/-- Whether a phrase marker records a negative reading. -/
def isNegated (marker : Syntax) : Bool :=
  marker.isOfKind negatedKind || marker.isOfKind negatedMisplacedKind

/-- Whether a phrase marker records a misplaced reading. -/
def isMisplaced (marker : Syntax) : Bool :=
  marker.isOfKind misplacedKind || marker.isOfKind negatedMisplacedKind

/-- Read `parts`, a phrase's words and holes, into a node of its own: each word as written, each
hole a term at maximal precedence, so that it is a name, a parenthesized term or notation with
delimiters, as the subject is. -/
def partsFn (parts : Array Pattern.PhrasePart) : ParserFn := fun c s => Id.run do
  let iniSz := s.stackSize
  let mut s := s
  for part in parts do
    match part with
    | .word w =>
      let start := s.pos
      s := wordFn c s
      if s.hasError then return s
      if s.stxStack.back.getAtomVal != w then
        return s.mkErrorAt s!"'{w}'" start
    | .hole _ =>
      s := (categoryParser `term maxPrec).fn c s
      if s.hasError then return s
      -- A hole is atomic. An unparenthesized phrase, even an ambiguous one,
      -- cannot compete with a valid, longer literal reading.
      if s.stxStack.back.isOfKind `Arta.Phrases.phrase then
        return s.mkError "a phrase hole that is a name or a parenthesized term"
  return s.mkNode nullKind iniSz

/-- Read the rest of a phrase after its subject, which is on the stack (see the module's
description): the phrases in force whose first word comes next are each read, and the one read
furthest is the phrase. The node gets the constant it means, and, read where a term binds tighter
than a phrase, a marker of the kind `misplacedKind`. -/
def phraseBodyFn : ParserFn := fun c s =>
  match peekWord c s with
  | none => s.mkError "a phrase"
  | some word =>
    if !(firstWordExtension.getState c.env).contains word then s.mkError "a phrase" else
    -- Only the phrases whose second word, if they have one, comes next are read.
    let afterFirst := wordFn c s
    let second := if afterFirst.hasError then none else peekWord c afterFirst
    let phrases := (readingsInForce c.env c.openDecls word) |>.filter fun phrase =>
      match (phrase.parts[1]? : Option Pattern.PhrasePart) with
      | some (.word w) => second == some w
      | _ => true
    if phrases.isEmpty then s.mkError "a phrase" else
    let readings := phrases.map fun phrase => (phrase, partsFn phrase.parts c s)
    let read := readings.filter (!·.2.hasError)
    let furthest := read.foldl (fun p (_, r) => if r.pos > p then r.pos else p) s.pos
    match (read.filter (·.2.pos == furthest)).toList with
    | [] =>
      -- The failure that got furthest says most.
      (readings.foldl (init := none) fun best (_, r) => match best with
        | some b => if r.pos > b.pos then some r else some b
        | none => some r).getD (s.mkError "a phrase")
    | [(phrase, r)] =>
      -- The constant and the marker have no place in the text, so their metadata uses nodes,
      -- not tokens without a source position, which the certified
      -- check refuses (`Certify.positionless`). They go before the parts, so that the node ends
      -- with the text's last token, whose whitespace Lean's layout checks read
      -- (`checkLinebreakBefore`, between tactics).
      let marker :=
        if phrase.negated then
          if c.prec > precedence then negatedMisplacedKind else negatedKind
        else if c.prec > precedence then misplacedKind else nullKind
      let parts := r.stxStack.back
      let holes := #[phrase.subject] ++ Pattern.phraseHoles phrase.parts
      -- Empty nodes retain the argument names without inventing source tokens. The macro
      -- must bind a written implicit argument by name, rather than infer and ignore it.
      ((r.popSyntax.pushSyntax (Pattern.argumentNode phrase.constant holes)).pushSyntax
        (.node .none marker #[])).pushSyntax parts
    | (phrase, r) :: others =>
      -- Commit to the successful read, so Lean cannot hide this error by falling back to
      -- ordinary application of identifiers. The marker's empty child carries the diagnostic
      -- in its kind, without adding a token or assigning any of the competing meanings.
      let ambiguous := (phrase, r) :: others
      let message := s!"a phrase that reads one way; this reads as \
        {", ".intercalate (ambiguous.map fun (p, _) => s!"{if p.negated then "Not " else ""}{p.constant} ({p.text})")}. \
        Hide all but one: open … hiding"
      let marker := Syntax.node .none ambiguousKind #[.node .none (.mkSimple message) #[]]
      let parts := r.stxStack.back
      -- The constant node has the shape every phrase node has (`Pattern.argumentNode`), so a
      -- consumer reading its argument names meets the ambiguity, not a missing argument.
      let holes := #[phrase.subject] ++ Pattern.phraseHoles phrase.parts
      ((r.popSyntax.pushSyntax (Pattern.argumentNode phrase.constant holes)).pushSyntax
        marker).pushSyntax parts

/-- The rest of a phrase after its subject (`phraseBodyFn`): a word comes first. -/
def phraseBody : Parser where
  fn := phraseBodyFn
  -- `do` is already a Lean keyword; plural negatives need an explicit dispatch entry.
  info := { firstTokens := .tokens ["ident", "do"] }

/-- A phrase, after its subject (see the module's description). It has no precedence of its
own to check: read where a term binds tighter, it is marked as misplaced (`phraseBodyFn`). -/
def phrase : TrailingParser :=
  let parser := checkLhsPrec maxPrec >> trailingNodeAux `Arta.Phrases.phrase phraseBody >>
    setLhsPrec precedence
  { parser with fn := fun c s =>
      let result := parser.fn c s
      if result.hasError then result else
      -- Lean's application parser can read `for` or `do` as an argument and consume
      -- an entire logical continuation before it fails or succeeds. Compare complete
      -- expressions by running the same continuation the enclosing Pratt parser would
      -- run after this phrase; preserve its syntax and final precedence.
      match getCategory (parserExtension.getState c.env).categories `term with
      | some category => trailingLoop category.tables c result
      | none => result.mkError "the term parser category" }

open PrettyPrinter.Formatter Syntax.MonadTraverser in
/-- A phrase's words print as written, and its holes as terms; its constant and marker, which
the reader adds, do not print. -/
@[combinator_formatter phraseBody] def phraseBody.formatter : PrettyPrinter.Formatter := do
  let parts ← getCur
  visitArgs do
    for part in parts.getArgs.reverse do
      if part.isAtom then visitAtom .anonymous
      else categoryParser.formatter `term
      pushLine
  goLeft
  goLeft

open PrettyPrinter.Parenthesizer Syntax.MonadTraverser in
/-- A phrase's holes parenthesize as terms at maximal precedence. -/
@[combinator_parenthesizer phraseBody]
def phraseBody.parenthesizer : PrettyPrinter.Parenthesizer := do
  let parts ← getCur
  visitArgs do
    for part in parts.getArgs.reverse do
      if part.isAtom then visitToken
      else categoryParser.parenthesizer `term maxPrec
  goLeft
  goLeft

/-- A phrase prints as a trailing node of its precedence. -/
@[combinator_formatter phrase] def phrase.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.trailingNode.formatter `Arta.Phrases.phrase precedence maxPrec
    phraseBody.formatter

/-- A phrase parenthesizes as a trailing node of its precedence, its subject at maximal
precedence. -/
@[combinator_parenthesizer phrase] def phrase.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.trailingNode.parenthesizer `Arta.Phrases.phrase precedence maxPrec
    phraseBody.parenthesizer

attribute [term_parser high] phrase
attribute [formatter Arta.Phrases.phrase] phrase.formatter
attribute [parenthesizer Arta.Phrases.phrase] phrase.parenthesizer

/-- The subject and non-atom hole terms of an `Arta.Phrases.phrase` node. -/
def phraseTerms (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``phrase && stx.getNumArgs ≥ 4 then
    #[stx[0]] ++ stx[3].getArgs.filter (!·.isAtom)
  else #[]

/-- A phrase means its constant applied to its subject and holes by name. Read where a term
binds tighter than a phrase, it is an error suggesting parentheses on the subject. -/
@[macro phrase] def expandPhrase : Macro := fun stx => do
  let subject := stx[0]
  let parts := stx[3].getArgs
  let text (s : Syntax) : String := (s.reprint.getD "").trimAscii.toString
  if let some message := ambiguityMessage? stx[2] then
    Macro.throwErrorAt stx message
  if isMisplaced stx[2] then
    let subjectText := text subject
    let rest := " ".intercalate (parts.toList.map text)
    Macro.throwErrorAt stx s!"a phrase stands where a proposition does, and here `{subjectText} \
      {rest}` is read inside notation that binds its subject `{subjectText}` more tightly than \
      a phrase. If the subject is more than `{subjectText}`, parenthesize it: \
      `(… {subjectText}) {rest}`"
  let values := (phraseTerms stx).map (⟨·⟩)
  let some arguments := Pattern.namedArguments (stx[1].getArgs.map Syntax.getKind) values
    | Macro.throwErrorAt stx "a phrase must bind every written hole to its argument"
  -- A negative reading binds its holes by name too, then negates.
  let application := Syntax.mkApp (mkCIdentFrom stx stx[1].getKind) arguments
  return if isNegated stx[2] then Syntax.mkApp (mkCIdentFrom stx ``Not) #[⟨application⟩]
    else application

/-- Declare `pattern` the phrase of `constant`, with the scope `kind` (see the module's
description). Identifiers naming any of the constant's arguments are holes. Its explicit
arguments occur each once, in their order, its subject the first; an implicit argument may be
written once, anywhere after the subject. Its first word is no word Lean reserves, which Lean's grammar
reads after a term, and no word a sentence of ArtaReader's places right after a formula. -/
def declare (constant : Name) (pattern : String) (kind : AttributeKind)
    (negated : Bool := false) : AttrM Unit := do
  if negated then
    throwError "`phrase_not` overrides are not available in this release; the automatic negative \
      of the positive phrase is used, and an author who needs another wording writes `¬ (…)`"
  let allArguments ← (Pattern.constantArguments constant).run'
  let arguments := allArguments.filterMap fun (name, explicit) =>
    if explicit then some name else none
  let shape ← (Pattern.classify pattern (allArguments.toList.map (·.1))).run'.run'
  let .phrase subject parts := shape
    | throwError "the pattern {pattern} is not a phrase, a subject followed by words and holes \
        ({repr shape})"
  (Pattern.checkFixedArguments constant parts).run'
  (Pattern.checkArgumentWords constant s!"phrase {pattern}" (some subject) parts).run'
  let holes := subject :: parts.toList.filterMap fun | .hole name => some name | .word _ => none
  unless holes.filter arguments.contains == arguments.toList &&
      holes.head? == arguments[0]? do
    let names (xs : List Name) : String := ", ".intercalate (xs.map toString)
    throwError "a phrase's holes are its constant's explicit arguments, each once, in order, the \
      subject first: {constant} takes {names arguments.toList}, and {pattern} has {names holes}"
  unless holes.eraseDups == holes && holes.all (fun name =>
      (allArguments.filter (·.1 == name)).size == 1) do
    throwError "a phrase must name each written argument unambiguously, once: {pattern}"
  let phrase : Phrase := { constant, subject, parts, negated }
  let word := phrase.firstWord
  if ((getTokenTable (← getEnv)).find? word |>.isSome) then
    throwError "a phrase cannot begin with `{word}`, which Lean reserves: Lean's own grammar \
      reads a reserved word after a term (`rw … at h`, `show p from h`, `for x in xs`), so a \
      phrase beginning with one would change how Lean reads those"
  if (← followingWords (← getEnv)).contains word then
    throwError "a phrase cannot begin with `{word}`, which a sentence of ArtaReader's places right \
      after a formula, so that the formula would read the phrase"
  phraseExtension.add phrase kind
  modifyEnv (addFirstWords · phrase)

/-- `@[phrase "T is injective"]` declares the constant's phrase (`Arta.Phrases.declare`),
global, `scoped` to the namespace, or `local`. -/
syntax (name := Attr.phrase) "phrase " str : attr

initialize registerBuiltinAttribute {
  name := `phrase
  descr := "declares a phrase, words with holes, that means the constant"
  add := fun constant stx kind => do
    let some pattern := stx[1].isStrLit? | throwUnsupportedSyntax
    declare constant pattern kind
}

/-- Retained to give a declaration-time diagnostic for deferred negative overrides. -/
syntax (name := Attr.phrase_not) "phrase_not " str : attr

initialize registerBuiltinAttribute {
  name := `phrase_not
  descr := "refuses negative overrides, which are deferred beyond this release"
  add := fun constant stx kind => do
    let some pattern := stx[1].isStrLit? | throwUnsupportedSyntax
    declare constant pattern kind (negated := true)
}

end Arta.Phrases
