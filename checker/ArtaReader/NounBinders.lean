import ArtaReader.Structures

/-!
# Noun-phrase binders

The groups of the binder grammar (`ArtaReader.Binders`) that a noun phrase describes
: a phrase
`x is a N` gives the noun phrase `a N`, and a definition or a structure declares the noun phrases it
gives with their plurals. They bind names in two word orders:

- the noun phrase first, the names after its noun: `a basis v of V`, `every basis v of V`, `bases
  v, w of V`, as "choose a basis v of V such that …" and "for every basis v of V" write them;
- the names first, after `be`: `v be a basis of V`, `v and w be bases of V`, as "let v be a basis
  of V" writes them.

Either binds each name and says of it what the phrase says, `v is a basis of V`
(`Arta.Binders.Group.property`). A singular noun phrase binds one name, a plural one several.

The forms are declared here, after the noun phrases of definitions and structures exist, into the
category `arta_noun_binder` that the binder grammar reads, so that every slot of the grammar
reads them.
-/

namespace Arta.NounBinders

open Lean Parser

/-- A noun phrase as a binder reads it: the constant it means, its words and holes after its
article, where its noun is, and whether it is plural. -/
structure Reading where
  constant : Name
  /-- After the article, for a singular noun phrase: `basis of V`. -/
  parts : Array Pattern.PhrasePart
  noun : Nat
  plural : Bool
  /-- The article a singular noun phrase is written with, `a` or `an`. -/
  article : String := ""
  deriving Inhabited, BEq

/-- The noun phrases in force, as binders read them (`Arta.Structures.nounReadings`): a singular
one after its article, a plural one as it is, each with its noun (`Definitions.nounIndex?`). -/
def readings (env : Environment) (openDecls : List OpenDecl) : Array Reading :=
  (Structures.nounReadings env openDecls).filterMap fun r =>
    if r.plural then do
      let noun ← Definitions.nounIndex? r.parts
      return { constant := r.constant, parts := r.parts, noun, plural := true }
    else do
      let .word article := (← r.parts[0]?) | none
      let parts := r.parts.extract 1 r.parts.size
      let noun ← Definitions.nounIndex? parts
      return { constant := r.constant, parts, noun, plural := false, article }

/-- The words of a noun phrase up to and including its noun, `basis` of `basis of V`. -/
def Reading.before (r : Reading) : Array Pattern.PhrasePart :=
  r.parts.extract 0 (r.noun + 1)

/-- The words and holes of a noun phrase after its noun, `of V` of `basis of V`. -/
def Reading.after (r : Reading) : Array Pattern.PhrasePart :=
  r.parts.extract (r.noun + 1) r.parts.size

/-- The names a noun phrase first binds: one, or, plural, several separated by commas. -/
def namesFn (plural : Bool) : ParserFn :=
  if plural then sepBy1Fn false identFn (symbolFn ",") else
    fun c s => let iniSz := s.stackSize; (identFn c s).mkNode nullKind iniSz

/-- Read one noun phrase binding with the noun phrase first, `r` its reading, after its
determiner, which is on the stack: its words up to its noun, its names, its words and holes after
the noun. The constant's node and the number go before the words; its empty children retain the
hole names, as a phrase's do. -/
def readingFn (r : Reading) : ParserFn := fun c s =>
  let s := s.pushSyntax (Pattern.argumentNode r.constant (Pattern.phraseHoles r.parts))
  let s := s.pushSyntax (.node .none (if r.plural then `plural else `singular) #[])
  let s := Phrases.partsFn r.before c s
  if s.hasError then s else
  let s := namesFn r.plural c s
  if s.hasError then s else
  Phrases.partsFn r.after c s

/-- Read a noun phrase binding with the noun phrase first (`nounFirst`): its determiner, `a`,
`an`, `every` or `each`, for a singular noun phrase, or none, as after a slot's own determiner
(`for every basis v of V`) and for a plural one; then, of the noun phrases in force that its next
words begin, the one read furthest. Two readings as far, of
different constants, are refused as ambiguous. -/
def nounFirstFn : ParserFn := fun c s =>
  let iniSz := s.stackSize
  match Phrases.peekWord c s with
  | none => s.mkError "a noun phrase"
  | some word =>
    let all := readings c.env c.openDecls
    let determined := word == "every" || word == "each"
    let singular := all.filter fun r => !r.plural && (r.article == word || determined)
    -- Without a determiner, as after the slot's own (`for every basis v of V`), or plural.
    let (candidates, afterDeterminer) :=
      if singular.isEmpty then
        (all.filter fun r => r.parts[0]? == some (.word word), s.pushSyntax mkNullNode)
      else
        let read := Phrases.wordFn c s
        (singular, read.popSyntax.pushSyntax (mkNullNode #[read.stxStack.back]))
    if candidates.isEmpty then s.mkError "a noun phrase in scope, as `a basis v of V`" else
    let results := candidates.map fun r => (r, readingFn r c afterDeterminer)
    let read := results.filter (!·.2.hasError)
    let furthest := read.foldl (fun p (_, r) => if r.pos > p then r.pos else p) s.pos
    match (read.filter (·.2.pos == furthest)).toList with
    | [] => (results.foldl (init := none) fun best (_, r) => match best with
        | some b => if r.pos > b.pos then some r else some b
        | none => some r).getD (s.mkError "a noun phrase")
    | (reading, r) :: rest =>
      if rest.any (·.1.constant != reading.constant) then
        s.mkErrorAt s!"a noun phrase that reads one way; this reads as \
          {", ".intercalate ((reading :: rest.map (·.1)).map (toString ·.constant))}" s.pos
      else
        -- The parts, as many as `iniSz` began with, are the `nounFirst` node's (`syntax`).
        let _ := iniSz
        r

/-- A noun phrase binding with the noun phrase first (`nounFirstFn`), read only before its
sentence's period, as a statement's formulas are. -/
def nounFirstParser : Parser where
  fn := Preamble.boundedFn none nounFirstFn
  info := { firstTokens := .tokens ["ident"] }

open PrettyPrinter.Formatter Syntax.MonadTraverser in
/-- Print any node as its atoms, identifiers and terms are. -/
partial def anyFormatter : PrettyPrinter.Formatter := do
  let stx ← getCur
  if stx.isAtom then visitAtom .anonymous
  else if stx.isIdent then identNoAntiquot.formatter
  else visitArgs do
    for _ in [:stx.getNumArgs] do anyFormatter

/-- A noun phrase binding prints as its words, names and holes do. -/
@[combinator_formatter nounFirstParser] def nounFirstParser.formatter :
    PrettyPrinter.Formatter :=
  -- The binding's six parts: its determiner, constant, number, words, names, and rest.
  for _ in [:6] do anyFormatter

/-- A noun phrase binding parenthesizes as a token does. -/
@[combinator_parenthesizer nounFirstParser] def nounFirstParser.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] nounFirstParser

/-- `a basis v of V`, `every basis v of V`, `bases v, w of V`: the names a noun phrase in scope
describes, after its noun. -/
syntax (name := nounFirst) nounFirstParser : arta_noun_binder

/-- `v be a basis of V`, `V be a vector space over F`, `v and w be bases of V`, `F be ℝ or ℂ`:
names, then the noun phrase, or the complement of a phrase `F is ℝ or ℂ`, that describes them
(`Arta.Structures.nounPhrase`). -/
syntax (name := nounBe) sepBy1(Arta.Preamble.bindingName, ", ", Arta.Preamble.listSep)
  &"be" Arta.Structures.nounPhrase : arta_noun_binder

end Arta.NounBinders
