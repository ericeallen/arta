import ArtaReader.Definitions
import ArtaReader.LineStart
import ArtaReader.Relativize
import ArtaReader.InheritedStructures

/-!
# Structures

A structure is defined by a definition whose defining sentence names a carrier, its data and its
axioms:

    Definition 1.20 VectorSpace (vector space)
      Let F be a field.
      A vector space over F is a set V together with
        an addition, written u + v ∈ V, for u, v ∈ V, and
        a scalar multiplication, written a • v ∈ V, for a ∈ F and v ∈ V,
      such that
        (commutativity) for all u, v ∈ V, u + v = v + u;
        …
        (additive identity) there is an element 0 ∈ V such that ∀ v : V, v + 0 = v;
        ….

**One production for every piece of data**, `<label>, written <pattern> [∈ <set or type>] [, for
<binders>]`. The pattern is read by `Pattern.classify`, its holes the `for` binders:
- notation Lean already owns (`u + v`, `a • v`, `x ≤ y`, `0`) makes the structure extend the
  class that supplies it, found from Lean's own instances: `u + v` is `HAdd V V V`, which Lean's
  `instHAdd` builds from `Add V`, so the structure extends `Add V` (`extendedClass`);
- other notation (`⟪u, v⟫`, `B(u, v)`, an infix `u ⊕ v`) makes a field, named from the label,
  with notation for it, scoped to the namespace;
- a name applied to holes (`d x y`) makes a field of that name.

`∈ T` gives the field's values; without it the field is a relation. The type always comes from
the holes' ranges and the result set, never from the label.

**Axioms** are a labelled list, B6's (`Definitions.labelledList`). Each becomes a field named
from its label, spaces replaced by underscores (`(scalar associativity)` is
`scalar_associativity`). An axiom `there is an element 0 ∈ V such that p` whose symbol is notation,
or a name a later axiom uses, makes the symbol data (decision 1) and `p` the axiom.

**A structure is a class** (decision 2), its carrier first and then the noun phrase's holes, in
the order the noun phrase writes them: "V is a vector space over F" is `VectorSpace V F`. It
declares that phrase (`Phrases.declare`), and the noun phrase "a vector space over F" with its
plural (`Definitions.nounExtension`), so that `Let V be a vector space over F` and `Let V and W be
vector spaces over F` bind it (a noun group of `Let`'s binding, `Arta.NounBinders.nounBe`).

**Extension**: "is a vector space V over F together with …" extends the structure that noun phrase
names. **Maps**: "A linear map from V to W is a function T : V → W such that …" is a structure
whose one data field is the function, applied as one (`CoeFun`); its noun phrase binds `Let T be
a linear map from V to W`.

**`with`** (`withPhrase`): "U, with the additive identity, addition and scalar multiplication of
V, is a vector space over F" states that the named operations make the subject a vector space. For
`U` a set in `V`, it is the relativization of `V`'s structure to `U`: closure, and the axioms
restricted (`Relativize`). For a type `T`, it is the axioms for `T`'s operations, or for operations
the clause defines, `the addition u + v = …`. As the conclusion of a theorem it is an **instance
theorem** (decision 3): the theorem `name.axioms` states the proposition, with the theorem's
proof, and the instance `name` is built from projections of that proof. A clause that
renames an operation, `the addition u ⊕ v = …`, puts the structure on a type synonym, the heading's
name, as Mathlib's `OrderDual` is; a clause whose operation already exists on the type and does
not agree with it definitionally is refused (decision 5).

**Scope.** Notation, phrases, nouns and instances are scoped to the namespace where there is one,
so the import mechanism controls them: `open N hiding VectorSpace` hides the phrase; a field's
notation names the field by its name relative to the namespace, so `open N hiding
InnerSpace.form` hides it; renaming is hiding and a new phrase.
-/

namespace Arta.Structures

open Lean Parser Elab Command Meta

/-- Print the declaration a structure's definition generates. -/
register_option arta.structures.trace : Bool := {
  defValue := false
  descr := "print the declaration each structure's definition generates" }

/-! ## The registry of structures -/

/-- An operation of a structure: data it carries, named by a label. -/
structure Operation where
  /-- The label without its article: `addition`, `scalar multiplication`. -/
  label : String
  /-- The data fields that supply it, as `getStructureFieldsFlattened` names them. -/
  leaves : Array Name
  /-- The pattern the text writes it with, `u + v`, and the pattern's holes. -/
  pattern : String
  holes : Array Name
  deriving Inhabited, Repr

/-- What ArtaReader records of a structure it declared. -/
structure Info where
  name : Name
  operations : Array Operation
  /-- Original axiom labels, including inherited ones; field spelling need not preserve them. -/
  axiomLabels : Array (Name × List String) := #[]
  /-- The noun phrase, `vector space over F`, for messages. -/
  noun : String
  /-- Whether it is a map, whose one datum is its function. -/
  isMap : Bool := false
  deriving Inhabited, Repr

/-- The structures ArtaReader declared. -/
initialize structureExtension :
    SimplePersistentEnvExtension Info (Std.HashMap Name Info) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun map info => map.insert info.name info
    addImportedFn := fun entries =>
      entries.foldl (fun map infos => infos.foldl (fun map info => map.insert info.name info) map)
        {} }

/-- What ArtaReader recorded of the structure `name`, if it declared it. -/
def infoOf? (env : Environment) (name : Name) : Option Info :=
  (structureExtension.getState env).get? name

/-! ## Suppositions an instance needs -/

/-- A supposition of an instance theorem, made findable by instance search: an instance that
needs `p` takes `[Holds p]`. -/
class Holds (p : Prop) : Prop where
  out : p

/-! ## Noun phrases in a preamble: `Let V be a vector space over F`

A noun phrase is read against the noun phrases in scope: a phrase `x is a N` gives `a N`
, and the noun registry (`Definitions.nounsIn`) gives
the noun phrases of definitions and structures with their plurals. `Let V be a vector space over F`
binds `V` and supposes `V is a vector space over F`, an instance since a structure is a class; `Let
T be a linear map from V to W` binds `T` of the map structure's type. -/

/-- A noun phrase that can be read: the constant it means, its words and holes, and whether it is
plural. -/
structure NounReading where
  constant : Name
  parts : Array Pattern.PhrasePart
  plural : Bool
  deriving Inhabited, BEq

/-- The noun phrases in force in `env`, with the open declarations `openDecls`. -/
def nounReadings (env : Environment) (openDecls : List OpenDecl) : Array NounReading := Id.run do
  let mut out : Array NounReading := #[]
  for p in Phrases.inForce env openDecls "is" do
    if p.negated then continue
    if let some (.word article) := (p.parts[1]? : Option Pattern.PhrasePart) then
      if article == "a" || article == "an" then
        out := out.push ⟨p.constant, p.parts.extract 1 p.parts.size, false⟩
  for n in Definitions.nounsIn env do
    out := out.push ⟨n.constant, #[.word n.article] ++ n.parts, false⟩
    out := out.push ⟨n.constant, n.pluralParts, true⟩
  return out.foldl (init := #[]) fun found r => if found.contains r then found else found.push r

/-- What `be` may take in `Let x be P`: a noun phrase in force
(`nounReadings`), or, article-free, the words and holes after `is` of any phrase `x is P` in force
(`Phrases.complementPhrases`), as `ℝ or ℂ` of `K is ℝ or ℂ` and `linearly ordered` of `α is linearly
ordered`, each singular. One mechanism for every phrase: no complement is written into the
grammar. -/
def beReadings (env : Environment) (openDecls : List OpenDecl) : Array NounReading :=
  let complements := (Phrases.complementPhrases env openDecls).map fun p =>
    ({ constant := p.constant, parts := p.parts.extract 1 p.parts.size, plural := false } :
      NounReading)
  (nounReadings env openDecls ++ complements).foldl (init := #[]) fun found r =>
    if found.contains r then found else found.push r

/-- Read what follows `be` (see the section's description): of the noun phrases and phrase
complements in force whose first word comes next (`beReadings`), the one read furthest. The
constant's node and the number go before the words and holes; its empty children retain the
hole names, as a phrase's do (`Phrases.phraseBodyFn`). -/
def nounPhraseFn : ParserFn := fun c s =>
  match Phrases.peekWord c s with
  | none => s.mkError "a noun phrase"
  | some word =>
    let readings := (beReadings c.env c.openDecls).filter fun r =>
      match (r.parts[0]? : Option Pattern.PhrasePart) with
      | some (.word w) => w == word
      | _ => false
    if readings.isEmpty then
      s.mkError s!"a noun phrase or a phrase in scope, as `a vector space over F` or `ℝ or ℂ`" else
    let results := readings.map fun r => (r, Phrases.partsFn r.parts c s)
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
        let parts := r.stxStack.back
        let number := if reading.plural then `plural else `singular
        let constant := Pattern.argumentNode reading.constant (Pattern.phraseHoles reading.parts)
        ((r.popSyntax.pushSyntax constant).pushSyntax
          (.node .none number #[])).pushSyntax parts

/-- A noun phrase (`nounPhraseFn`), read only up to its sentence's layout boundary. -/
def nounPhrase : Parser where
  fn := nodeFn `Arta.Structures.nounPhrase (Preamble.boundedFn none nounPhraseFn)
  info := { firstTokens := .tokens ["ident"] }

/-- A noun phrase prints as a phrase's words and holes do. -/
@[combinator_formatter nounPhrase] def nounPhrase.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitArgs Phrases.phraseBody.formatter

/-- A noun phrase parenthesizes as a phrase's words and holes do. -/
@[combinator_parenthesizer nounPhrase] def nounPhrase.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitArgs Phrases.phraseBody.parenthesizer

attribute [run_parser_attribute_hooks] nounPhrase

/-! ## The structure's defining sentence -/

/-- The noun phrase a structure's definition defines, `vector space over F`, read as written up to
`is`: its notation does not exist yet. -/
def nounText : Parser :=
  Definitions.textUntil [{ text := "is" }, { text := "(plural" }] false
    "the noun phrase a structure defines"

/-- What the structure is, `set V`, `vector space V over F` or `function T : V → W`, read as
written up to its data or axioms. -/
def carrierText : Parser :=
  Definitions.textUntil [{ text := "together" }, { text := "such" }] true
    "what the structure is: `a set V`, a structure it extends with the carrier named, `a vector \
      space V over F`, or `a function T : V → W`"

/-- A field's pattern, `u + v`, read as written up to its set or binders: its notation may not
exist yet. -/
def patternText : Parser :=
  Definitions.textUntil [{ text := "∈" }, { text := ",", spaced := false }] true "a pattern"

/-- An atom prints as itself. -/
@[combinator_formatter nounText] def nounText.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- An atom parenthesizes as a token. -/
@[combinator_parenthesizer nounText] def nounText.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
/-- An atom prints as itself. -/
@[combinator_formatter carrierText] def carrierText.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- An atom parenthesizes as a token. -/
@[combinator_parenthesizer carrierText] def carrierText.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
/-- An atom prints as itself. -/
@[combinator_formatter patternText] def patternText.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- An atom parenthesizes as a token. -/
@[combinator_parenthesizer patternText] def patternText.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] nounText carrierText patternText

/-- A field's label, `an addition`: free words, never parsed for meaning. -/
syntax fieldLabel := (&"a" <|> &"an") Arta.Definitions.labelWord+

/-- Where a field's values live, `∈ V`. -/
syntax fieldResult := " ∈ " Arta.Preamble.statementTerm

/-- The holes of a field's pattern, `, for u, v ∈ V`. -/
syntax fieldBinders := atomic(", " &"for") Arta.Preamble.rangeBindings

/-- One piece of data: `<label>, written <pattern> [∈ <set or type>] [, for <binders>]`. -/
syntax fieldClause := fieldLabel ", " &"written" patternText (fieldResult)? (fieldBinders)?

/-- What separates the pieces of data: `,` or `, and`. -/
syntax fieldSep := ", " (&"and")?

/-- The pieces of data. -/
syntax fieldList := sepBy1(fieldClause, ", ", fieldSep, allowTrailingSep)

/-- The axioms, `such that (label) …; …`. -/
syntax axiomList := &"such" &"that" Arta.Definitions.labelledList

/-- `A <noun phrase> is a set V together with <data> such that <axioms>` (see the module's
description); also `is a vector space V over F together with …` and `is a function T : V → W such
that …`. It is read to its heading's end, not to its first line's (`lineStartBoundary`), so that
`such that` may stand at the sentence's own indentation. -/
syntax structureSentence := lineStartBoundary((&"A" <|> &"An") nounText
  (Arta.Definitions.pluralNote)? &"is" (&"a" <|> &"an") carrierText
  (&"together" "with" ppIndent(fieldList))? (ppIndent(axiomList))?)

/-- A structure's definition: the preamble of a statement, then the structure's sentence. -/
syntax (name := structureBody) (ppLine arta_preamble_sentence)* ppLine structureSentence :
  arta_definition_body

/-- An axiom that introduces a symbol, `there is an element 0 ∈ V such that p`. -/
def existentialItem : Parser := leading_parser
  nonReservedSymbol "there" >> nonReservedSymbol "is" >>
  optional (atomic (nonReservedSymbol "an" >> nonReservedSymbol "element") <|>
    nonReservedSymbol "an" <|> nonReservedSymbol "a") >>
  patternText >> " ∈ " >> Preamble.statementTerm >> nonReservedSymbol "such" >>
  nonReservedSymbol "that" >> Preamble.sentenceTerm

/-- The formula inside a `fieldResult` node (`∈ V`). -/
def fieldResultTerm? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``fieldResult && stx.getNumArgs ≥ 2 then some stx[1] else none

/-- Parts of a `fieldClause` (`<label>, written <pattern> [∈ <result>] [, for <binders>]`). -/
structure FieldClauseParts where
  label : Syntax
  pattern : Syntax
  result? : Option Syntax
  binders? : Option Syntax
  deriving Inhabited

/-- Destructure a `fieldClause` into its grammar parts. -/
def fieldClauseParts? (clause : Syntax) : Option FieldClauseParts := do
  guard (clause.isOfKind ``fieldClause && clause.getNumArgs ≥ 6)
  return {
    label := clause[0]
    pattern := clause[3]
    result? := clause[4].getOptional?
    binders? := clause[5].getOptional?
  }

/-- Parts of a `structureSentence` (`A <noun> is a <carrier> [together with <fields>] [such that <axioms>]`). -/
structure StructureSentenceParts where
  articleStx : Syntax
  noun : Syntax
  pluralNote? : Option Syntax
  carrierArticleStx : Syntax
  carrierText : Syntax
  togetherWithEnd? : Option Syntax
  fields : Array (Syntax × Option Syntax)
  axiomsIntro? : Option (Syntax × Syntax)
  axioms : Array (Syntax × Option Syntax)
  deriving Inhabited

/-- Destructure a `structureSentence` into its grammar parts. -/
def structureSentenceParts? (stx : Syntax) : Option StructureSentenceParts := do
  guard (stx.isOfKind ``structureSentence && stx.getNumArgs ≥ 8)
  let togetherOpt := stx[6]
  let (togetherWithEnd?, fields) := Id.run do
    if togetherOpt.getNumArgs ≥ 3 then
      let fieldList := togetherOpt[2]
      if fieldList.getNumArgs > 0 then
        let args := fieldList[0].getArgs
        let mut out : Array (Syntax × Option Syntax) := #[]
        let mut idx := 0
        while idx < args.size do
          let sep? := if idx + 1 < args.size then some args[idx + 1]! else none
          out := out.push (args[idx]!, sep?)
          idx := idx + 2
        return (some togetherOpt[1], out)
      return (some togetherOpt[1], #[])
    return (none, #[])
  let (axiomsIntro?, axioms) := match stx[7].getOptional? with
    | some axList =>
      if axList.getNumArgs ≥ 3 then
        (some (axList[0], axList[1]), LabelledLists.labelledItemsWithSep axList[2])
      else (none, #[])
    | none => (none, #[])
  return {
    articleStx := stx[0]
    noun := stx[1]
    pluralNote? := stx[2].getOptional?
    carrierArticleStx := stx[4]
    carrierText := stx[5]
    togetherWithEnd?
    fields
    axiomsIntro?
    axioms
  }

/-- The `(preambleSentences, structureSentence)` children of a `structureBody` node. -/
def structureBodyParts? (stx : Syntax) : Option (Array Syntax × Syntax) :=
  if stx.isOfKind ``structureBody && stx.getNumArgs ≥ 2 then
    some (stx[0].getArgs, stx[1])
  else none

/-- The `(patternText, setTerm, bodyTerm)` children of an `existentialItem` axiom. -/
def existentialItemParts? (stx : Syntax) : Option (Syntax × Syntax × Syntax) :=
  if stx.isOfKind ``existentialItem && stx.getNumArgs ≥ 9 then
    some (stx[3], stx[5], stx[8])
  else none

/-! ## Reading the data -/

/-- What a piece of data is, by its pattern's shape. -/
inductive DataShape where
  /-- Notation Lean owns: the structure extends `parent`, a class, written as syntax. -/
  | owned (parent : Term) (parentClass : Name)
  /-- New delimited notation, its parts. -/
  | delimited (parts : Array Pattern.Part)
  /-- New infix notation, its symbol. -/
  | infix (symbol : String)
  /-- A name applied to holes, a field of that name. -/
  | application (head : Name)
  deriving Inhabited

/-- A piece of data, read. -/
structure Datum where
  label : String
  /-- The field it is, unless Lean's notation supplies it through a class extended. -/
  field : Name
  pattern : String
  holes : Array Name
  shape : DataShape
  /-- The field's type, written as syntax: the holes' types, then the result. -/
  type : Term
  /-- Whether its values are propositions: a relation. -/
  isRelation : Bool
  ref : Syntax
  deriving Inhabited

/-- `"the"`, `"a"` or `"an"` and the words after it, as the label's words. -/
def labelWords (label : Syntax) : Array String :=
  (Definitions.itemLabelWords label).toArray

/-- The infix shape of a pattern Lean cannot read as one of `Pattern.classify`'s: a hole, a symbol,
a hole, separated by spaces, as `u ⊕ v`. -/
def infix? (text : String) (holes : List Name) : Option String :=
  match (text.splitOn " ").filter (!·.isEmpty) with
  | [a, symbol, b] =>
    if holes.contains a.toName && holes.contains b.toName && !symbol.any Char.isAlphanum then
      some symbol else none
  | _ => none

/-- The class whose one operation is `operation` applied to `holes` with values in `result`, which
a structure extends to supply that notation: Lean's notation is heterogeneous (`HAdd V V V`), and
the class to extend is the one Lean's own instance builds it from (`instHAdd` from `Add V`), found
among the instances of the notation's class: an instance whose one instance parameter is a class
with one field. Without one, the notation's class itself. A numeral `n` is `OfNat V n`, built by
`Zero.toOfNat0` from `Zero V`. -/
def extendedClass (operation : Name) (holes : Array Expr) (result : Expr) (numeral? : Option Nat) :
    MetaM Expr := do
  let notationClass ← match numeral? with
    | some n => instantiateMVars (← mkAppM ``OfNat #[result, mkRawNatLit n])
    | none =>
      let op ← mkConstWithFreshMVarLevels operation
      let (args, infos, value) ← forallMetaTelescopeReducing (← inferType op)
      let explicit := (args.zip infos).filter (·.2.isExplicit) |>.map (·.1)
      unless explicit.size == holes.size do
        throwError "{MessageData.ofConstName operation} takes {explicit.size} arguments, and the \
          pattern has {holes.size} holes"
      for (arg, hole) in explicit.zip holes do
        unless ← isDefEq arg hole do
          throwError "cannot read the pattern as {MessageData.ofConstName operation} of its holes"
      unless ← isDefEq value result do
        throwError "{MessageData.ofConstName operation} of these holes is not in {result}"
      let some inst := (args.zip infos).find? (·.2.isInstImplicit) |>.map (·.1)
        | throwError "{MessageData.ofConstName operation} is not a class's operation"
      instantiateMVars (← inferType inst)
  if notationClass.hasExprMVar then
    throwError "cannot decide the class of the notation: {notationClass}"
  let env ← getEnv
  -- Instance keys preserve ordinary definitions. In particular, unfolding a carrier function
  -- here would conceal the generic instance that supplies the notation from its parent.
  let candidates ← withReducible <| (← getGlobalInstancesIndex).getUnify notationClass
  let mut found : Array (Nat × Expr) := #[]
  for candidate in candidates do
    let saved ← saveState
    try
      -- Instance entries store universe parameters, not metavariables. Freshen them as
      -- synthesis does, so a concrete carrier can match a universe-polymorphic operation.
      let value ← mkConstWithFreshMVarLevels candidate.val.constName!
      let (args, infos, type) ← forallMetaTelescopeReducing (← inferType value)
      let instances := (args.zip infos).filter (·.2.isInstImplicit) |>.map (·.1)
      if instances.size == 1 && (← withReducible (isDefEq type notationClass)) then
        let source ← instantiateMVars (← inferType instances[0]!)
        if let some c := source.getAppFn.constName? then
          if isClass env c && isStructure env c && (getStructureFields env c).size == 1 &&
              !source.hasExprMVar then
            found := found.push (candidate.priority, source)
    catch error => Unanswered.rethrow error
    saved.restore
  let some best := found.foldl (init := none) fun best (p, e) => match best with
      | some (q, _) => if p > q then some (p, e) else best
      | none => some (p, e)
    | return notationClass
  let rivals := found.filter fun (p, e) => p == best.1 && e.getAppFn != best.2.getAppFn
  unless rivals.isEmpty do
    throwError "the notation {notationClass} is built from several classes: \
      {(#[best.2] ++ rivals.map (·.2)).toList}"
  return best.2

/-- The holes of a field's `for` binders, each with its type: `u, v ∈ V` with `V` a type, or
`x : τ`. -/
def holesOfBinders (binders? : Option Syntax) : TermElabM (Array (Ident × Term)) := do
  let some binders := binders? | return #[]
  let mut out := #[]
  for binding in binders[2][0].getSepArgs do
    let (names, stated?) := Preamble.bindingParts binding
    let type : Term ← match stated? with
      | some stated =>
        if stated.getKind == ``Preamble.typeBinding then pure ⟨stated[1]⟩
        else match Preamble.boundedBy? stated[0] with
          | some ("∈", set) =>
            unless ← Preamble.isType set do
              throwErrorAt set "the holes of a field range over types: `u, v ∈ V` with V the \
                carrier or another type"
            pure set
          | some ("⊆", set) => `($(mkCIdent `Set) $set)
          | _ => throwErrorAt stated "a field's holes are written `u, v ∈ V` or `x : τ`"
      | none => throwErrorAt binding "say what the hole ranges over: `u ∈ V`"
    for x in names do out := out.push (x, type)
  return out

/-- The arrow type `τ₁ → … → τₙ → ρ`. -/
def arrows (domains : Array Term) (result : Term) : MacroM Term :=
  domains.foldrM (init := result) fun d acc => `($d → $acc)

/-- Read a piece of data (a `fieldClause`), with the carrier and the preamble's parameters bound:
its holes and their types, its result, and its pattern's shape. -/
def readDatum (clause : Syntax) : TermElabM Datum := do
  let parts := (fieldClauseParts? clause).getD {
    label := clause[0], pattern := clause[3],
    result? := clause[4].getOptional?, binders? := clause[5].getOptional?
  }
  let label := parts.label
  let words := labelWords label
  let labelText := " ".intercalate words.toList
  let pattern := parts.pattern
  let patternString := pattern.getAtomVal
  let result? : Option Term := parts.result?.bind fun r => (fieldResultTerm? r).map (⟨·⟩)
  let bound ← holesOfBinders parts.binders?
  -- The holes in the order the pattern writes them, which is the order of the field's arguments.
  let boundNames := bound.toList.map (·.1.getId)
  let written := match Pattern.tokens (← getEnv) patternString with
    | .ok tokens => (Pattern.parts boundNames tokens).toList.filterMap fun
        | Pattern.Part.hole n => some n
        | Pattern.Part.fixed .. => none
    | .error _ => ((patternString.splitOn " ").map String.toName).filter boundNames.contains
  let order := written.foldl (init := ([] : List Name)) fun out n =>
    if out.contains n then out else out ++ [n]
  let holes := order.toArray.filterMap fun n => bound.find? (·.1.getId == n)
  unless holes.size == bound.size do
    throwErrorAt pattern m!"the pattern {patternString} writes each of its holes, \
      {", ".intercalate (boundNames.map toString)}, once"
  let holeNames := holes.map (·.1.getId)
  let resultType : Term ← match result? with
    | some r => pure r
    | none => `(Prop)
  let type ← liftMacroM <| arrows (holes.map (·.2)) resultType
  let fieldName := Name.mkSimple ("_".intercalate words.toList)
  let shapeSpan? ← try some <$> withRef pattern (Pattern.classifyWithSpan patternString holeNames.toList)
    catch _ => pure none
  let shape? := shapeSpan?.map (·.1)
  if let (some pos, some (_, cSpan)) := (pattern.getPos?, shapeSpan?) then
    Definitions.recordPattern {
      ref := pattern, baseStart := pos.byteIdx,
      patternStart := 0, patternStop := patternString.utf8ByteSize, classified := cSpan
    }
  let shape ← match shape? with
    | some (.owned _ operation) =>
      let holeTypes ← holes.mapM fun (_, t) => Term.elabType t
      let resultExpr ← match result? with
        | some r => Term.elabType r
        | none => pure (mkSort .zero)
      let numeral? := patternString.trimAscii.toString.toNat?
      let parent ← withLocalDeclsDND (holes.zipWith (fun (x, _) t => (x.getId, t)) holeTypes)
        fun xs => withRef pattern <| extendedClass operation xs resultExpr numeral?
      let some parentClass := parent.getAppFn.constName?
        | throwErrorAt pattern "cannot tell the class that supplies {patternString}"
      pure (.owned (← syntaxOf parent) parentClass)
    | some (.delimited parts) => pure (.delimited parts)
    | some (.application head _) =>
      Names.refuseBoundName (← Names.scopeHere) head pattern
      pure (.application head)
    | some (.phrase ..) =>
      throwErrorAt pattern "a structure's relation written as a phrase is not built yet: write it \
        with notation, `x ∼ y`, and define the phrase after the structure"
    | none =>
      match infix? patternString holeNames.toList with
      | some symbol =>
        if let some pos := pattern.getPos? then
          let spWords := Definitions.splitWordsWithSpans patternString
          if let [(a, aLo, aHi), (sym, sLo, sHi), (b, bLo, bHi)] := spWords.toList then
            Definitions.recordPattern {
              ref := pattern, baseStart := pos.byteIdx,
              patternStart := 0, patternStop := patternString.utf8ByteSize,
              classified := .infixOp a.toName (aLo, aHi) sym (sLo, sHi) b.toName (bLo, bHi) none none
            }
        pure (.infix symbol)
      | none =>
        throwErrorAt pattern "the pattern {patternString} is none of: notation Lean already has \
          (`u + v`), notation with delimiters (`⟪u, v⟫`), an infix symbol between two holes \
          (`u ⊕ v`), or a name applied to its holes (`d x y`)"
  let field := match shape with
    | .application head => head
    | _ => fieldName
  return { label := labelText, field, pattern := patternString, holes := holeNames, shape, type,
           isRelation := result?.isNone, ref := clause }

/-! ## Notation for the data -/

/-- The command declaring `pattern`'s notation, meaning `target` applied to its holes: delimited
notation at maximal precedence, infix at a relation's precedence or an addition's. Hygiene is
off, so that `target` is resolved where the notation is used: a field inside its structure's
declaration, and outside, the field by its name relative to the namespace, which `open … hiding`
reaches. -/
def notationCommand (scope : String) (datum : Datum) (target : String) (apply : Bool := true) :
    String :=
  let holes := " ".intercalate (datum.holes.toList.map toString)
  let value := if apply then s!"{target} {holes}" else target
  match datum.shape with
  | .delimited parts =>
    s!"set_option hygiene false in {scope}notation:max \
      {" ".intercalate (Definitions.notationItems parts).toList} => {value}"
  | .infix symbol =>
    let (prec, left, right) := if datum.isRelation then (50, 51, 51) else (65, 65, 66)
    match datum.holes.toList with
    | [a, b] => s!"set_option hygiene false in {scope}notation:{prec} {a}:{left} \
        {(" " ++ symbol ++ " ").quote} {b}:{right} => {value}"
    | _ => ""
  | _ => ""

/-- Declare the notation `text` describes (`notationCommand`), its errors at `ref`. -/
def declareNotationText (ref : Syntax) (text : String) : CommandElabM Unit := do
  if text.isEmpty then return
  match Parser.runParserCategory (← getEnv) `command text "<notation>" with
  | .ok cmd => withRef ref <| elabCommand cmd
  | .error why => throwErrorAt ref m!"cannot declare the notation: {why}"

/-! ## Reading the axioms -/

/-- A symbol an axiom introduces, `there is an element 0 ∈ V such that …`: its pattern, its type,
the axiom's label, and, when it is notation Lean owns, the class extended for it and its name. -/
structure Introduced where
  pattern : String
  set : Term
  label : String
  parent? : Option (Term × Name) := none
  /-- The atom the pattern is written in, where its classification is recorded for display. -/
  patternRef : Syntax := .missing
  deriving Inhabited

/-- An axiom, read. -/
structure Axiom where
  field : Name
  /-- The proposition, as syntax. -/
  statement : Term
  /-- The datum it introduces, if it introduces one. -/
  introduces? : Option Introduced := none
  /-- The element that it says there is, if no later axiom uses its name. -/
  element? : Option Ident := none
  ref : Syntax
  deriving Inhabited

/-- The text of each labelled item, for telling whether a later axiom uses a symbol. -/
def mentionsToken (env : Environment) (text symbol : String) : Bool :=
  match Pattern.tokens env text with
  | .ok tokens => tokens.any (·.text == symbol)
  | .error _ => false

/-- The parser of an axiom: an existential that introduces a symbol, a word layer, or a formula.
An axiom is read from its own text (`Definitions.parseSource`), its continuation lines indented
more deeply than its first. -/
def axiomParser : Parser :=
  existentialItem <|> termParser

/-- Read the labelled items (`Definitions.labelledItems`) as axioms, in the environment `env`, in
which the data's notation is declared. -/
def readAxioms (env : Environment) (items : Array Syntax) : CommandElabM (Array Axiom) := do
  let texts := items.map (·[1].getAtomVal)
  let mut out := #[]
  for item in items, i in [0:items.size] do
    let (label, textStx) := (LabelledLists.labelledItemParts? item).getD (item[0], item[1])
    Numbering.addWordLabel (Definitions.itemLabelWords label)
    let field := Definitions.itemLabelName label
    let labelText := " ".intercalate (Definitions.itemLabelWords label)
    let (start, stop) ← Definitions.rangeOf textStx
    let stx ← Definitions.parseSource env axiomParser start stop
    if let some (patStx, setStx, bodyStx) := existentialItemParts? stx then
      let pattern := patStx.getAtomVal.trimAscii.toString
      let set : Term := ⟨setStx⟩
      let body : Term := ⟨bodyStx⟩
      let later := (texts.extract (i + 1) texts.size).any (mentionsToken env · pattern)
      let isName := (Pattern.tokens env pattern).toOption.any fun ts =>
        ts.size == 1 && ts[0]!.isIdent
      if isName && !later then
        -- Read as a name: record that reading for display.
        if let some pos := patStx.getPos? then
          let (lo, hi) := Definitions.trimmedBounds patStx.getAtomVal
          Definitions.recordPattern {
            ref := patStx, baseStart := pos.byteIdx, patternStart := lo, patternStop := hi,
            classified := .application pattern.toName (0, hi - lo) #[]
          }
        let x := mkIdentFrom patStx pattern.toName
        out := out.push { field := field, statement := ← `(∃ $x:ident : $set, $body),
                          element? := some x, ref := item }
      else
        let introduced : Introduced :=
          { pattern := pattern, set := set, label := labelText, patternRef := patStx }
        out := out.push { field := field, statement := body, introduces? := some introduced,
                          ref := item }
    else
      -- Words in an axiom ("for all u, v ∈ V, …") are read as formulas by WordFormulas.
      let statement : Term := ⟨stx⟩
      out := out.push { field := field, statement := statement, ref := item }
  return out

/-! ## Declaring a structure -/

/-- What the structure is: a set, a structure extended, or a function. -/
inductive Carrier where
  | set (name : Ident)
  | parent (name : Ident) (phrase : Term)
  | function (name : Ident) (type : Term)
  deriving Inhabited

/-- Positioned carrier parts recorded during `elabStructure` (`carrierSpanOf`), carrying normalized
byte offsets in the source file for the carrier name and any parent-phrase holes. -/
structure CarrierSpan where
  carrier : Carrier
  nameStart : Nat
  nameStop : Nat
  /-- The first byte, the one after the last, and the syntax of each hole of a `.parent` phrase. -/
  parentHoles : Array (Nat × Nat × Syntax) := #[]
  deriving Inhabited, TypeName

/-- Record a structure's elaborated `CarrierSpan` in the command's info tree. -/
def recordCarrier (ref : Syntax) (cs : CarrierSpan) : CommandElabM Unit :=
  pushInfoLeaf (.ofCustomInfo { stx := ref, value := Dynamic.mk cs })

/-- Read all `CarrierSpan` entries recorded during command elaboration. -/
def recordedCarriers (trees : PersistentArray InfoTree) : Array CarrierSpan :=
  trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun _ info found =>
      match info with
      | .ofCustomInfo custom =>
        match custom.value.get? CarrierSpan with
        | some cs => found.push cs
        | none => found
      | _ => found

/-- The holes of a parent's phrase, each with its bytes in the source, where `ReadText.term` places it. -/
private def holesInSource (phrase : Syntax) : Array (Nat × Nat × Syntax) :=
  phrase[3].getArgs.filterMap fun part => do
    guard !part.isAtom
    let (start, stop) := (← part.getPos?, ← part.getTailPos?)
    guard (start < stop)
    return (start.byteIdx, stop.byteIdx, part)

/-- Read what the structure is from its text (`carrierText`): `set V`; `function T : V → W`; or a
noun phrase in scope with the carrier's name after its noun, `vector space V over F`, read as the
phrase `V is a vector space over F`. With it, where the carrier's name and the holes of a parent's
phrase stand in the source. -/
def carrierSpanOf (article : String) (text : Syntax) : CommandElabM CarrierSpan := do
  let raw := text.getAtomVal
  let written := ReadText.wordsOf raw.toRawSubstring text.getPos?
  let words := written.map (·.text)
  let identifier (w : String) : Bool :=
    !w.isEmpty && (w.front.isAlpha || isLetterLike w.front) && w.all fun c =>
      c.isAlphanum || c == '_' || c == '\'' || isLetterLike c || isSubScriptAlnum c
  let named (name : ReadText.Word) (carrier : Ident → Carrier)
      (parentHoles : Array (Nat × Nat × Syntax) := #[]) : CarrierSpan :=
    let (nameStart, nameStop) := name.bytes
    { carrier := carrier (mkIdentFrom text name.text.toName), nameStart, nameStop, parentHoles }
  if words.size == 2 && words[0]! == "set" && identifier words[1]! then
    return named written[1]! .set
  if words.size ≥ 4 && words[0]! == "function" && identifier words[1]! && words[2]! == ":" then
    let (start, stop) ← Definitions.rangeOf text
    let some colon := (raw.splitOn ":")[0]? | throwErrorAt text "a function's type follows `:`"
    let typeStart : String.Pos.Raw := ⟨start.byteIdx + colon.utf8ByteSize + 1⟩
    let type ← Definitions.parseSource (← getEnv) termParser typeStart stop
    return named written[1]! (.function · ⟨type⟩)
  for i in [1:words.size] do
    unless identifier words[i]! do continue
    let phrase := #[written[i]!, { text := "is" }, { text := article }] ++ written.eraseIdx! i
    if let some stx ← liftCoreM do (← ReadText.term phrase).thrown then
      if stx.isOfKind ``Phrases.phrase then
        if let some message := Phrases.ambiguityMessage? stx[2] then
          throwErrorAt text message
        if Phrases.isNegated stx[2] then
          throwErrorAt text "a structure's parent must be a positive noun phrase"
        return named written[i]! (.parent · ⟨stx⟩) (holesInSource stx)
  throwErrorAt text m!"`{raw}` is not what a structure is: write `a set V`, a structure in scope \
    with the carrier named after its noun, `a vector space V over F`, or `a function T : V → W`"

/-- The parameters of the structure: the preamble's, its variables that the noun phrase writes
explicit, its other variables implicit, its class suppositions instances. -/
def structureParameters (parameters : Array Preamble.Parameter) (holes : List Name) :
    CommandElabM (Array Preamble.Parameter) :=
  parameters.mapM fun p => do
    if p.isVariable then
      return { p with kind := if holes.contains p.name.getId then .explicit else .implicit }
    if p.kind == .inst then return p
    throwErrorAt p.name "a structure's preamble supposes only classes, as `Let F be a field`"

/-- The class command, `class name binders extends parents where fields`, or a `structure`. -/
def structureCommand (isClass : Bool) (declId : TSyntax ``Lean.Parser.Command.declId)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (parents : Array Term)
    (fields : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder)) : CommandElabM Syntax := do
  let cmd ← match isClass, parents.isEmpty with
    | true, true => `(command| class $declId:declId $binders* where
        $[$fields:structSimpleBinder]*)
    | true, false => do
      let parents ← parents.mapM fun p => `(Lean.Parser.Command.structParent| $p:term)
      `(command| class $declId:declId $binders* extends $parents,* where
        $[$fields:structSimpleBinder]*)
    | false, _ => `(command| structure $declId:declId $binders* where
        $[$fields:structSimpleBinder]*)
  return cmd.raw[1]

/-- A field `name : type`. -/
def fieldOf (name : Name) (ref : Syntax) (type : Term) :
    CommandElabM (TSyntax ``Lean.Parser.Command.structSimpleBinder) :=
  `(Lean.Parser.Command.structSimpleBinder| $(mkIdentFrom ref name):ident : $type)

/-- The data fields of a parent `parentClass` the structure extends, as
`getStructureFieldsFlattened` names them. -/
def leavesOf (env : Environment) (parentClass : Name) : Array Name :=
  (getStructureFieldsFlattened env parentClass (includeSubobjectFields := false)).filter fun f =>
    -- the data, not the axioms, of the parent: a field whose projection is not a proof
    match env.find? (parentClass ++ f) with
    | some info => !info.type.getForallBody.isProp
    | none => true

/-- The parameter of the structure `structName` whose elements act on its carrier by `•`, as a
vector space's scalars `F` do, through the structure's own data or a parent's: the one parameter
denoting a type, directly or through `CoeSort`, for which `S V …` gives `SMul F V`, if unique.
-/
def scalarParameter? (structName : Name) : MetaM (Option Nat) := do
  let info ← getConstInfo structName
  forallTelescopeReducing info.type fun xs _ => do
    let some carrier := xs[0]? | return none
    let structure_ := mkAppN (mkConst structName (info.levelParams.map mkLevelParam)) xs
    withLocalDecl `inst .instImplicit structure_ fun _ => do
      let mut found := #[]
      for x in xs, i in [0:xs.size] do
        if i == 0 then continue
        let some scalars ← Binders.typeCarrier? x | continue
        let some smul ← observing? (mkAppM ``SMul #[scalars, carrier]) | continue
        if (← synthInstance? smul).isSome then found := found.push i
      let #[i] := found | return none
      return some i

/-- Declare `structName.scalars : Arta.Standing.Scalars V F` for a structure whose parameter `F`
acts on its carrier `V` by `•` (`scalarParameter?`), a structure instance
(`@[structure_instance]`): `V` then determines `F` wherever the text leaves it out, and a numeral
acting by `•` on `V` is a scalar. ArtaReader derives it from the definition, so that no book writes it.
-/
def declareScalars (structName : Name) : CommandElabM Unit := liftTermElabM do
  let some i ← scalarParameter? structName | return
  let info ← getConstInfo structName
  let name := structName ++ `scalars
  if (← getEnv).contains name then return
  forallTelescopeReducing info.type fun params _ => do
    let structure_ := mkAppN (mkConst structName (info.levelParams.map mkLevelParam)) params
    withLocalDecl `inst .instImplicit structure_ fun inst => do
      let carrier := params[0]!
      let some scalars ← Binders.typeCarrier? params[i]!
        | throwError "the scalar parameter of {structName} no longer denotes a type"
      let type ← mkAppM ``Arta.Standing.Scalars #[carrier, scalars]
      let value ← mkAppOptM ``Arta.Standing.Scalars.mk #[carrier, scalars]
      let binders := params.push inst
      let type := implicitTypes (← mkForallFVars binders type) params.size
      let value ← mkLambdaFVars binders value
      addDecl <| .thmDecl {
        name, levelParams := info.levelParams, type, value := implicitValues value params.size }
      addDocStringCore name s!"The scalars of {structName}, derived from its scalar \
        multiplication (`Arta.Structures.declareScalars`)."
      Standing.registerStructureInstance name .global
      modifyEnv (Standing.structureInstanceExtension.addEntry · name)
where
  /-- The first `n` binders of `type`, explicit ones made implicit. -/
  implicitTypes (type : Expr) : Nat → Expr
    | 0 => type
    | n + 1 => match type with
      | .forallE x d b bi =>
        .forallE x d (implicitTypes b n) (if bi.isExplicit then .implicit else bi)
      | e => e
  /-- The first `n` binders of `value`, explicit ones made implicit. -/
  implicitValues (value : Expr) : Nat → Expr
    | 0 => value
    | n + 1 => match value with
      | .lam x d b bi => .lam x d (implicitValues b n) (if bi.isExplicit then .implicit else bi)
      | e => e

/-- Declare the structure of a definition (see the module's description). -/
def declareStructure (h : Theorems.Heading) (parameters : Array Preamble.Parameter)
    (article : String) (noun : Syntax) (pluralNote? : Option Syntax) (carrier : Carrier)
    (clauses items : Array Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let ns ← getCurrNamespace
  let structName := DeclarationNames.qualify ns h.name.getId
  let scope ← Definitions.scopeKind
  let scopeWord := if scope == .scoped then "scoped " else ""
  let nounTokens ← ofExcept (Pattern.tokens env noun.getAtomVal)
  let variables := Definitions.holesOf parameters
  let nounHoles := nounTokens.toList.filterMap fun t =>
    if t.isIdent && variables.contains t.text.toName then some t.text.toName else none
  let params ← structureParameters parameters nounHoles
  let preambleBinders ← Definitions.bindersOf params
  let (carrierName, isMap) := match carrier with
    | .set x | .parent x _ => (x, false)
    | .function x _ => (x, true)
  Definitions.refuseBoundBy preambleBinders #[carrierName]
  let binders ← if isMap then pure preambleBinders else do
    let carrierBinder ← `(Lean.Parser.Term.bracketedBinderF| ($carrierName : Type _))
    pure (#[carrierBinder] ++ preambleBinders)
  -- The data, read with the carrier and the parameters bound.
  let data ← runTermElabM fun _ => Term.elabBinders binders fun _ => clauses.mapM readDatum
  -- The data's own notation, for the axioms, inside a section that forgets it.
  elabCommand (← `(command| section))
  let introduced ← try
    for datum in data do
      declareNotationText datum.ref (notationCommand "local " datum datum.field.toString)
    let axioms ← readAxioms (← getEnv) items
    -- What an introduced symbol extends, read with the carrier bound. An axiom's element may not have
    -- a name that already has a meaning, that of an operation or of an earlier axiom's element included.
    let introduced ← runTermElabM fun _ => Term.elabBinders binders fun _ => do
      let operations := data.filterMap fun datum => match datum.shape with
        | .application head => some head
        | _ => none
      let scope ← IO.mkRef <| operations.foldl (·.enter ·) (← Names.scopeHere)
      axioms.mapM fun a => do
        if let some x := a.element? then Names.refuseBoundName (← scope.get) x.getId a.ref
        let some introduced := a.introduces? | return a
        let type ← Term.elabType introduced.set
        let withParent (parent : Expr) : TermElabM Axiom := do
          let some name := parent.getAppFn.constName?
            | throwErrorAt a.ref "cannot tell the class that supplies {introduced.pattern}"
          return { a with introduces? := some { introduced with
            parent? := some (← syntaxOf parent, name) } }
        -- The pattern's classification, recorded at its atom for display.
        let classified ← withRef a.ref <| Pattern.classifyWithSpan introduced.pattern []
        if let some pos := introduced.patternRef.getPos? then
          let (lo, hi) := Definitions.trimmedBounds introduced.patternRef.getAtomVal
          Definitions.recordPattern {
            ref := introduced.patternRef, baseStart := pos.byteIdx, patternStart := lo,
            patternStop := hi, classified := classified.2
          }
        match introduced.pattern.toNat? with
        | some n => withParent (← withRef a.ref <| extendedClass ``OfNat.ofNat #[] type (some n))
        | none =>
          match classified.1 with
          | .owned _ operation =>
            withParent (← withRef a.ref <| extendedClass operation #[] type none)
          | .application name _ =>
            Names.refuseBoundName (← scope.get) name a.ref
            scope.modify (·.enter name)
            return a
          | _ => throwErrorAt a.ref "a symbol an axiom introduces is notation Lean owns, as `0`, \
              or a name, as `e`"
    let mut parents : Array Term := #[]
    if let .parent _ phrase := carrier then parents := parents.push phrase
    let mut fields : Array (TSyntax ``Lean.Parser.Command.structSimpleBinder) := #[]
    if let .function x type := carrier then
      fields := fields.push (← fieldOf `toFun x type)
    for datum in data do
      match datum.shape with
      | .owned parent _ => parents := parents.push parent
      | _ => fields := fields.push (← fieldOf datum.field datum.ref datum.type)
    for a in introduced do
      if let some symbol := a.introduces? then
        match symbol.parent? with
        | some (parent, _) => parents := parents.push parent
        | none => fields := fields.push (← fieldOf symbol.pattern.toName a.ref symbol.set)
      let statement : Term := match carrier with
        | .function x _ => ⟨Definitions.renameIdent x.getId `toFun a.statement⟩
        | _ => a.statement
      fields := fields.push (← fieldOf a.field a.ref statement)
    let declId : TSyntax ``Lean.Parser.Command.declId := ⟨h.declId⟩
    let decl ← structureCommand (!isMap) declId binders parents fields
    if (← getOptions).getBool `arta.structures.trace then logInfo m!"{decl}"
    elabCommand (h.declare decl)
    pure introduced
  finally
    elabCommand (← `(command| end))
  unless (← getEnv).contains structName do return
  -- Notation outside the declaration, the field named relative to the namespace.
  for datum in data do
    declareNotationText datum.ref
      (notationCommand scopeWord datum s!"{h.name.getId}.{datum.field}")
  -- Data named by a name, `d x y` or an introduced `e`, are exported into the namespace.
  let exports := (data.filterMap fun d => match d.shape with
    | .application head => some head
    | _ => none) ++ introduced.filterMap fun a => do
      let symbol ← a.introduces?
      if symbol.parent?.isSome then none else some symbol.pattern.toName
  unless exports.isEmpty do
    elabCommand (← `(command| export $(mkIdent (`_root_ ++ structName)):ident ($(exports.map mkIdent)*)))
  -- The phrase and the noun phrase.
  let subject := carrierName.getId
  let arguments ← runTermElabM fun _ => Pattern.constantArguments structName
  let argumentNames := arguments.toList.map (·.1)
  -- The noun's holes are the structure's arguments, as the noun phrase below reads them; record
  -- those positioned parts for display, never another reading of the noun.
  if let some pos := noun.getPos? then
    if let .ok spTokens := Pattern.tokensWithSpans env noun.getAtomVal then
      let holes := (Pattern.partsWithSpans argumentNames spTokens).filterMap fun sp =>
        match sp.part with
        | .hole n => some (n, sp.start, sp.stop)
        | .fixed .. => none
      Definitions.recordPattern {
        ref := noun, baseStart := pos.byteIdx,
        patternStart := 0, patternStop := noun.getAtomVal.utf8ByteSize,
        classified := .holesOnly holes
      }
  if isMap then
    let parts := Pattern.parts argumentNames nounTokens
    let phraseParts ← parts.mapM fun
      | .hole n => pure (Pattern.PhrasePart.hole n)
      | .fixed text true _ => pure (.word text)
      | .fixed text false _ => throwErrorAt noun m!"a noun phrase is words and holes; `{text}` is \
          neither"
    let some index := Definitions.nounIndex? phraseParts
      | throwErrorAt noun "cannot find the noun of this noun phrase"
    let some (.word word) := phraseParts[index]? | throwErrorAt noun "no noun"
    let plural := (pluralNote?.map fun n => n[2].getId.toString).getD (word ++ "s")
    Definitions.declareNoun (some { constant := structName, subject := subject, article := article,
                                    parts := phraseParts, noun := index, plural := plural })
    declareCoeFun structName
    defineByExtension.add (structName ++ `mk) scope
  else
    let pattern := s!"{subject} is {article} {noun.getAtomVal}"
    withRef noun <| liftCoreM <| Phrases.declare structName pattern scope
    let shape ← runTermElabM fun _ => Pattern.classify pattern argumentNames
    let .phrase phraseSubject phraseParts := shape
      | throwErrorAt noun "the noun phrase does not read as a phrase"
    let noun? := Definitions.nounOf? structName phraseSubject phraseParts
      (pluralNote?.map fun n => n[2].getId.toString)
    Definitions.declareNoun noun?
  -- The operations, for `with` clauses: the parent's, then the data, then introduced symbols.
  let env ← getEnv
  let inherited := match carrier with
    | .parent _ phrase => ((infoOf? env phrase.raw[1].getKind).map (·.operations)).getD #[]
    | _ => #[]
  let own := data.map fun d => match d.shape with
    | .owned _ parentClass => ({
        label := d.label, leaves := leavesOf env parentClass, pattern := d.pattern,
        holes := d.holes } : Operation)
    | _ => ({ label := d.label, leaves := #[d.field], pattern := d.pattern, holes := d.holes } :
        Operation)
  let symbols := introduced.filterMap fun a => do
    let symbol ← a.introduces?
    let leaves := match symbol.parent? with
      | some (_, parentClass) => leavesOf env parentClass
      | none => #[symbol.pattern.toName]
    return ({ label := symbol.label, leaves := leaves, pattern := symbol.pattern,
              holes := #[] } : Operation)
  let recorded : Info := {
    name := structName, noun := noun.getAtomVal, isMap := isMap,
    operations := inherited ++ own ++ symbols
    axiomLabels := (match carrier with
      | .parent _ phrase => ((infoOf? env phrase.raw[1].getKind).map (·.axiomLabels)).getD #[]
      | _ => #[]) ++ items.map (fun item =>
        (Definitions.itemLabelName item[0], Definitions.itemLabelWords item[0])) }
  modifyEnv (structureExtension.addEntry · recorded)
  unless isMap do declareScalars structName
where
  /-- A map structure applies as its function: `CoeFun`, its parameters implicit. -/
  declareCoeFun (structName : Name) : CommandElabM Unit := liftTermElabM do
    let info ← getConstInfo structName
    let levels := info.levelParams.map mkLevelParam
    forallTelescope info.type fun xs _ => do
      let structType := mkAppN (mkConst structName levels) xs
      let projection := mkAppN (mkConst (structName ++ `toFun) levels) xs
      let .forallE _ _ functionType _ ← whnf (← inferType projection)
        | throwError "the map {structName} has no function"
      let family ← withLocalDeclD `f structType fun f => mkLambdaFVars #[f] functionType
      let value ← mkAppOptM ``CoeFun.mk #[structType, family, projection]
      let type ← mkAppOptM ``CoeFun #[structType, family]
      let mut type ← mkForallFVars xs type
      let value ← mkLambdaFVars xs value
      type := implicitBinders type xs.size
      let name := structName ++ `instCoeFun
      addDecl <| .defnDecl {
        name := name, levelParams := info.levelParams, type := type,
        value := implicitLambdas value xs.size, hints := .abbrev, safety := .safe }
      setReducibilityStatus name .reducible
      addInstance name .global (eval_prio default)
      -- The function is shown as the map applied, `⇑T u`, as Mathlib shows its maps.
      registerCoercion (structName ++ `toFun)
        (some { numArgs := xs.size + 1, coercee := xs.size, type := .coeFun })
  /-- The first `n` binders of `type`, explicit ones made implicit. -/
  implicitBinders (type : Expr) : Nat → Expr
    | 0 => type
    | n + 1 => match type with
      | .forallE x d b bi =>
        .forallE x d (implicitBinders b n) (if bi.isExplicit then .implicit else bi)
      | e => e
  /-- The first `n` binders of `value`, explicit ones made implicit. -/
  implicitLambdas (value : Expr) : Nat → Expr
    | 0 => value
    | n + 1 => match value with
      | .lam x d b bi => .lam x d (implicitLambdas b n) (if bi.isExplicit then .implicit else bi)
      | e => e

/-- The first word of `stx`, an atom or a node whose first leaf is one. -/
partial def firstWord (stx : Syntax) : String :=
  match stx with
  | .atom _ val => val
  | .ident _ raw _ _ => raw.toString
  | .node _ _ args => (args[0]?.map firstWord).getD ""
  | .missing => ""

/-- Elaborate a structure's definition: its preamble, then the structure its sentence defines. -/
@[heading_elab structureBody]
def elabStructure : Theorems.HeadingElab := fun h => do
  if let some proof := h.proof? then
    throwErrorAt proof[0][0] "a structure's definition has nothing to prove"
  let items ← Theorems.preambleItems h.body
  liftTermElabM <| Preamble.refuseNoted items "a structure's definition"
  let parameters ← runTermElabM fun _ => do
    Standing.withDeterminedParameters (← Preamble.decide items (conditions := false))
  Theorems.recordPreamble h.body parameters
  let sentence := (structureBodyParts? h.body).map (·.2) |>.getD h.body[1]
  let some sp := structureSentenceParts? sentence
    | throwErrorAt sentence "malformed structure sentence"
  let article := (firstWord sp.articleStx).toLower
  let carrierArticle := firstWord sp.carrierArticleStx
  let clauses := sp.fields.map (·.1)
  let axioms := sp.axioms.map (·.1)
  let carrierSpan ← carrierSpanOf carrierArticle sp.carrierText
  recordCarrier sp.carrierText carrierSpan
  let carrier := carrierSpan.carrier
  if let .function .. := carrier then
    unless clauses.isEmpty do
      throwErrorAt sentence[6] "a map's one datum is its function: its axioms follow `such that`"
  declareStructure h parameters article sp.noun sp.pluralNote? carrier clauses axioms

/-! ## `with`: a structure on given operations -/

/-- The position of the first comma after `pos`, outside brackets and before the end of the input,
that is followed by whitespace and a word some phrase begins with: where a `with` clause ends. -/
partial def phraseComma? (c : ParserContext) (pos : String.Pos.Raw) (depth : Nat) :
    Option String.Pos.Raw :=
  if c.atEnd pos then none else
  let input := c.inputString
  let ch := String.Pos.Raw.get input pos
  let next := String.Pos.Raw.next input pos
  if ch == ',' && depth == 0 then
    let rec skipSpace (q : String.Pos.Raw) (fuel : Nat) : String.Pos.Raw :=
      match fuel with
      | 0 => q
      | fuel + 1 =>
        if !c.atEnd q && (String.Pos.Raw.get input q).isWhitespace then
          skipSpace (String.Pos.Raw.next input q) fuel else q
    let rec wordEnd (q : String.Pos.Raw) (fuel : Nat) : String.Pos.Raw :=
      match fuel with
      | 0 => q
      | fuel + 1 =>
        if !c.atEnd q && Phrases.isWordChar (String.Pos.Raw.get input q) then
          wordEnd (String.Pos.Raw.next input q) fuel else q
    let start := skipSpace next 10000
    let word := String.Pos.Raw.extract input start (wordEnd start 10000)
    if start != next && !word.isEmpty && (Phrases.firstWordExtension.getState c.env).contains word
    then some pos else phraseComma? c next depth
  else if Definitions.opening.contains ch then phraseComma? c next (depth + 1)
  else if Definitions.closing.contains ch then phraseComma? c next (depth - 1)
  else phraseComma? c next depth

/-- Advance over a `with` clause's text, read as written (it names operations by their labels and
may define them with notation not yet declared), up to the comma before its phrase
(`phraseComma?`). -/
def withTextFn : ParserFn := fun c s =>
  let start := s.pos
  match phraseComma? c start 0 with
  | none => s.mkErrorAt "the operations a `with` clause names, then `, is …`" start
  | some stop =>
    let stop := Definitions.trimmedEnd c.inputString start stop
    if stop ≤ start then s.mkErrorAt "the operations a `with` clause names" start else s.setPos stop

/-- The text of a `with` clause, one atom (`withTextFn`). -/
def withText : Parser :=
  { fn := rawFn withTextFn (trailingWs := true) }

/-- An atom prints as itself. -/
@[combinator_formatter withText] def withText.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- An atom parenthesizes as a token. -/
@[combinator_parenthesizer withText] def withText.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] withText

/-- `U, with the additive identity, addition and scalar multiplication of V, is a vector space over
F`: the named operations make the subject what the phrase says (see the module's description). A
proposition, standing where a phrase may. -/
syntax:50 (name := withPhrase) term:max atomic(", " "with ") withText ", "
  Arta.Phrases.phraseBody : term

/-- An operation a `with` clause names, with its definition if the clause gives one: the pattern it
writes the operation with, one atom at its place, the pattern's holes, and the value. -/
structure WithItem where
  operation : Operation
  ref : Syntax
  definition? : Option (Syntax × Array Ident × Syntax) := none
  deriving Inhabited

/-- Whether the clause renames its operation: writes it with other notation than the structure's. -/
def WithItem.renamed (env : Environment) (item : WithItem) : Bool :=
  match item.definition? with
  | none => false
  | some (pattern, _, _) =>
    let shape (text : String) : Option (List String) := match Pattern.tokens env text with
      | .ok tokens => some (tokens.toList.map fun t => if t.isIdent then "_" else t.text)
      | .error _ => none
    match shape pattern.getAtomVal, shape item.operation.pattern with
    | some a, some b => a != b
    | _, _ => true

/-- A `with` clause, read. -/
structure WithClause where
  items : Array WithItem
  source? : Option Syntax := none
  deriving Inhabited

/-- Parse the source from `start` to `stop` with `p`, in this scope (`ReadText.source`). The first thing
that Arta refuses in the text is thrown. -/
def parseRange (p : Parser) (start stop : String.Pos.Raw) : TermElabM Syntax := do
  (← ReadText.source (← getEnv) p start stop).thrown

/-- The position after whitespace from `pos`, before `stop`. -/
partial def skipSpace (input : String) (pos stop : String.Pos.Raw) : String.Pos.Raw :=
  if pos < stop && (String.Pos.Raw.get input pos).isWhitespace then
    skipSpace input (String.Pos.Raw.next input pos) stop else pos

/-- The position after the word at `pos` (letters, digits, `-` and `'`), before `stop`. -/
partial def skipWord (input : String) (pos stop : String.Pos.Raw) : String.Pos.Raw :=
  if pos < stop && !(String.Pos.Raw.get input pos).isWhitespace then
    skipWord input (String.Pos.Raw.next input pos) stop else pos

/-- The words from `pos` to `stop`, each with where it ends. -/
partial def wordsIn (input : String) (pos stop : String.Pos.Raw) :
    Array (String × String.Pos.Raw) :=
  let start := skipSpace input pos stop
  if start ≥ stop then #[] else
  let finish := skipWord input start stop
  #[(String.Pos.Raw.extract input start finish, finish)] ++ wordsIn input finish stop

/-- Read a `with` clause, its text `text`, against the operations of the structure `info`: its
operations, `the additive identity, addition and scalar multiplication`, each perhaps defined, `the
addition u + v = e`, and the carrier they are taken from, `of V`. -/
def readWithClause (info : Info) (text : Syntax) : TermElabM WithClause := do
  let some start := text.getPos? | throwErrorAt text "a `with` clause has no position"
  let some stop := text.getTailPos? | throwErrorAt text "a `with` clause has no position"
  let input := (← getFileMap).source
  let stops : List Definitions.Stop := [{ text := ",", spaced := false }, { text := "and" }]
  -- The items, separated by `,`, `and` or `, and`.
  let mut segments : Array (String.Pos.Raw × String.Pos.Raw) := #[]
  let mut pos := start
  while pos < stop do
    let next := (Definitions.findStop input pos stop stops).getD stop
    let finish := Definitions.trimmedEnd input pos next
    if finish > pos then segments := segments.push (skipSpace input pos finish, finish)
    if next ≥ stop then break
    let after := if String.Pos.Raw.get input next == ',' then String.Pos.Raw.next input next
      else ⟨next.byteIdx + 3⟩
    let after := skipSpace input after stop
    pos := if (String.Pos.Raw.extract input after (skipWord input after stop)) == "and" then
      skipWord input after stop else after
  let labels := info.operations.map fun op => (op, (op.label.splitOn " ").toArray)
  let mut items : Array WithItem := #[]
  let mut source? : Option Syntax := none
  for (segmentStart, segmentStop) in segments, i in [0:segments.size] do
    let ref := Syntax.atom (.synthetic segmentStart segmentStop) ""
    let mut words := wordsIn input segmentStart segmentStop
    if words[0]?.map (·.1) == some "the" then words := words.extract 1 words.size
    let texts := words.map (·.1)
    let matching := labels.filter fun (_, ws) => ws.size ≤ texts.size && texts.extract 0 ws.size == ws
    let some (operation, ws) := matching.foldl (init := none) fun best (op, ws) => match best with
        | some (_, bs) => if ws.size > bs.size then some (op, ws) else best
        | none => some (op, ws)
      | throwErrorAt ref m!"`{String.Pos.Raw.extract input segmentStart segmentStop}` names none of \
          the operations of {info.noun}: {", ".intercalate (info.operations.toList.map (·.label))}"
    let labelEnd := words[ws.size - 1]!.2
    let rest := skipSpace input labelEnd segmentStop
    if rest ≥ segmentStop then
      items := items.push { operation := operation, ref := ref }
      continue
    let restWord := String.Pos.Raw.extract input rest (skipWord input rest segmentStop)
    if restWord == "of" && i + 1 == segments.size then
      source? := some (← parseRange termParser (skipWord input rest segmentStop) segmentStop)
      items := items.push { operation := operation, ref := ref }
      continue
    let some equals := Definitions.findStop input rest segmentStop [{ text := "=" }]
      | throwErrorAt ref m!"after the {operation.label}, write its definition, `{operation.pattern} = …`, \
          or nothing"
    let patternStop := Definitions.trimmedEnd input rest equals
    let pattern := String.Pos.Raw.extract input rest patternStop
    let env ← getEnv
    -- The identifiers of a pattern that begins at `origin`, each where the source writes it.
    let identifiers (text : String) (origin : String.Pos.Raw) : Array Ident :=
      let names : Array (String × Nat) := match Pattern.tokensWithSpans env text with
        | .ok tokens => tokens.filterMap fun (t : Pattern.SpannedToken) =>
            if t.token.isIdent then some (t.token.text, t.start) else none
        | .error _ => (ReadText.wordsOf text.toRawSubstring (some 0)).filterMap fun word =>
            if word.text.front.isAlpha || isLetterLike word.text.front then
              some (word.text, word.bytes.1) else none
      names.map fun (name, start) =>
        let start := origin.byteIdx + start
        -- The author wrote it there, so that a check of the names that a text binds asks about it.
        mkIdentFrom (.atom (.synthetic ⟨start⟩ ⟨start + name.utf8ByteSize⟩ (canonical := true)) "") name.toName
          (canonical := true)
    -- The operation's own fixed words, such as the name in `open_set s`, are written again, not
    -- bound: only the declared pattern's other identifiers are holes.
    let fixed := (identifiers operation.pattern 0).map (·.getId) |>.filter
      (!operation.holes.contains ·)
    let holes := (identifiers pattern rest).filter (!fixed.contains ·.getId)
    unless holes.size == operation.holes.size do
      throwErrorAt ref m!"the {operation.label} takes {operation.holes.size} arguments, written \
        `{operation.pattern}`, and `{pattern}` has {holes.size}"
    let value ← parseRange termParser (String.Pos.Raw.next input equals) segmentStop
    items := items.push {
      operation := operation, ref := ref,
      definition? := some (.atom (.synthetic rest patternStop) pattern, holes, value) }
  -- Every operation is named, once.
  for op in info.operations do
    let count := (items.filter (·.operation.label == op.label)).size
    if count == 0 then
      throwErrorAt text m!"the `with` clause names every operation of {info.noun}: it does not \
        name the {op.label}"
    if count > 1 then throwErrorAt text m!"the `with` clause names the {op.label} twice"
  return { items := items, source? := source? }

/-- The definition of an operation in a `with` clause as the equation that it is, `u + v = e`, which a page
sets as one formula. The pattern reads as a term, but for one whose sign gets its meaning from this very
clause: that one is read word by word. -/
def WithItem.equation? (item : WithItem) : TermElabM (Option Syntax) := do
  let some (pattern, holes, value) := item.definition? | return none
  let (some start, some stop) := (pattern.getPos?, pattern.getTailPos?) | return none
  let input := (← getFileMap).source
  let place (start stop : String.Pos.Raw) : SourceInfo :=
    .original "".toRawSubstring start "".toRawSubstring stop
  let left ← try parseRange termParser start stop catch _ =>
    pure <| mkNullNode <| (wordsIn input start stop).map fun (word, stop) =>
      let info := place ⟨stop.byteIdx - word.utf8ByteSize⟩ stop
      if holes.any (·.getId == word.toName) then .ident info word.toRawSubstring word.toName []
      else .atom info word
  let equals := skipSpace input stop input.rawEndPos
  return some <| mkNode ``«term_=_» #[left, .atom (place equals (equals + '=')) "=", value]

/-- A `with` phrase, read and elaborated: the structure, the class applied to the carrier the
operations are taken on, where the carrier is among the class's arguments, the clause, and for a
set the set, its membership and the ambient instance. -/
structure Analysis where
  structName : Name
  info : Info
  classType : Expr
  carrierIndex : Nat
  clause : WithClause
  /-- For a set `U` in `V`: `U`, `fun x => x ∈ U`, and the instance on `V`. -/
  subset? : Option (Expr × Expr × Expr) := none
  /-- The holes after the subject, elaborated. -/
  holes : Array Expr := #[]
  deriving Inhabited

/-- The position of the carrier among the arguments of `structName`: its first explicit
parameter, the subject of its phrase. -/
def carrierIndexOf (structName : Name) : MetaM Nat := do
  let info ← getConstInfo structName
  forallTelescope info.type fun xs _ => do
    for x in xs, i in [0:xs.size] do
      if (← x.fvarId!.getBinderInfo).isExplicit then return i
    throwError "{structName} has no explicit parameter"

/-- The structure `structName` applied to its explicit arguments `explicit`, coercing a carrier
where a type is expected, with its implicit arguments solved and its instance arguments,
trailing ones too, synthesized. -/
def applyStructure (structName : Name) (explicit : Array Expr) : TermElabM Expr := do
  let constant ← mkConstWithFreshMVarLevels structName
  let applied ← Term.elabAppArgs constant #[] (explicit.map Term.Arg.expr) none
    (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars applied

/-- Whether `value` denotes `carrier`, including a value coerced to its carrier type. -/
private def denotesCarrier (value carrier : Expr) : MetaM Bool := do
  match ← Binders.typeCarrier? value with
  | some type => isDefEq type carrier
  | none => pure false

/-- The `(structName, subject, withText, holes)` parts of an `Arta.Structures.withPhrase` node. -/
def withPhraseParts? (stx : Syntax) : Option (Name × Syntax × Syntax × Array Syntax) :=
  if stx.isOfKind ``withPhrase && stx.getNumArgs ≥ 8 then
    some (stx[5].getKind, stx[0], stx[3], stx[7].getArgs.filter (!·.isAtom))
  else none

/-- The `with` phrase `stx` with `parts` in the place of its clause's text, for a reader that sets it. -/
def withPhraseOpened (stx : Syntax) (parts : Array Syntax) : Syntax :=
  stx.setArg 3 (mkNullNode parts)

/-- Read a `with` phrase (see the module's description) in this context. -/
def analyze (stx : Syntax) : TermElabM Analysis := do
  if let some message := Phrases.ambiguityMessage? stx[6] then
    throwErrorAt stx message
  if Phrases.isMisplaced stx[6] then
    throwErrorAt stx "a `with` phrase stands where a proposition does"
  let some (structName, subjectStx, withTextStx, holeStxs) := withPhraseParts? stx
    | throwUnsupportedSyntax
  let some info := infoOf? (← getEnv) structName
    | throwErrorAt stx m!"{MessageData.ofConstName structName} is not a structure ArtaReader \
        declared, whose operations a `with` clause can name"
  if info.isMap then throwErrorAt stx "a `with` clause gives a structure's operations; a map's \
    function is its value"
  let subject ← Term.elabTerm subjectStx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let subject ← instantiateMVars subject
  let holes ← holeStxs.mapM fun hole => do
    let e ← Term.elabTerm hole none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let clause ← readWithClause info withTextStx
  let subjectType ← whnfR (← inferType subject)
  let carrierIndex ← carrierIndexOf structName
  if let some carrier ← Binders.typeCarrier? subject then
    let classType ← withRef stx <| applyStructure structName (#[carrier] ++ holes)
    if let some source := clause.source? then
      let s ← Term.elabTerm source none
      unless ← denotesCarrier s carrier do
        throwErrorAt source m!"the operations of a type are its own: write `of {subject}`, or \
          nothing"
    return { structName := structName, info := info, classType := classType,
             carrierIndex := carrierIndex, clause := clause, holes := holes }
  let some ambient := Relativize.setElement? subjectType
    | throwErrorAt stx[0] m!"the subject of a `with` phrase is a type, or a set of elements of a \
        type that carries the structure; {subject} is of type {subjectType}"
  for item in clause.items do
    if item.definition?.isSome then
      throwErrorAt item.ref "a set takes the operations of the type it is in, `of V`: they are not \
        defined here"
  if let some source := clause.source? then
    let s ← Term.elabTerm source none
    unless ← denotesCarrier s ambient do
      throwErrorAt source m!"{subject} is a set of elements of {ambient}, whose operations it takes: \
        write `of {ambient}`"
  let classType ← withRef stx <| applyStructure structName (#[ambient] ++ holes)
  let some inst ← synthInstance? classType
    | throwErrorAt stx m!"{ambient} is not {info.noun}: no instance of {classType}"
  let inSubset ← withLocalDeclD `x ambient fun x => do
    mkLambdaFVars #[x] (← mkAppM ``Membership.mem #[subject, x])
  return { structName := structName, info := info, classType := classType,
           carrierIndex := carrierIndex, clause := clause, holes := holes,
           subset? := some (subject, inSubset, inst) }

/-- The value a `with` clause defines for an operation, `the addition u + v = e`, as a value of
`type`, the operation's type on the carrier. -/
def definitionValue (item : WithItem) (type : Expr) : TermElabM Expr := do
  let some (_, holes, value) := item.definition? | throwError "the operation is not defined here"
  let term : Term ← if holes.isEmpty then pure ⟨value⟩
    else `(fun $holes* => $(⟨value⟩))
  let e ← Term.elabTermEnsuringType term type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- How the structure's data on the type `carrier` are supplied, for `Relativize.build`: an
operation the clause defines by its value; a parent structure none of whose operations the clause
defines, whole, from the type's own instance (on `own`, the type the operations are defined on,
for a synonym of it); a parent with a defined operation, built from its fields (`descended`
records it, for the agreement check). Axioms are left to the caller. -/
def dataSupply (a : Analysis) (carrier own : Expr) (descended : IO.Ref (Array (Name × Expr)))
    (field : Name) (parent? : Option Name) (type : Expr) : TermElabM (Option Expr) := do
  let env ← getEnv
  let defined := a.clause.items.filter (·.definition?.isSome)
  let definedLeaves := defined.flatMap (·.operation.leaves)
  match parent? with
  | some parent =>
    let leaves := getStructureFieldsFlattened env parent (includeSubobjectFields := false)
    -- A parent that is a structure ArtaReader declared, as the ring a commutative ring extends, is
    -- built from its own parents and axioms, down to the operations: the proposition states every
    -- axiom of the structure, whatever instances the type already has, so that it means the
    -- same where the elaborator, the validator and the certifier read it.
    if leaves.any definedLeaves.contains || (infoOf? env parent).isSome then
      descended.modify (·.push (field, type))
      return none
    let ownType := type.replace fun e => if e == carrier then some own else none
    match ← InheritedStructures.synthesizeFromStated? ownType with
    | some inst => return some inst
    | none =>
      let labels := a.info.operations.filter (·.leaves.any leaves.contains) |>.map (·.label)
      throwError "{own} has no {ownType}: the `with` clause gives \
        {" and ".intercalate labels.toList} with {if labels.size == 1 then "its" else "their"} \
        definition, `the {labels[0]?.getD "operation"} … = …`"
  | none =>
    if let some item := defined.find? (·.operation.leaves.contains field) then
      -- Defined on the type itself, which a synonym of it does not unfold to for elaboration.
      return some (← definitionValue item
        (type.replace fun e => if e == carrier then some own else none))
    -- A datum of the structure itself, not defined here: the type's own.
    let ownClass := a.classType.replace fun e => if e == carrier then some own else none
    match ← InheritedStructures.synthesizeFromStated? ownClass with
    | some inst => return some (← mkProjection inst field)
    | none =>
      let labels := a.info.operations.filter (·.leaves.contains field) |>.map (·.label)
      throwError "the `with` clause gives the {" ".intercalate labels.toList} with its definition"

/-- The arguments of the class applied with `carrier` in place of the analysed carrier. -/
def classArgsWith (a : Analysis) (carrier : Expr) : TermElabM (Array Expr) := do
  let args := a.classType.getAppArgs
  let type ← Relativize.withCarrier a.structName a.classType.getAppFn.constLevels! args
    a.carrierIndex carrier
  return type.getAppArgs

/-- How `presenter` writes the operation `field` applied to `args`. -/
def writeOperation (info : Info) (field : Name) (operation : Expr) (args : Array Expr) :
    TermElabM (Option Expr) := do
  let some op := info.operations.find? (·.leaves.contains field) | return none
  unless op.leaves.size == 1 && op.holes.size == args.size do return none
  let .ok stx := Parser.runParserCategory (← getEnv) `term op.pattern | return none
  let saved ← saveState
  try
    let types ← args.mapM fun a => inferType a
    let expected ← inferType (mkAppN operation args)
    let written ← withLocalDeclsDND (op.holes.zip types) fun xs => do
      let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx expected
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasExprMVar then return none
      return some (e.replaceFVars xs args)
    saved.restore (restoreInfo := true)
    let some written := written | return none
    if ← isDefEq written (mkAppN operation args) then return some written
    return none
  catch _ =>
    saved.restore (restoreInfo := true)
    return none

/-- How a relativization writes an operation of the structure `info` applied to arguments: with
the operation's own pattern (`u + v`, `a • v`, `0`), elaborated with its holes the arguments, when
that is the operation; otherwise as an application. -/
def presenter (info : Info) (field : Name) : Relativize.Presenter where
  names := ((info.operations.find? (·.leaves.contains field)).map (·.holes)).getD #[]
  write := writeOperation info field

/-- The proposition a `with` phrase states (see the module's description). -/
def proposition (a : Analysis) : TermElabM Expr := do
  match a.subset? with
  | some (_, inSubset, inst) =>
    Relativize.relativize a.structName a.classType.getAppFn.constLevels! a.classType.getAppArgs
      a.carrierIndex inst inSubset (presenter a.info)
  | none =>
    let carrier := a.classType.getAppArgs[a.carrierIndex]!
    let descended ← IO.mkRef #[]
    let axioms ← Relativize.axiomTypes a.structName a.classType.getAppArgs
      (dataSupply a carrier carrier descended)
    Relativize.conjunction (axioms.map (·.2))

/-- Elaborate a `with` phrase as the proposition it states. -/
@[term_elab withPhrase] def elabWithPhrase : Term.TermElab := fun stx _ => do
  let positive ← proposition (← analyze stx)
  return if Phrases.isNegated stx[6] then mkApp (mkConst ``Not) positive else positive

/-! ## Instance theorems -/

/-- The theorem an instance theorem `name` proves: `name.axioms`. -/
def axiomsName (h : Theorems.Heading) : Name :=
  h.name.getId ++ `axioms

/-- An instance theorem lowers to its auxiliary theorem, which carries its proof. -/
@[heading_lowering withPhrase]
def lowerInstanceTheorem : Theorems.HeadingLowering := fun h =>
  let marker := (Preamble.conclusionBody h.body[1])[6]
  if Phrases.isNegated marker || (Phrases.ambiguityMessage? marker).isSome then
    Theorems.defaultLowering h
  else match h.proof? with
  | some proof =>
    #[{ name := mkIdentFrom h.name (axiomsName h), value := proof, block? := some proof[0][1],
        role := .auxiliary }]
  | none => #[]

/-- `type` and `value` abstracted over `xs`, each explicit hypothesis `h : p` among them taken as
an instance `[Holds p]`, so that instance search can supply it. -/
def abstractInstance (xs : Array Expr) (type value : Expr) : MetaM (Expr × Expr) := do
  let rec go (i : Nat) (type value : Expr) (binders : Array Expr) : MetaM (Expr × Expr) := do
    if h : i < xs.size then
      let x := xs[i]
      let xType ← inferType x
      if (← isProp xType) && (← x.fvarId!.getBinderInfo).isExplicit then
        let holds ← mkAppM ``Holds #[xType]
        withLocalDecl `holds .instImplicit holds fun hx => do
          let out ← mkAppOptM ``Holds.out #[xType, hx]
          go (i + 1) (type.replaceFVar x out) (value.replaceFVar x out) (binders.push hx)
      else go (i + 1) type value (binders.push x)
    else
      return (← mkForallFVars binders type, ← mkLambdaFVars binders value)
  go 0 type value #[]

/-- The constants `e` names outside its proofs and types: those its compiled code would call. -/
partial def dataConstants (e : Expr) : MetaM (Array Name) := do
  let found ← IO.mkRef (#[] : Array Name)
  let rec visit (e : Expr) : MetaM Unit := do
    if (← Meta.isProof e) || (← Meta.isType e) then return
    match e with
    | .const c _ => found.modify fun cs => if cs.contains c then cs else cs.push c
    | .app f a => visit f; visit a
    | .lam n t b bi => Meta.withLocalDecl n bi t fun x => visit (b.instantiate1 x)
    | .letE n t v b _ => visit v; Meta.withLetDecl n t v fun x => visit (b.instantiate1 x)
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => pure ()
  visit e
  found.get

/-- What declaring an instance leaves for the command: notation for renamed operations on a
synonym, each the notation text. -/
abbrev Notations := Array (Syntax × String)

/-- Declare the instance the instance theorem `h`, whose auxiliary theorem is `aux`, gives, with its
conclusion `conclusion` (see the module's description), and the synonym it is on if it renames an
operation. Returns the notation the synonym's operations need. -/
def declareInstance (h : Theorems.Heading) (aux : Name) (conclusion : Syntax)
    (conclusionArity : Nat) (scope : AttributeKind) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let baseName := DeclarationNames.qualify ns h.name.getId
  let notations ← liftTermElabM do
    let auxInfo ← getConstInfo aux
    let levels := auxInfo.levelParams.map mkLevelParam
    let arity ← forallTelescope auxInfo.type fun xs _ => pure xs.size
    unless conclusionArity ≤ arity do
      throwError "the instance theorem has fewer binders than its conclusion"
    -- A single axiom may itself begin with quantifiers. Keep those in its proof while
    -- opening the theorem's parameters, including generalized section parameters.
    forallBoundedTelescope auxInfo.type (some (arity - conclusionArity)) fun xs statement => do
      let a ← analyze conclusion
      let proof := mkAppN (mkConst aux levels) xs
      let conjuncts := fun (n : Nat) (i : Nat) => Relativize.conjunct proof n i
      let mut notations : Notations := #[]
      let (instName, instType, value) ← match a.subset? with
        | some (_, inSubset, inst) =>
          let classLevels := a.classType.getAppFn.constLevels!
          let clauses ← Relativize.clauses a.structName classLevels a.classType.getAppArgs
            a.carrierIndex inst inSubset (presenter a.info)
          let n := clauses.size
          let sub ← Relativize.subtypeOf inSubset
          let args ← classArgsWith a sub
          let instType := mkAppN (mkConst a.structName classLevels) args
          let indexOf (field : Name) (kind : Relativize.ClauseKind) : Option Nat :=
            clauses.findIdx? fun c => c.field == field && c.kind == kind
          let value ← Relativize.build a.structName args fun field parent? type => do
            if parent?.isSome then return none
            if ← isProp type then
              let some i := indexOf field .axiom
                | throwError "the relativization has no clause for the axiom {field}"
              return some (← Relativize.toSubtype sub inSubset type (← conjuncts n i))
            let operation ← mkProjection inst field
            let closed ← match indexOf field .closure with
              | some i => conjuncts n i
              | none => pure (mkConst ``True.intro)
            return some (← Relativize.subtypeOperation sub inSubset type operation closed)
          pure (baseName, instType, value)
        | none =>
          let own := a.classType.getAppArgs[a.carrierIndex]!
          let env ← getEnv
          let renamed := a.clause.items.filter (·.renamed env)
          -- An operation written with other notation goes on a synonym of the type.
          let carrier ← if renamed.isEmpty then pure own else do
            if own.hasFVar || own.hasMVar then
              throwErrorAt conclusion m!"a structure with renamed operations goes on a synonym of \
                {own}, which must not depend on the theorem's variables"
            let sort ← inferType own
            addDecl <| .defnDecl {
              name := baseName, levelParams := auxInfo.levelParams,
              type := sort, value := own, hints := .regular (getMaxHeight env own + 1),
              safety := .safe }
            addDeclarationRangesFromSyntax baseName h.stx h.name
            pure (mkConst baseName levels)
          let args ← classArgsWith a carrier
          let classLevels := a.classType.getAppFn.constLevels!
          let instType := mkAppN (mkConst a.structName classLevels) args
          let n := (← Relativize.axiomTypes a.structName a.classType.getAppArgs
            (dataSupply a own own (← IO.mkRef #[]))).size
          let counter ← IO.mkRef 0
          let descended ← IO.mkRef #[]
          let carrierFlags ← IO.mkRef (#[] : Array (Name × Array Bool))
          let value ← Relativize.build a.structName args fun field parent? type => do
            if parent?.isNone && (← isProp type) then
              let i ← counter.modifyGet fun i => (i, i + 1)
              return some (← conjuncts n i)
            if parent?.isNone then
              -- Which arguments of the operation are the carrier, for a renamed one's notation.
              let flags ← forallTelescopeReducing type fun ys _ => ys.mapM fun y => do
                isDefEq (← inferType y) carrier
              carrierFlags.modify (·.push (field, flags))
            dataSupply a carrier own descended field parent? type
          -- Decision 5: operations the type already carries must agree with those given.
          if renamed.isEmpty then
            for (field, type) in ← descended.get do
              if let some existing ← synthInstance? type then
                let given ← whnf (← mkProjection value field)
                unless ← isDefEq existing given do
                  let labels := a.info.operations.filter (fun op => op.leaves.any fun l =>
                    (getStructureFieldsFlattened env (type.getAppFn.constName!) false).contains l)
                    |>.map (·.label)
                  throwErrorAt conclusion m!"{own} already has {type}, and the \
                    {" and ".intercalate labels.toList} the `with` clause gives does not agree \
                    with it definitionally:{indentExpr existing}\nis not{indentExpr given}\n\
                    Rename the operation, `the {labels[0]?.getD "operation"} u ⊕ v = …`, to put \
                    the structure on a synonym of {own}"
            if let some existing ← synthInstance? instType then
              for item in a.clause.items do
                if item.definition?.isNone then continue
                for leaf in item.operation.leaves do
                  unless ← isDefEq (← mkProjection existing leaf) (← mkProjection value leaf) do
                    throwErrorAt item.ref m!"{own} is already {a.info.noun}, and the \
                      {item.operation.label} given here does not agree with its own \
                      definitionally"
          -- The renamed operations' notation: the structure's own on the synonym.
          let flags ← carrierFlags.get
          for item in renamed do
            let some (written, holes, _) := item.definition? | continue
            let pattern := written.getAtomVal
            -- An operation owned through a relation's class, as `≤` through `LE`, has no data
            -- field (`leavesOf`), so there is nothing to carry the new notation.
            let some leaf := item.operation.leaves[0]?
              | throwErrorAt item.ref m!"ArtaReader cannot rename the {item.operation.label}: its \
                  class gives it no data field to carry the new notation"
            let positions := ((flags.find? (·.1 == leaf)).map (·.2)).getD #[]
            let tokens ← ofExcept (Pattern.tokens env item.operation.pattern)
            let synonym := s!"_root_.{baseName}"
            let expansion := " ".intercalate (tokens.toList.map fun t =>
              match item.operation.holes.idxOf? t.text.toName with
              | some i =>
                let g := (holes[i]?.map (·.getId.toString)).getD t.text
                if positions[i]?.getD false then s!"(@id {synonym} {g})" else g
              | none => t.text)
            let names := holes.toList.map (·.getId)
            let shape ← (try some <$> Pattern.classify pattern names catch _ => pure none)
            let datumShape : DataShape := match shape with
              | some (.delimited parts) => .delimited parts
              | _ => .infix ((infix? pattern names).getD "")
            let datum : Datum := {
              label := item.operation.label, field := leaf, pattern := pattern,
              holes := holes.map (·.getId), type := ⟨.missing⟩, isRelation := false,
              ref := item.ref, shape := datumShape }
            let scopeWord := if scope == .scoped then "scoped " else ""
            let text := notationCommand scopeWord datum s!"(({expansion}) : {synonym})" false
            notations := notations.push (item.ref, text)
          pure (if renamed.isEmpty then baseName else baseName ++ `instance, instType, value)
      let _ := statement
      let (type, value) ← abstractInstance xs instType value
      let value ← instantiateMVars value
      let decl := Declaration.defnDecl {
        name := instName, levelParams := auxInfo.levelParams, type := type,
        value := value, hints := .abbrev, safety := .safe }
      addDecl decl
      setReducibilityStatus instName .reducible
      -- An instance whose value names a noncomputable constant (a field from an instance theorem,
      -- `scalar_field`) is noncomputable, as Lean's compiler would conclude; it is not compiled,
      -- since compiling such a value can stop Lean's compiler at an internal panic.
      let env ← getEnv
      if (← dataConstants value).any (isNoncomputable env ·) then
        modifyEnv (addNoncomputable · instName)
      else
        try compileDecl decl (logErrors := false)
        catch _ => modifyEnv (addNoncomputable · instName)
      -- An instance theorem restates a structure from operations the carrier already has, so the
      -- instances the carrier already has are tried first: otherwise `a + b` on an `RCLike F`
      -- would resolve through the restatement, and a class over Mathlib's `AddMonoid F` (such as
      -- `StarAddMonoid F`) would not be found.
      addInstance instName scope (eval_prio low)
      addDeclarationRangesFromSyntax instName h.stx h.name
      return notations
  for (ref, text) in notations do declareNotationText ref text

/-- A theorem whose conclusion is a positive `with` phrase is an instance theorem: its statement is the
auxiliary theorem `name.axioms`, proved by its proof, and the instance is built from it. -/
@[conclusion_hook withPhrase]
def instanceTheorem : Theorems.ConclusionHook := fun s => do
  let conclusion := Preamble.conclusionBody s.heading.body[1]
  if let some message := Phrases.ambiguityMessage? conclusion[6] then
    throwErrorAt conclusion message
  -- A negative conclusion denies the axioms; it cannot construct a structure instance.
  if Phrases.isNegated (Preamble.conclusionBody s.heading.body[1])[6] then
    return ← Theorems.declareStatement s
  let h := s.heading
  let auxName := axiomsName h
  let auxDeclId := mkNode ``Lean.Parser.Command.declId #[mkIdentFrom h.name auxName, mkNullNode]
  -- Instance obligations inherit the structure's actual axiom labels, in its declared order.
  let binders ← liftMacroM <| s.parameters.mapM (·.binder)
  let (labels, conclusionArity) ← runTermElabM fun _ => Term.elabBinders binders fun _ => do
    let a ← analyze s.conclusion
    let fields ← match a.subset? with
      | some (_, inSubset, inst) => do
        let clauses ← Relativize.clauses a.structName a.classType.getAppFn.constLevels!
          a.classType.getAppArgs a.carrierIndex inst inSubset (presenter a.info)
        pure (clauses.map fun clause => (clause.field, clause.proposition))
      | none => do
        let carrier := a.classType.getAppArgs[a.carrierIndex]!
        let descended ← IO.mkRef #[]
        Relativize.axiomTypes a.structName a.classType.getAppArgs
          (dataSupply a carrier carrier descended)
    let statement ← Relativize.conjunction (fields.map (·.2))
    let conclusionArity ← forallTelescope statement fun xs _ => pure xs.size
    let labels := fields.map fun (field, _) =>
      ((a.info.axiomLabels.find? (·.1 == field)).map (·.2)).getD (field.toString.splitOn "_")
    return (labels, conclusionArity)
  let (proofStart, proofStop) := match h.proof? with
    | some proof => ((proof.getPos?.getD 0).byteIdx, (proof.getTailPos?.getD 0).byteIdx)
    | none => (0, 0)
  Numbering.addLabelledStatement {
    decl := DeclarationNames.qualify (← getCurrNamespace) auxName, labels := labels, site := .conjunction,
    parameters := s.parameters.size, proofStart := proofStart, proofStop := proofStop }
  for words in labels do Numbering.addWordLabel words
  Theorems.declareStatement { s with heading := { h with declId := auxDeclId } }
  let some aux ← DeclarationNames.declarationName? auxDeclId.raw[0] | return
  declareInstance h aux s.conclusion conclusionArity (← Definitions.scopeKind)

end Arta.Structures
