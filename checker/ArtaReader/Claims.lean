import Lean.Elab.Calc
import ArtaReader.Discharge
import ArtaReader.Vocabulary
import ArtaReader.Rules
import ArtaReader.Conditions
import ArtaReader.Labels
import ArtaReader.Sentence
import ArtaReader.Reserved
import ArtaReader.TakenBounds
import ArtaReader.WrittenGoal
import ArtaReader.Binders
import ArtaReader.Names

/-!
# Claims

A claim sentence is a phrase followed by a claim. The claim is one statement, or a chain
written as a textbook displays it:

    Note w = w + 0
           = w + (v + w')
           = w'

Each link of a chain is its own obligation, with its own citations and justification;
the links combine by transitivity exactly as `calc` combines them, so `a = b ≤ c < d`
proves `a < d`.

The phrase says something about the argument: that the claim follows from what
precedes it, restates it, is easy, is known (`Arta.Word`, `Arta.claimWords`). What
it says is checked, and a failed check is an error, like any other false assertion: the
proof would still be valid, but its text would say something untrue about it.

A claim that states the current goal closes it, an equation counting as stated either
way round; otherwise it is added as `this`. A claim ending `, as desired` must state the
goal, with definitions unfolded as a reader unfolds them. For the goal "there exists t such that
φ" it may state φ of the t that the text already has: `Then φ, as desired` needs no `Take t`.
-/

namespace Arta

open Lean Meta Elab Tactic

/-- How a consequence of a claim is introduced: `which implies that` (also `which shows
that`, `which proves that`, `showing that`, `so`, `thus`, `hence`, `and hence`, `and
thus`). -/
syntax consequenceLead :=
  (&"which" (&"implies" <|> &"shows" <|> &"proves")) <|>
  &"showing" <|> &"so" <|> &"thus" <|> &"hence" <|> (&"and" (&"hence" <|> &"thus"))

/-- The witness the text names for a claim's "there exists": `, taking a = t`, as 2.6's
"Each vₖ is a linear combination of v₁, …, vₘ (to show this, set aₖ = 1 and let the other
a's equal 0)". The claim's binders before the existential are in scope in `t`. -/
syntax witness := (",")? withPosition(&"taking" ident " = " term:51)

/-- An implication between two of the conditions, which a claim's ending names: `(a) implies
(b)`. A claim of it is a label formula (`Arta.labelImplies`). -/
syntax implication := label ppSpace &"implies" label

/-- The word that joins the items of a list, which no item is. -/
def andWord : Parser.Parser := Parser.nonReservedSymbol "and"

/-- The words a cited term never takes as an argument: `and`, which joins a list's items, and the
verbs after a subject's list, `implies`, `shows`, `gives`, `means` and their plurals, so that
`h implies that q` cites `h` (`Arta.subjectReason`). -/
def citedStop : Parser.Parser :=
  andWord <|> Parser.nonReservedSymbol "implies" <|> Parser.nonReservedSymbol "imply" <|>
    Parser.nonReservedSymbol "shows" <|> Parser.nonReservedSymbol "gives" <|>
    Parser.nonReservedSymbol "give" <|> Parser.nonReservedSymbol "means" <|>
    Parser.nonReservedSymbol "mean"

/-- An argument of a cited term: Lean's (`Term.argument`), unless it is a word that ends the
term (`citedStop`). -/
def citedArgument : Parser.Parser :=
  Parser.notFollowedBy citedStop "`and` or a subject's verb" >> Lean.Parser.Term.argument

/-- Read a term a reason cites, `h`, `h x`, `3.21`, `‹p›`, `(h 1).symm`: as Lean reads an
application, except that no argument is the word `and`, so that `X and Y` is a list of two. The
node is Lean's own, an application or its head. -/
def citedTermFn : Parser.ParserFn := fun c s =>
  let iniSz := s.stackSize
  -- A lead or a reason word, as `Then` or `Thus`, is that word, never a cited name: a subject's
  -- list (`Arta.subjectReason`) would otherwise read `Thus 7.1 implies that` as the citation
  -- of `Thus 7.1`, longer than the reason word `Thus`.
  if beginsLeadOrReasonWord c s then s.mkError "a result or a fact" else
  let s := (Parser.notFollowedBy andWord "`and`" >> Parser.termParser Parser.maxPrec).fn c s
  if s.hasError then s else
  -- Each argument atomic: one that begins a word formula, as `for` in `(b) for t` does, and then
  -- fails, reads nothing, so that the longer item it is part of is the one read.
  let s := (Parser.many (Parser.atomic citedArgument)).fn c s
  if s.hasError then s
  else if s.stxStack.back.getNumArgs == 0 then s.popSyntax
  else s.mkNode ``Lean.Parser.Term.app iniSz

/-- A term a reason cites (`citedTermFn`). -/
def citedTermParser : Parser.Parser := { fn := citedTermFn }

/-- A cited term prints as a term. -/
@[combinator_formatter citedTermParser] def citedTermParser.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `term

/-- A cited term parenthesizes as a term. -/
@[combinator_parenthesizer citedTermParser]
def citedTermParser.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `term 0


/-! ## What reasons cite (G6's `CitedList`) -/

/-- The keyword a non-reserved alternative matched, such as `definition`: the parser wraps
it in a node of kind `token.definition`. -/
def keywordOf (stx : Syntax) : Option String :=
  if stx.isAtom then some stx.getAtomVal
  else if stx.getKind.getPrefix == `token then some (stx.getKind.componentsRev.head?.map toString |>.getD "")
  else none

/-- The words that begin a clause of a claim, after its comma or its `and`: a consequence
(`consequenceLead`), a witness (`taking`), a link's reason (`since`), the naming clause's `call
this` (or `call it`), and the endings (`claimEnding`). No item of a cited list after the first
begins with one (`citedList`). -/
syntax clauseOpener :=
  consequenceLead <|> &"taking" <|> &"since" <|> (&"call" (&"this" <|> &"it")) <|>
  (&"as" &"desired") <|> (&"a" &"contradiction") <|> (&"which" &"contradicts") <|>
  &"contradicting" <|> (&"completing" &"the" &"proof") <|> (&"proving" &"that")

/-- What a reason before a move cites, as prose lists it (G6's `CitedList`): `X`, `X and Y`, `X,
Y, and Z`. Several items need the `and`, so that the comma after the list, `By X, q`, is never
read as joining another item. No item after the first begins a claim's clause (`clauseOpener`),
so that in `By X, p, and call this h` the list is `X`, the claim `p` and the clause names it,
where `, p, and call this h` would otherwise read as the list's Oxford comma and a third item
`call this h`, an application; and `q using h, and call this k` names `q`. -/
syntax citedList := arta_cited
  (atomic((atomic(", " notFollowedBy(clauseOpener) arta_cited))* (",")? &"and"
    notFollowedBy(clauseOpener) arta_cited))?

/-- The word an item of a list asserts, where it cites no result but says what the claim is:
`definition` (`By definition`), `assumption` and `hypothesis` (recall), `this` (the latest fact)
and `the equation above` (the latest equation). Every reader of a cited list reads the items so:
the elaborator (`readReasons`), the validator and the translator. -/
def citedWord? (item : Syntax) : Option Word :=
  if item.getKind == `Arta.citedThis then some .latest
  else if item.getKind == `Arta.citedEquationAbove then some .equation
  else match keywordOf item with
    | some "definition" => some .definition
    | some "assumption" | some "hypothesis" => some .recall
    | _ => none

/-- A reason a cited list gives (`citedRuns`): a word, the item at `index`; or the results at
`indices`, cited together. -/
inductive CitedRun where
  | word (index : Nat) (word : Word)
  | results (indices : Array Nat)

/-- A cited list of several items, as the reasons it gives, in order: each word (`citedWord?`) a
reason of its own, and each run of the items between the words one citation, `this` among them the
fact named `this`. A list without words is one citation. The one split of a list that mixes words
and results: the certificate's translator and tokenizer read it so, as the elaborator reads each item (`readReasons`). -/
def citedRuns (items : Array Syntax) : Array CitedRun := Id.run do
  let mut runs := #[]
  let mut results := #[]
  for i in [:items.size] do
    match citedWord? items[i]! with
    | some w =>
      if items[i]!.getKind == `Arta.citedThis then results := results.push i
      else
        unless results.isEmpty do runs := runs.push (.results results)
        results := #[]
        runs := runs.push (.word i w)
    | none => results := results.push i
  unless results.isEmpty do runs := runs.push (.results results)
  return runs

/-- An item of a list, as the grammars that cite read it: the term of `citedTerm`, the keyword of
`citedWord`, the node of each other `arta_cited` form. -/
def citedItemOf (item : Syntax) : Syntax :=
  if item.getKind == `Arta.citedTerm then item[0]
  else if item.getKind == `Arta.citedWord then item[0]
  else if (`Arta).isPrefixOf item.getKind && item.getNumArgs == 1 &&
      [`Arta.citedInduction, `Arta.citedInductions, `Arta.citedClaimHypothesis,
        `Arta.citedDefinition, `Arta.citedDefinitions].contains item.getKind then item[0]
  else item

/-- The names of a `definedNames` list, `f, g, and h`, in order, each an identifier, with the words
between each two: a comma, `and`, or both. -/
def definedNamesParts (names : Syntax) : Array Syntax × Array (Array Syntax) :=
  let first := names[0][0]
  let tail := names[1]
  if tail.getNumArgs == 0 then (#[first], #[]) else
    let middle := tail[0].getArgs
    let items := #[first] ++ middle.map (·[1][0]) ++ #[tail[3][0]]
    let separators := middle.map (#[·[0]]) ++ #[#[tail[1], tail[2]]]
    (items, separators)

/-- An item as each definition it cites: `the definitions of f and g` as `the definition of f`
and `the definition of g`, each a `definitionOf` node over the source's own words; any other item
itself. What the elaborator and the validator resolve and check the use of, one definition at a
time; the translator and the tokenizer read the item as written. -/
def citedDefinitionsOf (item : Syntax) : Array Syntax :=
  if item.getKind == `Arta.definitionsOf then
    (definedNamesParts item[3]).1.map fun n =>
      mkNode `Arta.definitionOf #[item[0], item[1], item[2], n]
  else #[item]

/-- The items of a `citedList` as written, in order, as `citedItemOf` reads them, with the words
between each two: a comma, `and`, or both. -/
def citedListParts (list : Syntax) : Array Syntax × Array (Array Syntax) :=
  let first := list[0]
  let tail := list[1]
  if tail.getNumArgs == 0 then (#[citedItemOf first], #[]) else
    let middle := tail[0].getArgs
    let items := #[first] ++ middle.map (·[1]) ++ #[tail[3]]
    let separators := middle.map (#[·[0]]) ++ #[#[tail[1], tail[2]]]
    (items.map citedItemOf, separators)

/-- The items a `citedList` cites (`citedListParts`), each definition of `the definitions of f
and g` an item of its own (`citedDefinitionsOf`). -/
def citedListItems (list : Syntax) : Array Syntax :=
  (citedListParts list).1.flatMap citedDefinitionsOf

/-- An item written after a complete list, as a Lean list writes its items, `X, Y, Z` or `X and Y
and Z`, where a list ends its form (`contradicted`, `The desired result follows from`): read, so that
it is refused with the list written as prose (`refuseListedAfter`). -/
syntax citedListExtra := atomic(((", " (&"and")?) <|> &"and") notFollowedBy(consequenceLead)
  arta_cited)

/-- The items of a list a form ends with, `citedList` then its `citedListExtra`s: the list's, then
each extra's. -/
def finalListItems (list : Syntax) (extras : Array Syntax) : Array Syntax :=
  citedListItems list ++ extras.flatMap fun e => citedDefinitionsOf (citedItemOf e[1])

/-- A list a form ends with, written as Lean writes a list, `X, Y, Z` or `X and Y and Z`, refused
with the list as prose writes it, `X, Y, and Z` (G6's `CitedList`), which the development tool
writes in its place. `list` is the `citedList`, `extras` the items after it. -/
def refuseListedAfter {m : Type → Type} [Monad m] [MonadError m] [MonadFileMap m]
    (list : Syntax) (extras : Array Syntax) : m Unit := do
  if extras.isEmpty then return
  let source := (← getFileMap).source
  let items := (citedListParts list).1.map (sourceText source ·) ++
    extras.map fun e => sourceText source e[1]
  let items := items.map (·.trimAscii.toString)
  let prose := match items.toList with
    | [a, b] => s!"{a} and {b}"
    | _ => ", ".intercalate items.pop.toList ++ s!", and {items.back!}"
  let some start := list.getPos? | return
  let some stop := extras.back!.getTailPos? | return
  let written := (String.Pos.Raw.extract source start stop)
  throwErrorAt (mkNullNode (#[list] ++ extras)) m!"`{written}` is no longer a form of ArtaReader, \
    a list written as Lean writes one: write `{prose}`"

/-- The `using` list's items as written, before `citedItemOf`: the list's, then each item written
after it as Lean writes a list. -/
def usingRawItems (c : Syntax) : Array Syntax :=
  let list := c[2]
  let tail := list[1]
  let listed := if tail.getNumArgs == 0 then #[list[0]] else
    #[list[0]] ++ tail[0].getArgs.map (·[1]) ++ #[tail[3]]
  listed ++ c[3].getArgs.map (·[1])

/-- The kinds of the items a `using` list cites: a term, a label, and `this`. -/
def usingItemKinds : List SyntaxNodeKind := [`Arta.citedTerm, `Arta.labelCited, `Arta.citedThis]

/-- What a `using` list's item cites: the term of a cited term, a label as written, and for `this`
the fact so named, as Lean names it. -/
def usingItemTerm (item : Syntax) : Syntax :=
  if item.getKind == `Arta.citedThis then mkIdentFrom item `this else citedItemOf item

/-- The items of a `citation`'s list as written, the items after it as Lean writes a list among
them, each as `usingItemTerm` reads it, with the words between each two (`citedListParts`). -/
def usingListParts (c : Syntax) : Array Syntax × Array (Array Syntax) :=
  ((usingRawItems c).map usingItemTerm, (citedListParts c[2]).2 ++ c[3].getArgs.map (#[·[0]]))

/-- The terms a `using` list cites: its items of the kinds it cites (`usingItemKinds`), as
`usingItemTerm` reads them; any other is refused (`checkUsingList`). -/
def usingItems (c : Syntax) : Array Syntax :=
  ((usingRawItems c).filter (usingItemKinds.contains ·.getKind)).map usingItemTerm

/-- Refuse, without ending the proof, what a `citation` group writes that is no longer ArtaReader:
a list written as Lean writes one, `using X, Y`, with the list as prose writes it, `using X and Y`
or `using X, Y and Z`, which the development tool --check forms` writes in its
place; and an item that says what the claim is, rather than citing a result or a fact, with the
reason to write instead. Each refusal is logged, so that one reading reports every list. -/
def checkUsingList {m : Type → Type} [Monad m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadFileMap m] (group : Syntax) : m Unit := do
  if group.getNumArgs == 0 then return
  let c := group[0]
  for item in usingRawItems c do
    unless usingItemKinds.contains item.getKind do
      let written := (item.reprint.getD "").trimAscii.toString
      logErrorAt item m!"`using {written}`: `using` cites results and facts, which the \
        justification uses; `{written}` says what the claim is, a reason before it: write \
        `By {written}, …`"
  let extras := c[3].getArgs
  if extras.isEmpty then return
  let source := (← getFileMap).source
  let raw := usingRawItems c
  let some start := c[2].getPos? | return
  let some stop := extras.back!.getTailPos? | return
  let written := String.Pos.Raw.extract source start stop
  -- The prose list keeps the source's line breaks: each separator is a comma, the last `and`,
  -- followed by the line break and indentation the source has after it, or by a space.
  let separator (before after : Syntax) (last : Bool) : String := Id.run do
    let (some s, some e) := (before.getTailPos?, after.getPos?) | return if last then " and " else ", "
    let between := String.Pos.Raw.extract source s e
    let breakAt := between.toList.findIdx? (· == '\n')
    let gap := match breakAt with
      | some i => String.ofList (between.toList.drop i)
      | none => " "
    return (if last then " and" else ",") ++ gap
  let mut prose := (sourceText source raw[0]!).trimAscii.toString
  for i in [1:raw.size] do
    prose := prose ++ separator raw[i-1]! raw[i]! (i + 1 == raw.size) ++
      (sourceText source raw[i]!).trimAscii.toString
  logErrorAt (mkNullNode (#[c[2]] ++ extras)) m!"`{written}` is no longer a form of ArtaReader, a \
    `using` list written as Lean writes one: write `{prose}`"

/-- What a claim contradicts, `This contradicts X`, `, which contradicts X`: what a reason cites,
one `citedList` (G6), `X`, `X and Y`, `X, Y, and Z`, `the definition of f`; items written after
it as Lean writes a list are read to be refused (`citedListExtra`). -/
syntax contradicted := citedList (citedListExtra)*

/-- What `The desired result follows from X` cites: one `citedList` (G6), as `contradicted`. -/
syntax followedFrom := citedList (citedListExtra)*

/-- The items a `contradicted` names, in order (`finalListItems`), each as the term the
contradiction is with: `the definition of f`, the definition `f`. -/
def contradictedTerms (stx : Syntax) : Array Syntax :=
  (finalListItems stx[0] stx[1].getArgs).map fun item =>
    if item.getKind == `Arta.definitionOf then item[3] else item

/-- A hypothesis's name as a phrase, `the positivity hypothesis`: one or more lowercase words
between `the` and `hypothesis` (`Numbering.hypothesisPhrase?`). -/
syntax hypothesisPhrase := &"the" (notFollowedBy(&"hypothesis") ident)+ &"hypothesis"

/-- The clause that names a hypothesis or a fact in prose, `, and call this h` or `, and call this
the positivity hypothesis`: the hypothesis is `h`, or the identifier ArtaReader
makes of the phrase, which later sentences cite as the text names it, `By h, …`, `By the
positivity hypothesis, …`. -/
syntax namingClause := ", " &"and" &"call" (&"this" <|> &"it") (atomic(hypothesisPhrase) <|> ident)

/-- Refuse a naming clause that says `it`: "it" attaches to the nearest noun, as the `x` of `where
f 0 = some x`, where "this" names the statement just made. -/
def checkNamingWord (clause : Syntax) : MetaM Unit := do
  let word := clause[3]
  let atom := if word.isAtom then word else word[0]
  let said := if atom.isAtom then atom.getAtomVal.trimAscii.toString else ""
  if said == "it" then
    throwErrorAt word m!"write `, and call this {(clause[4].reprint.getD "").trimAscii}`: \"this\" names the \
      statement just made, where \"it\" would attach to its nearest noun"

/-- The words of a `hypothesisPhrase`. -/
def phraseWordsOf (phrase : Syntax) : List String := Id.run do
  let mut words := #[]
  for x in phrase[1].topDown do
    if x.isIdent then words := words.push x.getId.toString
  return words.toList

/-- The name a naming clause gives, the identifier ArtaReader makes of a phrase; an error for a phrase
that names nothing it may (`Numbering.phraseFailure?`). -/
def namedHypothesis (named : Syntax) : MetaM Name := do
  if named.getKind == ``hypothesisPhrase then
    let words := phraseWordsOf named
    if let some why := Numbering.phraseFailure? words then throwErrorAt named why
    return Numbering.phraseIdentifier words
  -- `this`, `ih` and `ihx` are ArtaReader's names inside justifications (`ArtaReader.Hygiene`).
  Hygiene.checkChosenName named named.getId
  return named.getId

/-- How a claim may end: its fact named, `, and call this hlen`, the clause in the ending's place
; `, as desired` (or `as required`, `as claimed`), stating the
goal; `, a contradiction`, which closes the goal from the claim; `, which contradicts X` (also
`, contradicting X`), a contradiction between the claim and `X`, a fact or result, which it
must use; `, completing the proof`, stating the goal and leaving none; `, completing the proof
of (a)`, stating the goal and leaving none of part (a); or `, proving that (a) implies (b)`
(also `completing the proof that`), concluding the implication from condition (a) that is
open with condition (b), which the claim states. -/
syntax claimEnding := ", " ((&"and" &"call" (&"this" <|> &"it") (atomic(hypothesisPhrase) <|> ident)) <|>
  (&"as" &"desired") <|>
  (&"a" &"contradiction") <|>
  (&"which" &"contradicts" contradicted) <|> (&"contradicting" contradicted) <|>
  (&"completing" &"the" &"proof" ((&"that" implication) <|> (&"of" label))?) <|>
  (&"proving" &"that" implication))

/-- An item written after a `using` list as Lean writes a list, `using X, Y` or `using X and Y
and Z`: read, so that it is refused with the list as prose writes it (`checkUsingList`). Only the
old form needs the words it stops at, an ending (`, as desired`, a naming clause), a
consequence, a witness and a link's reason (`q using h, so r`): the prose list ends at its final `and Z`. -/
syntax usingListExtra := atomic(notFollowedBy(claimEnding) ((", " (&"and")?) <|> &"and")
  notFollowedBy(consequenceLead <|> &"taking" <|> &"since") arta_cited)

/-- The results a claim cites, optionally after a comma: `using X`, `using X and Y`, `using X,
Y and Z`, the list every reason cites. Each item is a name, a
number such as `3.21` in a book that numbers its results, a hypothesis named as a phrase, a label,
an instance `h x`, or `this`, the fact so named; the list's words that assert what the claim is,
as `definition`, are a reason's, `By definition, q`. -/
syntax citation := withPosition((",")? " using " citedList (usingListExtra)*)

/-- `e` as a proposition: a `Bool` as the proposition that it is `true`, as Lean coerces it in
a statement; anything else as it is. -/
def asProposition (e : Expr) : MetaM Expr := do
  if (← whnfR (← inferType e)).isConstOf ``Bool then return ← mkEq e (mkConst ``Bool.true)
  return e

/-- `x`, reasoning classically, as a textbook does: `Classical.propDecidable` an instance of low
priority, as `open Classical` scopes it in, so that a formula needing a decision nothing else
gives, as `Pi.single a 1` needs `DecidableEq α`, has the classical one, while an instance in
scope still wins. The text's formulas and terms elaborate so, in the elaborator and the
validator alike, as justifications do. -/
def classically {α : Type} {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m]
    [MonadLiftT MetaM m] (x : m α) : m α := do
  modifyEnv Meta.instanceExtension.pushScope
  -- As Lean's `classical` adds it, but the metavariables its key is computed with discarded,
  -- so that the text's are numbered as they would be without it.
  (do
    let mctx ← getMCtx
    Meta.addInstance ``Classical.propDecidable .local 10
    setMCtx mctx : MetaM Unit)
  try x finally modifyEnv Meta.instanceExtension.popScope

/-- `stx`, a proposition the text states, elaborated as one: a `Bool` is read as the
proposition that it is `true`, as Lean reads `b` in a statement. -/
def elabProposition (stx : Syntax) : Tactic.TacticM Expr := do
  asProposition (← instantiateMVars (← classically (elabTerm stx (some (mkSort .zero)))))

/-- The relations Lean itself declares between two terms at the precedence of the comparisons,
which `isRelationIn` need not test. -/
def leanRelations : List String :=
  ["=", "≠", "≤", "<", "≥", ">", "∈", "∉", "⊆", "⊂", "⊇", "⊃", "∣"]

/-- Check the actual infix in the reader's environment, including its precedence
relative to addition and conjunction. -/
def hasRelationPrecedence (env : Environment) (rel : String) : Bool :=
  !rel.isEmpty && rel.all (fun c => !c.isAlphanum && c != '_' && c != '(' && c != '[' &&
      c != '{' && c != '⟨') &&
    match Parser.runParserCategory env `term s!"artaLeft {rel} artaRight" with
    | .error _ => false
    | .ok stx =>
      let kind := stx.getKind
      stx.getNumArgs == 3 && stx[1].isAtom && stx[1].getAtomVal.trimAscii.toString == rel &&
        -- Looser than `+`: the right side takes a sum whole.
        (match Parser.runParserCategory env `term s!"artaLeft {rel} artaRight + artaThird" with
          | .ok top => top.getKind == kind && top[0].isIdent
          | .error _ => false) &&
        -- Tighter than `∧`: a conjunction takes the relation whole.
        (match Parser.runParserCategory env `term s!"artaLeft {rel} artaRight ∧ artaThird" with
          | .ok top => top.getKind != kind && top[0].getKind == kind
          | .error _ => false)

/-- Whether `rel` is a relation in `env`, one a chain may use and a claim's range may bound by
: `↔`, or a symbol that a
notation in scope writes between two terms at the precedence of the comparisons, looser than `+`
and tighter than `∧`, so that `a rel b + c` is `a rel (b + c)` and `a rel b ∧ c` is `(a rel b) ∧ c`,
as `=`, `≤`, `∈`, `∣`, `⊇` and every relation a library declares so. Lean's `calc` chains any of
these through their `Trans` instances, and so does a chain (`mkChain`); whether two relations chain
is the elaborator's question, not the grammar's. An operation, `+` or `∘`, binds tighter than `+`
or as tight, and a connective, `∧` or `→`, looser than `∧`: neither is a relation. -/
def isRelationIn (env : Environment) (rel : String) : Bool :=
  rel == "↔" || leanRelations.contains rel || hasRelationPrecedence env rel

/-- Whether `stx` is a relation a chain may continue in `env`, as `a = b` or `a ∣ b`
(`isRelationIn`). -/
def isChainRelationIn (env : Environment) (stx : Syntax) : Bool :=
  stx.getNumArgs == 3 && stx[1].isAtom && isRelationIn env stx[1].getAtomVal.trimAscii.toString

/-- Read a relation a chain continues by (`isRelationIn`), other than `↔`, whose operand
`iffStep` reads at its own precedence: the atom of its symbol. -/
def chainRelationFn : Parser.ParserFn := fun c s =>
  let start := s.pos
  let read := Parser.tokenFn [] c s
  if read.hasError then s.mkErrorAt "a relation" start else
  match read.stxStack.back with
  | .atom _ val =>
    let rel := val.trimAscii.toString
    if rel != "↔" && isRelationIn c.env rel then read else s.mkErrorAt "a relation" start
  | _ => s.mkErrorAt "a relation" start

/-- A relation a chain continues by, or a claim's range bounds by (`chainRelationFn`). -/
def chainRelation : Parser.Parser := { fn := chainRelationFn }

/-- A relation prints as its atom. -/
@[combinator_formatter chainRelation] def chainRelation.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous

/-- A relation parenthesizes as a token. -/
@[combinator_parenthesizer chainRelation] def chainRelation.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] chainRelation

/-- The body `s` of a chain's head `∀ xs, s`, under any nesting of `∀`, when `s` is a relation the
chain continues, as `a n ≤ b n` in `Then ∀ n, a n ≤ b n` then `≤ c n`: the chain is under `xs`,
every link seeing them. `∀ n ∈ S, s` too. -/
partial def forallBody? (env : Environment) (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Term.forall || stx.getKind == `Lean.«term∀__,_» then
    let body := stx[4]
    if isChainRelationIn env body then some body else forallBody? env body
  else none

/-- The words that begin a consequence on its own line, shared from `Layout.consequenceLeads`. -/
def consequenceLeads : List String :=
  Layout.consequenceLeads

/-- Whether a later line of code of a claim begins one of the claim's later parts, before which
a formula ends: a consequence (with a consequence's lead, as `which implies`), a witness
(`taking`), a justification (`:=`), or, where `links` is set, a link of a chain (with a chain's
relation). -/
def beginsPart (env : Environment) (links : Bool) (line : Layout.Line) : Bool :=
  let first := line.words.head?.getD ""
  (links && first != "↔" && isRelationIn env first) || (links && first == "↔") ||
    first == "taking" || first == ":=" ||
    consequenceLeads.any fun lead => (lead.splitOn " ").isPrefixOf line.words

/-- Where a formula that begins at `start` ends by ArtaReader's layout, failing explicitly if the
100,000-token scan limit is exhausted with input pending. -/
def formulaEndChecked (c : Parser.ParserContext) (s : Parser.ParserState) (links : Bool)
    (start : String.Pos.Raw) (skip : Nat := 0) : Except String String.Pos.Raw := do
  let column := Layout.blockColumn c start
  let lines ← Layout.linesAfterChecked c s start c.endPos (·.column ≤ column)
  let mut skipped := 0
  for line in lines do
    -- A line inside a bracket still open continues its term, whatever it begins with, as
    -- `(∀ n, f n` then `= n)`.
    let inside := Layout.bracketDepth c s start line.begins > 0
    let link := links && !inside && isRelationIn c.env (line.words.head?.getD "")
    -- An equivalence takes the entire preceding proposition as its left
    -- operand. Keep that boundary even when the proposition is a quantifier.
    if link && line.words.head? != some "↔" && skipped < skip then
      skipped := skipped + 1
    else if line.column ≤ column || (!inside && beginsPart c.env links line) then
      return line.begins
  return c.endPos

/-- Where a formula that begins at `start` ends by ArtaReader's layout: before the first later line
of code that begins a later part of its claim (`beginsPart`), the first `skip` of a chain's
links excepted, or that is at or left of its block's column; else where the input Lean is given
ends, its sentence's end (`sentence`). -/
def formulaEnd (c : Parser.ParserContext) (s : Parser.ParserState) (links : Bool)
    (start : String.Pos.Raw) (skip : Nat := 0) : String.Pos.Raw :=
  (formulaEndChecked c s links start skip).toOption.getD c.endPos

/-- `p`, read only as far as ArtaReader's layout lets a formula go (`formulaEndChecked`), with
`links` as `formulaEndChecked` has it: with no justification between them, a notation that can
continue would otherwise take what follows for part of the formula, as `v ∈ V = 0` is `v ∈ (V = 0)`
to Lean. With `head`, `p` reads a chain's first link, and if that is not a relation by the line
where the next link would begin, as in "Then ⟪Tv, v⟫ / = …" with every relation on its own line,
that line is its own and the next link's begins later. Each reading resets the parser cache, which
does not key on where the input ends. What a point at the formula's end means is asked of its
sentence (`Points.refusal?`). -/
def boundedFn (links head : Bool) (p : Parser.Parser) : Parser.ParserFn := fun c s =>
  let within (skip : Nat) : Parser.ParserState :=
    if c.quotDepth > 0 then p.fn c s else
    match formulaEndChecked c s links s.pos skip with
    | .error msg => s.mkUnexpectedErrorAt msg s.pos
    | .ok stop => Parser.withResetCacheFn p.fn (Layout.contextUpTo c stop) s
  let first := within 0
  let relation (stx : Syntax) := isChainRelationIn c.env stx || (forallBody? c.env stx).isSome
  if head && !first.hasError && !relation first.stxStack.back then within 1 else first

/-- `p`, a formula of a sentence, bounded by ArtaReader's layout (`boundedFn`). With `links`, it
also ends before a chain's next link. -/
def bounded (links : Bool) (p : Parser.Parser) : Parser.Parser :=
  { p with fn := boundedFn links false p }

/-- `bounded links p` prints as `p` does. -/
@[combinator_formatter bounded] def bounded.formatter (_ : Bool) (p : PrettyPrinter.Formatter) :
    PrettyPrinter.Formatter := p

/-- `bounded links p` parenthesizes as `p` does. -/
@[combinator_parenthesizer bounded] def bounded.parenthesizer (_ : Bool)
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- `p`, a chain's first link, bounded as `bounded true p` is, its first relation line its own
where it is not yet a relation (`boundedFn`). -/
def boundedHead (p : Parser.Parser) : Parser.Parser :=
  { p with fn := boundedFn true true p }

/-- `boundedHead p` prints as `p` does. -/
@[combinator_formatter boundedHead] def boundedHead.formatter (p : PrettyPrinter.Formatter) :
    PrettyPrinter.Formatter := p

/-- `boundedHead p` parenthesizes as `p` does. -/
@[combinator_parenthesizer boundedHead] def boundedHead.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- `p`, the last formula before the block a sentence opens, as a definition's construction
does: it ends before the block, the least indented of the sentence's later lines, its own
continuation lines being indented more deeply, as in
"Define p to be the unique q ∈ (ℕ × ℕ) such that q.1 = 3 ∧ / q.2 = 4" followed by the block. Where
the sentence is read without its block, to see what a point of it means (`Points.trialOption`), it
takes every line. -/
def beforeBlockFn (p : Parser.Parser) : Parser.ParserFn := fun c s =>
  if c.options.getBool Points.trialOption then p.fn c s else
  let lines := Layout.linesAfter c s s.pos c.endPos
  match lines.foldl (fun least line => some (min (least.getD line.column) line.column)) none with
  | none => p.fn c s
  | some column =>
    let stop := ((lines.find? (·.column == column)).map (·.begins)).getD c.endPos
    if h : stop ≤ c.inputString.rawEndPos then p.fn (c.setEndPos stop h) s else p.fn c s

/-- `p`, bounded before the block that follows it (`beforeBlockFn`). -/
def beforeBlock (p : Parser.Parser) : Parser.Parser :=
  { p with fn := beforeBlockFn p }

/-- `beforeBlock p` prints as `p` does. -/
@[combinator_formatter beforeBlock] def beforeBlock.formatter (p : PrettyPrinter.Formatter) :
    PrettyPrinter.Formatter := p

/-- `beforeBlock p` parenthesizes as `p` does. -/
@[combinator_parenthesizer beforeBlock] def beforeBlock.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- The formula that heads a block: a term, ending before the block (`beforeBlock`). -/
@[run_parser_attribute_hooks] def blockHead : Parser.Parser :=
  beforeBlock (Parser.termParser 0)

/-- The formula that heads a block and may be named, `We claim that p, and call this h`: a term
ending before the block and before `, and call this` (`namedTerm`). -/
@[run_parser_attribute_hooks] def namedBlockHead : Parser.Parser :=
  beforeBlock namedTerm

/-- A formula of a sentence: a term, bounded by ArtaReader's rules (`bounded`). -/
@[run_parser_attribute_hooks] def formula : Parser.Parser :=
  bounded false (Parser.termParser 0)

/-- A claim's statement: a term that stops before `for`, which begins its range rather than
Lean's `for x in xs do`, bounded as a claim is, before its chain's next link too. -/
@[run_parser_attribute_hooks] def claimTerm : Parser.Parser :=
  boundedHead (Parser.withForbidden "for" (Parser.termParser 0))

/-- A formula that stops before `for`, as a substitution's replacement does in
"Substituting x + 1 for y". -/
@[run_parser_attribute_hooks] def formulaBeforeFor : Parser.Parser :=
  bounded false (Parser.withForbidden "for" (Parser.termParser 0))

/-- A chain link's operand, parsed above the precedence of relations, stopping before
`for`. -/
@[run_parser_attribute_hooks] def claimOperand : Parser.Parser :=
  bounded true (Parser.withForbidden "for" (Parser.termParser 51))

/-- A link of a chain of equivalences: an operand above the precedence of `↔`. -/
@[run_parser_attribute_hooks] def iffOperand : Parser.Parser :=
  bounded true (Parser.withForbidden "for" (Parser.termParser 21))

/-- The right side of a claim's range of one name, above the precedence of relations. It ends before
`and` and `such that`, as a binding's set does (`Preamble.statementTerm`), and neither follows it: a
range that goes on so is read by the binder grammar (`rangeBinders`). -/
@[run_parser_attribute_hooks] def rangeSide : Parser.Parser :=
  bounded true (Preamble.bounded (some .statement) (Parser.termParser 51) >>
    Parser.notFollowedBy (Parser.nonReservedSymbol "and" <|> Parser.nonReservedSymbol "such")
      "more of the range")

/-- What a term in the place of a range's name is told. -/
def rangeBindsNames : String :=
  "`for every` binds names, and a term stands here: list its names, then what they satisfy, as in \
    `for all x, y ∈ ℕ such that (x, y) ≠ (0, 0)`"

/-- `p`, a range's binding: a bracket in a name's place, as the pair of `for every (x, y) ∈ S`, is
refused there (`rangeBindsNames`). -/
def namesOnlyFn (p : Parser.ParserFn) : Parser.ParserFn := fun c s =>
  let read := p c s
  let opens := !c.atEnd read.pos && "([{⟨".contains (String.Pos.Raw.get c.inputString read.pos)
  if read.hasError && opens then { read with errorMsg := some { unexpected := rangeBindsNames } }
  else read

/-- `p`, a range's binding, which binds names (`namesOnlyFn`). -/
def namesOnly (p : Parser.Parser) : Parser.Parser :=
  { p with fn := namesOnlyFn p.fn }

/-- `namesOnly p` prints as `p` does. -/
@[combinator_formatter namesOnly] def namesOnly.formatter (p : PrettyPrinter.Formatter) :
    PrettyPrinter.Formatter := p

/-- `namesOnly p` parenthesizes as `p` does. -/
@[combinator_parenthesizer namesOnly] def namesOnly.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- A claim's range by the binder grammar (`Binders.binders`): a category, so that `rangeBinders`
can bound it. -/
declare_syntax_cat arta_range (behavior := both)
@[inherit_doc Parser.Category.arta_range]
syntax (name := bindersRange) Arta.Binders.binders : arta_range

/-- A claim's range by the binder grammar, before the chain's next link, as `rangeSide` ends. -/
@[run_parser_attribute_hooks] def rangeBinders : Parser.Parser :=
  bounded true (namesOnly (Parser.categoryParser `arta_range 0))

/-- `p`, a justification, read only to its grammar-defined layout end (`Layout.boundedEndChecked`),
before the first later line of code indented no more than its `:=` (saved in `c.savedPos?`), as the
next link of a chain and the next sentence are. Shares `Layout.boundedEndChecked` with
`Layout.justificationEndAtChecked` so grammar and period refusal always agree on the bound. -/
def boundedJustificationFn (p : Parser.Parser) : Parser.ParserFn := fun c s =>
  if c.quotDepth > 0 then p.fn c s else
  match Layout.boundedEndChecked c s s.pos with
  | .error msg => s.mkUnexpectedErrorAt msg s.pos
  | .ok stop =>
    if h : stop ≤ c.inputString.rawEndPos then
      Parser.withResetCacheFn p.fn (c.setEndPos stop h) s
    else p.fn c s

/-- `p`, a justification, bounded by its lines (`boundedJustificationFn`). -/
def boundedJustification (p : Parser.Parser) : Parser.Parser :=
  { p with fn := boundedJustificationFn p }

/-- `boundedJustification p` prints as `p` does. -/
@[combinator_formatter boundedJustification] def boundedJustification.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `boundedJustification p` parenthesizes as `p` does. -/
@[combinator_parenthesizer boundedJustification] def boundedJustification.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- The term of a justification, any term, bounded by its lines. -/
@[run_parser_attribute_hooks] def justificationBody : Parser.Parser :=
  boundedJustification (Parser.termParser 0)

/--
A justification, `:= j`: any term, as `h`, `this ▸ h`, or a `by` block. A line indented no
more than its `:=` does not continue it (`boundedJustificationFn`), so that a consequence on
the next line, `which implies that q`, is not read as an argument, nor the next link of a
chain, `= 0`, as part of the justification, as `h = 0` or, at the end of a `by` block, as
`linear_combination e = 0`; the sentence's own column keeps the next sentence out. A chain
whose next link is indented more deeply than the `:=` before it is therefore an error: lay
a chain out with each justification to the right of its relation.
-/
syntax justification := withPosition(" := " justificationBody)

/-- The hypothesis of `If p, then q`, a formula: it ends before `such that` or `and` outside
brackets (`StopSlot.hypothesis`) where what precedes reads, so that `If x ∈ S such that p, then q`
and `If x ∈ S and y > 0, then q` are bindings (`Arta.ifBinding`), and `If there exists x such
that p, then q` keeps the words of its formula. -/
@[run_parser_attribute_hooks] def ifFormula : Parser.Parser :=
  Preamble.bounded (some .hypothesis) formula

/-- Several variables in one type or set: "If u, w ∈ V". -/
syntax ranging := ident ("," ident)+ " ∈ " withPosition(ifFormula)

/-- The separators of a `sepBy` node: its odd children. -/
def oddArgs (stx : Syntax) : Array Syntax :=
  (Array.range (stx.getNumArgs / 2)).map fun i => stx[2 * i + 1]

/-- The relation a claim's range states of its variable: `∈`, `∉`, `≥`, `>`, `≤`, `<`, `≠`,
`⊆`, `⊂`. -/
syntax rangeRelation := chainRelation

/-- A claim's range, after its statement: `for every v ∈ V` (also `for all`, `for each`, and the
relations of `rangeRelation`, as `for every A ⊆ S`): the claim holds for every such `v`, as "If v ∈
V, then …" says. Its right side is parsed above the precedence of `=`, as a chain's operands are, so
that the next link of a chain, `= 0` on the next line, is not read as part of it, as it would be in
Lean's own `v ∈ V = 0`, which is `v ∈ (V = 0)`. Any other binding of the binder grammar
(`ArtaReader.Binders`) is a range too, `for every x, y : τ`, `for every x ∈ S and y > x such that p`
(`rangeBinders`). What a range binds, `bindingOf` says. -/
syntax forEvery := atomic(" for" (&"every" <|> &"all" <|> &"each") ident rangeRelation rangeSide) <|>
  (" for" (&"every" <|> &"all" <|> &"each") rangeBinders)

/-- The known reason for one link, scoped to its justification alone. -/
syntax linkSince := ", " &"since" formula

/-- The first link of a claim: a term, a claim about labeled conditions among them (a label
formula, `ArtaReader/Labels.lean`), with its range if it has one. An ending or a citation that does
not parse leaves its comma to a consequence. -/
syntax claimHead := claimTerm (forEvery)? (atomic(claimEnding))?
  (atomic(citation))? (atomic(witness))? (atomic(linkSince))? (justification)?

/-- A further link of a chain, on its own line: a relation, then the next term. The term
is an operand, parsed above the precedence of relations, so that it does not absorb the
next link. -/
syntax chainStep := chainRelation
  claimOperand (forEvery)? (atomic(claimEnding))? (atomic(citation))?
  (atomic(linkSince))? (justification)?

/-- A link of a chain of equivalences, `↔ q`: its statement is parsed above the precedence
of `↔`, so that it may itself be an equation, as in "⟺ dim U = dim V". -/
syntax iffStep := " ↔ " iffOperand (forEvery)? (atomic(claimEnding))? (atomic(citation))?
  (atomic(linkSince))? (justification)?


/-- A consequence of the claim before it, on its own line: `which implies that q`, as
Axler's "…, which implies that T is surjective". -/
syntax consequence := (",")? consequenceLead (&"that")? claimHead (ppLine (iffStep <|> chainStep))*

/-- A claim: one statement, or a chain of relations proved link by link, then its
consequences, each following from the claim before it. -/
syntax claimChain := claimHead (ppLine (iffStep <|> chainStep))* (ppLine consequence)*

/-- The proposition `a rel b` as the notation in scope reads it, `atom?` the text's relation
if it has one, so that messages point at the text. A library may declare its own copy of a
relation's notation, which then overrides Lean's: in Mathlib, `s ⊆ t` of sets is `s ≤ t`, sets
having no `HasSubset` instance for Lean's own `⊆` to find. So the relation is parsed here,
between two placeholders, which `a` and `b` then replace, rather than built from the notation
ArtaReader was compiled with. -/
def relationSyntax (rel : String) (a b : Syntax) (atom? : Option Syntax := none) :
    CoreM Syntax := do
  let template ← match Parser.runParserCategory (← getEnv) `term
      s!"artaLeft {rel} artaRight" with
    | .ok template => pure template
    | .error e => throwError "`{rel}` is not a relation here: {e}"
  template.replaceM fun s => pure <|
    if s.isIdent && s.getId == `artaLeft then some a
    else if s.isIdent && s.getId == `artaRight then some b
    else if s.isAtom && s.getAtomVal.trimAscii.toString == rel then atom?
    else none

/-! ## What a claim's binding binds

A claim holds for the names that its range binds, as in `q for every x ∈ S and y > x such that p`,
or for those of an `If`, as in `If x ∈ S and y > x such that p, then q`. `bindingOf` reads the
binding from the syntax of either, `Binding.read` its meaning, and `bindingUnder` says which binding
a claim or its consequence holds under. The elaborator, the validator, the check of the names that a
sentence binds (`ArtaReader.ReservedNames`) and the certificate all ask these three. -/

/-- A place where the text is misread, and what to say of it there. -/
abbrev Misread := Syntax × String

/-- The value read, or an error where the text is misread. -/
def orRefuse {α : Type} {m : Type → Type} [Monad m] [MonadError m] : Except Misread α → m α
  | .ok a => pure a
  | .error (ref, words) => throwErrorAt ref words

/-- How a claim's binding is written, which decides what names it binds. -/
inductive BindingForm where
  /-- A claim's range, `q for every x ∈ S`: it binds every name that it lists, whatever had the name
  before. -/
  | range
  /-- The list of names of an `If`, `If x ∈ S and y : τ such that p`: it binds every name that it
  lists, but of a name in scope whose set or bound a group states alone, as `x ∈ S`, it supposes
  that. -/
  | listed
  /-- The formula of `If p`: it binds the names of `p` that are not in scope. -/
  | formula
  deriving DecidableEq, Inhabited

/-- What a claim's binding says, in the order in which the text says it. -/
structure Binding where
  form : BindingForm
  /-- The names, each group with its set, type or bound. Of a formula, the name of `x ∈ X` or `x ∈ X
  ∧ p`, which it ranges over `X` if that is a type; else none. -/
  groups : Array Binders.Group
  /-- What the names are said to satisfy together, the `p` of `such that p`; of a formula, the `p`
  of `x ∈ X ∧ p`, or the formula itself where it has no group. -/
  condition? : Option Term
  /-- The binding as the text writes it: the range, the list or the formula. -/
  ref : Syntax
  deriving Inhabited

/-- The words of a claim's range, `forEvery`: the group of its alternative, `for every v ∈ V` (a
name, its relation and its side) or `for every x, y : τ` (a binding). -/
def rangeWords (range : Syntax) : Syntax :=
  if range.getKind == ``forEvery && range.getNumArgs == 1 then range[0] else range

/-- The variables of a `ranging`, in order. -/
def rangingNames (stx : Syntax) : Array Syntax :=
  #[stx[0]] ++ stx[1].getArgs.map (·[1])

/-- The binding that lists its names by the binder grammar. A noun phrase, `for every basis v of V`,
is refused: it is a condition on its name. -/
private def bindingOfBinders (form : BindingForm) (binders : Syntax) : Except Misread Binding := do
  let groups := Binders.groupsOf binders
  for g in groups do
    let .noun .. := g.domain | continue
    let (x, says) := ((g.names[0]?).bind fun x => (g.says? x).map (x.getId.toString, ·)).getD
      ("v", "v is a basis of V")
    throw (g.ref, if form == .range then
        s!"a noun phrase is a condition on the names of a range: write \
          `for every {x} such that {says}`"
      else s!"a noun phrase is what `If` supposes: write `If {says}, then q`")
  return { form, groups, condition? := Binders.suchThat? binders, ref := binders }

/-- The binding that `stx` writes: a claim's range (`forEvery`), or the list or the formula of an
`If` (its second child). -/
def bindingOf (stx : Syntax) : Except Misread Binding := do
  let bounded (names : Array Syntax) (relation side : Syntax) : Array Binders.Group :=
    let word := relation.getAtomVal.trimAscii.toString
    #[{ names := names.map (⟨·⟩), ref := stx
        domain := .pred (mkNullNode #[relation, side]) word ⟨side⟩ }]
  if stx.isOfKind ``forEvery then
    let range := rangeWords stx
    if range[2].isOfKind ``bindersRange then
      return { ← bindingOfBinders .range range[2][0] with ref := stx }
    -- The relation's atom, inside the token node that its alternative makes.
    let relation := if range[3][0].isAtom then range[3][0] else range[3][0][0]
    -- Lean elaborates a range that did not parse too, once it has said so.
    unless range[2].isIdent && relation.isAtom do
      return { form := .range, groups := #[], condition? := some ⟨.missing⟩, ref := stx }
    let groups := bounded #[range[2]] relation range[4]
    return { form := .range, groups, condition? := none, ref := stx }
  else if stx.isOfKind ``Binders.binders then bindingOfBinders .listed stx
  else if stx.isOfKind ``ranging then
    let groups := bounded (rangingNames stx) stx[2] stx[3]
    return { form := .listed, groups, condition? := none, ref := stx }
  else
    let (first, rest?) := if stx.isOfKind `«term_∧_» then (stx[0], some stx[2]) else (stx, none)
    if first.isOfKind `«term_∈_» && first[0].isIdent then
      let groups := bounded #[first[0]] first[1] first[2]
      return { form := .formula, groups, condition? := rest?.map (⟨·⟩), ref := stx }
    return { form := .formula, groups := #[], condition? := some ⟨stx⟩, ref := stx }

/-- The names that the binding binds whatever is in scope: those of a list, but not one name with
its set or bound alone (`BindingForm.listed`), nor a formula's, which depend on what is in scope. -/
def Binding.alwaysBinds (b : Binding) : Array Ident :=
  match b.form with
  | .range => Binders.namesOf b.groups
  | .listed => Binders.namesOf <|
    b.groups.filter fun g => g.names.size != 1 || !(g.domain matches .pred ..)
  | .formula => #[]

/-- Whether `range` says of its names what the formula of an `If` says: `x > 0` as `for every x > 0`,
`x > 0 ∧ q` as `for every x > 0 such that q`, any `q` as `for every x such that q`. -/
private def Binding.saysFormula (range : Binding) (formula : Syntax) : Bool :=
  let states (g : Binders.Group) (p : Syntax) : Bool := match g.names, g.domain with
    | #[x], .pred _ relation side =>
      p.getNumArgs == 3 && p[0].isIdent && p[0].getId == x.getId && p[1].isAtom &&
        p[1].getAtomVal.trimAscii.toString == relation && p[2].structEq side.raw
    | _, _ => false
  match range.groups, range.condition? with
  | #[g], some q =>
    ((g.domain matches .none) && formula.structEq q.raw) ||
      (formula.isOfKind `«term_∧_» && states g formula[0] && formula[2].structEq q.raw)
  | #[g], none => states g formula
  | _, _ => false

/-- Whether `range` says again what `b` says: the same names, in the same order, each with the same
set, type or bound, and the same condition. -/
def Binding.saysAgain (b range : Binding) : Bool :=
  let term (s t : Term) : Bool := s.raw.structEq t.raw
  let domain : Binders.Domain → Binders.Domain → Bool
    | .none, .none => true
    | .type τ, .type τ' => term τ τ'
    | .pred _ r s, .pred _ r' s' => r == r' && term s s'
    | _, _ => false
  if b.form == .formula then range.saysFormula b.ref else
  b.groups.size == range.groups.size &&
    (b.groups.zip range.groups).all (fun (g, h) =>
      g.names.map (·.getId) == h.names.map (·.getId) && domain g.domain h.domain) &&
    match b.condition?, range.condition? with
    | none, none => true
    | some p, some q => term p q
    | _, _ => false

/-- The ranges written on the links of a claim chain, in order, `forEvery`; its consequences have
their own. -/
def rangesOf (chain : Syntax) : Array Syntax :=
  let steps := chain[1].getArgs.map fun s =>
    if s.getKind == ``chainStep || s.getKind == ``iffStep then s else s[0]!
  (#[chain[0][1]] ++ steps.map (·[2])).filterMap fun group =>
    if group.getNumArgs == 0 then none else some group[0]

/-- What a claim stands under. -/
inductive Enclosing where
  /-- The binding of the `If` whose claim it is. Such a claim has no range. -/
  | ofIf (binding : Binding)
  /-- The binding of the claim that it is a consequence of, which its range may say again. `binds?` is
  the names that the binding binds where it stands (`Binding.read`), which the range binds again. None
  where the text alone is read, as for the certificate's core. -/
  | ofClaim (binding : Binding) (binds? : Option (Array Name))

/-- The binding that a claim stands under. -/
def Enclosing.binding : Enclosing → Binding
  | .ofIf binding | .ofClaim binding _ => binding

/-- The binding under which the claim `chain` holds: that of `enclosing?`, or else its range. A sentence
has one binding, but a consequence may say its claim's again as its range: the range or the `If`, with
all the names that it binds. Any other second range is refused where it stands. So is that of an `If`
about a letter in scope, of which the `If` supposes something and binds nothing. -/
def bindingUnder (enclosing? : Option Enclosing) (chain : Syntax) :
    Except Misread (Option Binding) := do
  let ranges := rangesOf chain
  let words (stx : Syntax) : String := ((Binders.written? stx).map (s!", `{·}`")).getD ""
  if let some second := ranges[1]? then
    throw (second, s!"a claim has one range, and this one has its own already{words ranges[0]!}: \
      name everything it ranges over there, as in `for every x ∈ S and y ∈ T`, or give this a \
      sentence of its own")
  let some range := ranges[0]? | return enclosing?.map (·.binding)
  let own ← bindingOf range
  match enclosing? with
  | none => return some own
  | some (.ofIf _) => throw (range,
      "a claim under an `If` has no range: say in the `If` what it ranges over, as in \
        `If x ∈ S and y ∈ T, then q`, or give it a sentence of its own")
  | some (.ofClaim binding binds?) =>
    let names := (Binders.namesOf own.groups).map (·.getId)
    let binds := binds?.getD names
    if names == binds && binding.saysAgain own then return some binding
    let known? := if binding.form == .range then none else names.find? fun x =>
      !binds.contains x && (Names.identsIn binding.ref).any (·.getId == x)
    throw (range, match known? with
      | some x => s!"{x} already has a meaning here, and the `If` is about that {x}: leave this \
          range out, or give the claim a sentence of its own"
      | none => s!"a consequence holds for what its claim holds for{words binding.ref}: leave its \
          range out, write the claim's again, or give it a sentence of its own")

/-- The consequences that follow a claim chain. -/
def consequencesOf (chain : Syntax) : List Syntax :=
  if chain.getNumArgs < 3 then [] else
  chain[2].getArgs.toList.map fun c => if c.getKind == ``consequence then c else c[0]!

/-- A consequence as a claim chain, the consequences after it, `more`, its own. -/
def consequenceChain (c : Syntax) (more : List Syntax) : Syntax :=
  mkNode ``claimChain #[c[3], c[4], mkNullNode more.toArray]

/-- A choice's consequence as an ordinary consequence claim. The canonical `So` word
retains the source's comma, connective and optional `that` as its one source span. -/
def choiceConsequenceSentence (c : Syntax) : Syntax :=
  let connective := mkNullNode #[c[0], c[1], c[2]]
  let reason := mkNode `Arta.ReasonWord.So #[connective, mkNullNode]
  mkNode generalSentenceKind #[mkNullNode, mkNullNode #[reason],
    mkNode `Arta.claimMove #[consequenceChain c []]]

/-- How a claim ends. -/
inductive Ending where
  | desired | contradiction | completing
  /-- `, proving that (a) implies (b)`: the labels are in the ending's syntax. -/
  | implies
  deriving DecidableEq

/-- The proof that `reason`, which `word` presents as known, is: a fact of the argument or a part
of one, an instance, a field of what is known, or evident by inspection; else a failed assertion
and `sorry`. The one check of what `Because p` gives before any move. -/
def knownReasonProof (ref : Syntax) (word : String) (reason : Expr) : TacticM Expr := do
  match ← knownPart? reason with
  | some (_, proof) => pure proof
  | none => match ← knownByStructure? reason with
    | some proof => pure proof
    | none => match ← proofByInspection? reason with
      | some proof => pure proof
      | none =>
        assertionFails ref m!"{word} presents{indentExpr reason}\nas known, but it is \
          neither a fact of the argument, an instance, a field of what is known, nor evident \
          by inspection; state it first"
        mkSorry reason (synthetic := true)

/-- One link of a claim: its statement, citations, justification, and where its
justification goes if a draft suggests one. A chain step's statement is the term it
relates the previous link's right side to, by `relation`. -/
structure Link where
  ref : Syntax
  relation : Option String := none
  statement : Term
  ending : Option (Syntax × Ending)
  cited : Array Syntax
  /-- The witness the text names for the claim's existential, `taking a = t`. -/
  witness : Option (Name × Syntax) := none
  justification : Option Syntax
  /-- The reason written after this link, `, since p`. -/
  since? : Option Syntax := none
  indent : Nat
  /-- The clause in the ending's place that names the fact, `, and call this h`. -/
  named? : Option Syntax := none
  deriving Inhabited

/-- The first atom in `stx`, such as the relation a chain step begins with. -/
partial def firstAtom (stx : Syntax) : String :=
  if stx.isAtom then stx.getAtomVal.trimAscii.toString
  else stx.getArgs.foldl (fun found child => if found.isEmpty then firstAtom child else found) ""

/-- The atoms of `stx`, in order. -/
partial def atomsOf (stx : Syntax) : List String :=
  if stx.isAtom then [stx.getAtomVal.trimAscii.toString]
  else if stx.isIdent then []
  else stx.getArgs.toList.flatMap atomsOf

/-- What a consequence asserts: that it follows from the claim before it. -/
def consequenceWord (_ : Syntax) : Word :=
  .latest

/-- The contents of an optional group `(p)?`. -/
def optionalArg (group : Syntax) : Option Syntax :=
  if group.getNumArgs == 0 then none else some group[0]

/-- The terms a `(citation)?` group cites (`usingItems`). -/
def citedTerms (group : Syntax) : Array Syntax :=
  (optionalArg group).map usingItems |>.getD #[]

/-- The terms a `(citation)?` group cites, as the elaborator reads them: `citedTerms`, after the
group's refusals are logged (`checkUsingList`). -/
def usingCited (group : Syntax) : TacticM (Array Syntax) := do
  checkUsingList group
  return citedTerms group

/-- The implication an ending of kind `.implies` names. -/
partial def implicationIn? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``implication then some stx
  else stx.getArgs.findSome? implicationIn?

/-- The label of the part an ending `, completing the proof of (a)` completes. -/
def partCompletedLabel? (ending : Syntax) : Option Syntax :=
  if firstAtom ending[1] != "completing" || ending[1][3].getNumArgs == 0 then none else
  let completed := ending[1][3][0]
  if firstAtom completed != "of" then none else some completed[1]

/-- The part an ending `, completing the proof of (a)` completes, by its letter: a label the
statement declares by its item's (`ArtaReader.Labels`). -/
def partCompleted? (env : Environment) (ending : Syntax) : Option Char := do
  let label ← partCompletedLabel? ending
  match Labels.letterIn env label with
  | .ok letter => some letter
  | .error _ => none

/-- The naming clause a claim's ending slot holds, `, and call this h`, as a `namingClause` node of
its own atoms, if it holds one. -/
def namingOfEnding? (ending : Syntax) : Option Syntax :=
  if ending.getKind != ``claimEnding || firstAtom ending[1] != "and" then none else
  let words := ending[1]
  some (mkNode ``namingClause #[ending[0], words[0], words[1], words[2], words[3]])

/-- The naming clauses in the ending slots of `stx`'s claims, in order, not those of the sentences
of a block or a justification inside it, which are theirs. -/
partial def claimNamings (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``claimEnding then
    if firstAtom stx[1] == "and" then #[stx] else #[]
  else if stx.getKind == `Arta.justification ||
      stx.getKind == ``Lean.Parser.Tactic.tacticSeq then #[]
  else stx.getArgs.flatMap claimNamings

/-- Where a form holds the naming clause by which it names the fact it leaves as a claim's ending
names it, `First suppose p, and call this h`: the supposition `this`, then a `Rule.note` of it
under the name. `Suppose` and `Case` instead bind their hypothesis under the name. -/
def namingSlot? (kind : SyntaxNodeKind) : Option Nat :=
  if kind == `Arta.firstSuppose then some 3
  else if kind == `Arta.converselySuppose then some 4
  else if kind == `Arta.supposeContradiction then some 7
  else if kind == `Arta.weClaim then some 4
  else if [`Arta.chooseSentence, `Arta.existSentence, `Arta.choiceMove].contains kind then some 5
  else none

/-- A choice's consequences, separated from the move so its name denotes the choice's
fact before any consequence is proved. A reason's scope still ends with the choice. -/
def splitChoiceConsequences (s : Syntax) : Syntax × Array Syntax :=
  let move := if s.getKind == generalSentenceKind then s[2] else s
  if [`Arta.chooseSentence, `Arta.existSentence, `Arta.choiceMove].contains move.getKind then
    let bare := move.setArg 8 mkNullNode
    (if s.getKind == generalSentenceKind then s.setArg 2 bare else bare, move[8].getArgs)
  else (s, #[])

/-- The forms that frame a sentence they hold: a part's or a fact's label, a declared label of
several words, a display's number, an aim, an aside. A naming clause the held sentence ends with is
the held sentence's (`namedSentence?`): `(b) By h, r, and call this m` begins part (b), and then
names `m` within it. -/
def framingHolders : List SyntaxNodeKind :=
  [`Arta.partSentence, `Arta.wordPartSentence, `Arta.toSentence, `Arta.remarkSentence]

/-- A sentence that names the fact it leaves by a claim's naming clause, `Then p, and call this h`
, or by a naming clause in the place its form has for one (`namingSlot?`): the
clause, a `namingClause`, and the sentence without it, which it names as `(h) S` names `S`'s fact.
A claim's clause names the sentence's last fact, so it is the last of its claims' clauses; an
earlier one is the elaborator's to refuse. -/
partial def namedSentence? (stx : Syntax) : Option (Syntax × Syntax) := do
  -- A frame's held sentence names its own fact, inside the frame, as the elaborator names it.
  if framingHolders.contains stx.getKind then failure
  if stx.getKind == generalSentenceKind then
    if let some (clause, move) := namedSentence? stx[2] then
      return (clause, stx.setArg 2 move)
  if let some slot := namingSlot? stx.getKind then
    let clause ← stx[slot].getOptional?
    return (clause, stx.setArg slot mkNullNode)
  let ending ← (claimNamings stx).back?
  let clause ← namingOfEnding? ending
  let rec strip (s : Syntax) : Syntax :=
    match s with
    | .node info kind args =>
      if kind == nullKind && args.size == 1 && args[0]! == ending then .node info nullKind #[]
      else .node info kind (args.map strip)
    | s => s
  return (clause, strip stx)

/-- A choice names its property before its consequences. Read that boundary as separate
sentences so a label cannot migrate to the final consequence in the certificate's core. -/
def namedChoiceSentences (s : Syntax) : Array Syntax :=
  match namedSentence? s with
  | none => #[s]
  | some _ =>
    let (bare, consequences) := splitChoiceConsequences s
    if consequences.isEmpty then #[s]
    else #[bare] ++ consequences.map choiceConsequenceSentence

/-- The ending of a `(claimEnding)?` group, with where it is written: none for a naming clause,
which ends nothing. -/
def endingOf (group : Syntax) : Option (Syntax × Ending) :=
  (optionalArg group).filter (namingOfEnding? · |>.isNone) |>.map fun ending =>
    (ending, match firstAtom ending[1] with
    | "as" => .desired
    | "a" | "which" | "contradicting" => .contradiction
    | "completing" =>
      if ending[1][3].getNumArgs == 0 then .completing
      else if (partCompletedLabel? ending).isSome then .desired
      else .implies
    | _ => .implies)

/-- The list a claim's ending says it contradicts, `, which contradicts X` (`contradicted`), if it
says one. -/
def endingContradictedList? (ending : Syntax) : Option Syntax :=
  match firstAtom ending[1] with
  | "which" => some ending[1][2]
  | "contradicting" => some ending[1][1]
  | _ => none

/-- What a claim's ending says it contradicts, `, which contradicts X`: the items `X`, or none
for `, a contradiction`. -/
def endingContradicts (ending : Syntax) : Array Syntax :=
  ((endingContradictedList? ending).map contradictedTerms).getD #[]

/-- The term of a `(justification)?` group. -/
def justificationTerm (group : Syntax) : Option Syntax :=
  (optionalArg group).map (·[1])

/-- The column of `stx` in the source. -/
def columnOf (stx : Syntax) : TacticM Nat := do
  return (← getFileMap).toPosition (stx.getPos?.getD 0) |>.column

/-- The indentation of the line on which `stx` begins. -/
def lineIndent (stx : Syntax) : TacticM Nat := do
  let fileMap ← getFileMap
  let line := (fileMap.toPosition (stx.getPos?.getD 0)).line
  let start := fileMap.lineStart line
  let text := String.Pos.Raw.extract fileMap.source start (stx.getPos?.getD start)
  return text.length - text.trimAsciiStart.toString.length

/-- The statement relating `a` to `b` by the chain relation `rel`, as the notation in scope
reads it (`relationSyntax`). -/
def relate (rel : String) (a b : Term) : CoreM Term := do
  unless isRelationIn (← getEnv) rel do throwError "`{rel}` does not chain"
  return ⟨← relationSyntax rel a b⟩

/-- The relation atom of a chain step, inside the token node its alternative makes. -/
def stepRelation (step : Syntax) : Syntax :=
  if step[0].isAtom then step[0] else step[0][0]

/--
A chain of equivalences whose first line is a proposition other than an equivalence, as
`X = true` or `1 ∈ s`, then `↔ P`: by Lean's precedence `↔` joins the whole proposition to
`P`, as `calc` reads it, so the first link is `(X = true) ↔ P`, with that line's ending,
citation, and justification. So too when the first proposition is split over two lines, `X`
then `= true`, neither with a justification. Any other chain is as it is. `relation rel a b
atom` builds the proposition `a rel b`, the text's relation `atom`.
-/
def regroupChainBy {m : Type → Type} [Monad m] (env : Environment)
    (relation : String → Syntax → Syntax → Syntax → m Syntax) (chain : Syntax) : m Syntax := do
  let head := chain[0]
  let steps := chain[1].getArgs
  let stepOf (s : Syntax) : Syntax :=
    if s.getKind == ``chainStep || s.getKind == ``iffStep then s else s[0]!
  -- The head line carries only its proposition.
  if isLabelFormula head[0] || [2, 3, 4, 5, 6].any (head[·].getNumArgs != 0) then
    return chain
  -- A relation continued under a quantifier uses its body. A displayed ↔
  -- after the unproved first proposition relates the whole proposition.
  if (forallBody? env head[0]).isSome &&
      !(steps[0]?.map stepOf).any (·.isOfKind ``iffStep) then return chain
  let isIff (stx : Syntax) :=
    stx.getNumArgs == 3 && stx[1].isAtom && stx[1].getAtomVal.trimAscii.toString == "↔"
  -- The first proposition, and how many steps it takes.
  let (first, taken) ← match steps.toList.map stepOf with
    | step :: _ :: _ =>
      if step.getKind == ``chainStep && !isChainRelationIn env head[0] &&
          [2, 3, 4, 5, 6].all (step[·].getNumArgs == 0) then
        pure (← relation (firstAtom (stepRelation step)) head[0] step[1] (stepRelation step), 1)
      else pure (head[0], 0)
    | _ => pure (head[0], 0)
  let some iff := steps[taken]?.map stepOf | return chain
  unless iff.getKind == ``iffStep && !isIff first do return chain
  let joined ← relation "↔" first iff[1] (stepRelation iff)
  let newHead := head |>.setArg 0 joined |>.setArg 1 iff[2] |>.setArg 2 iff[3]
    |>.setArg 3 iff[4] |>.setArg 5 iff[5] |>.setArg 6 iff[6]
  return chain |>.setArg 0 newHead |>.setArg 1 (mkNullNode (steps.extract (taken + 1) steps.size))

/-- A chain as the elaborator reads it (`regroupChainBy`), each relation as the notation in
scope reads it (`relationSyntax`). -/
def regroupChain (chain : Syntax) : CoreM Syntax := do
  regroupChainBy (← getEnv) (fun rel a b atom => relationSyntax rel a b atom) chain

/-- The shape of a chain as the elaborator reads it, for tools that read a text's layout and
not its meaning: a joined proposition is a node of its operands and relation. -/
def regroupChainShape (env : Environment) (chain : Syntax) : Syntax :=
  Id.run <| regroupChainBy env (fun _ a b atom => pure (mkNode `Arta.relation #[a, atom, b]))
    chain

/-- A chain under `∀ xs` (`forallBody?`), as `Then ∀ n, a n ≤ b n` then `≤ c n`: its head, and
the chain within the binders, whose head is their body. A claim of one link is not one: `∀ xs,
s` alone is its statement. -/
def forallChain? (env : Environment) (chain : Syntax) : Option (Syntax × Syntax) := do
  guard (chain[1].getNumArgs > 0)
  let step := chain[1][0]
  let first := if step.isOfKind ``iffStep || step.isOfKind ``chainStep then step else step[0]
  guard (!(first.isOfKind ``iffStep) || chain[0][6].getNumArgs > 0)
  let body ← forallBody? env chain[0][0]
  return (chain[0][0], chain.setArg 0 (chain[0].setArg 0 body))

/-- The witness a claim's head names for its existential, `taking x = t`: `x` and `t`. -/
def witnessOf (head : Syntax) : Option (Name × Syntax) :=
  (optionalArg head[4]).map fun w =>
    -- The comma, then `taking x = t`, grouped or not by its position.
    let clause := if w.getNumArgs == 2 then w[1] else mkNullNode (w.getArgs.extract 1 5)
    (clause[1].getId, clause[3])

/-- The links of a claim. The head of a chain must itself be a relation, whose right side
the next link continues from. Justifications in a chain are indented past its relations,
so that the next link is not read as part of one. -/
def linksOf (chain : Syntax) : TacticM (Array Link) := do
  let chain ← regroupChain chain
  let head := chain[0]
  let steps := chain[1].getArgs.map fun s =>
    if s.getKind == ``chainStep || s.getKind == ``iffStep then s else s[0]!
  checkUsingList head[3]
  for step in steps do checkUsingList step[4]
  let headTerm := head[0]
  let first (indent : Nat) : Link :=
    { ref := head
      statement := ⟨headTerm⟩
      ending := endingOf head[2]
      named? := (optionalArg head[2]).bind namingOfEnding?
      cited := citedTerms head[3]
      witness := witnessOf head
      justification := justificationTerm head[6]
      since? := (optionalArg head[5]).map (·[2])
      indent }
  if steps.isEmpty then
    return #[first ((← lineIndent head) + 2)]
  unless isChainRelationIn (← getEnv) headTerm do
    throwErrorAt head "a chain must begin with a relation, such as `a = b`"
  let indent := (← columnOf steps[0]!) + 2
  return steps.foldl (init := #[first indent]) fun links step => links.push
    { ref := step, relation := some (firstAtom step[0]), statement := ⟨step[1]⟩
      ending := endingOf step[3], named? := (optionalArg step[3]).bind namingOfEnding?
      cited := citedTerms step[4]
      justification := justificationTerm step[6]
      since? := (optionalArg step[5]).map (·[2]), indent }

/-- The statement a link claims. A chain step continues from the previous link's right
side as elaborated, as `calc` does, so that its type fixes the step's: in
`T u + T v = 0 + 0 = 0`, the last link's zeros are vectors. -/
def linkStatement (link : Link) (previous? : Option Expr) : TacticM Term := do
  match link.relation, previous? with
  | some rel, some previous => relate rel (← Term.exprToSyntax previous) link.statement
  | _, _ => pure link.statement

/-- The right side of a relation as the text writes it: what the next link of a chain
continues from. Lean's `x ∈ S` is `Membership.mem S x`, the collection first, so its right side
is `S`. -/
def rightSide (relation : Expr) : Option Expr :=
  let relation := relation.consumeMData
  if relation.isAppOfArity ``Membership.mem 5 then relation.getAppArgs[3]?
  else relation.getAppArgs.back?

/-- The facts entering the source sentence, before its own conditional/range binders. -/
initialize assertionAmbient : ProofLocal (Option (Array FVarId)) ← ProofLocal.register none

/-- Nested source sentences start their own context; internal claim recursion retains it. -/
def withAssertionAmbient {α : Type} (k : TacticM α) (fresh : Bool := false) :
    TacticM α := withMainContext do
  let previous ← assertionAmbient.get
  if previous.isSome && !fresh then return ← k
  let ambient := (← getLCtx).foldl (fun ids decl => ids.push decl.fvarId) #[]
  assertionAmbient.set (some ambient)
  try k finally assertionAmbient.set previous

/-- The native proposition accepted by `By definition`, including a chain's combined relation.
Retain its local context so prose checks need neither reconstruct it from its first link nor
mistake a consequence's own assertion for the parent sentence's. -/
structure DefinitionClaim where
  claim : Expr
  lctx : LocalContext
  localInstances : LocalInstances
  ambient : Array FVarId
  citations : Array Syntax
  deriving TypeName

/-- Check what the word asserts beyond the claim; a false assertion is an error. -/
def checkWord (word : Word) (ref : Syntax) (fact? : Option LocalDecl) (recent : Array LocalDecl)
    (proof claim : Expr) (cites : Bool) (citations : Array Syntax := #[]) : TacticM Unit := do
  if let some failure ← wordFailure word fact? recent proof claim cites then
    assertionFails ref failure
    return
  if word == .definition then
    let accepted : DefinitionClaim := {
      claim := ← instantiateMVars claim
      lctx := ← getLCtx
      localInstances := ← getLocalInstances
      ambient := (← assertionAmbient.get).getD
        ((← getLCtx).foldl (fun ids decl => ids.push decl.fvarId) #[])
      citations
    }
    pushInfoLeaf (.ofCustomInfo { stx := ref, value := Dynamic.mk accepted })

/-- The conjuncts of `p`, `a ∧ b ∧ …` read up to reducible unfolding, each with its proof
from `h : p`. -/
partial def conjunctsOf (p h : Expr) : MetaM (Array (Expr × Expr)) := do
  let some (a, b) := (← whnfR p).app2? ``And | return #[(p, h)]
  return (← conjunctsOf a (mkApp3 (mkConst ``And.left) a b h)) ++
    (← conjunctsOf b (mkApp3 (mkConst ``And.right) a b h))

/-- A goal as the claim's parts and the facts complete it: a part the claim gives (`given`,
its proof), a part left for a fact, or a conjunction read as its two parts. -/
inductive GoalPart where
  | given (part proof : Expr)
  | open (part : Expr)
  | both (part left right : Expr) (l r : GoalPart)

/-- Whether the claim gives some part of `g`. -/
def GoalPart.usesClaim : GoalPart → Bool
  | .given .. => true
  | .open _ => false
  | .both _ _ _ l r => l.usesClaim || r.usesClaim

/-- `target` as the claim's parts `given` give it: a part a claim's part states is given;
another is split, `a ∧ b` up to reducible unfolding or else as its definition unfolds, only
when no part of the claim states it whole, so that "this basis is a basis" is not read as
the parts of the definition of a basis. `used` marks the claim's parts taken. -/
partial def splitGoal («given» : Array (Expr × Expr)) (target : Expr) :
    StateRefT (Array Bool) MetaM GoalPart := do
  for j in [:given.size] do
    if (← get)[j]! then continue
    if ← isDefEq given[j]!.1 target then
      modify (·.set! j true)
      return .given target given[j]!.2
  let split ← do
    if let some ab := (← whnfR target).app2? ``And then pure (some ab)
    else pure ((← whnf target).app2? ``And)
  match split with
  | some (a, b) => return .both target a b (← splitGoal given a) (← splitGoal given b)
  | none => return .open target

/-- A proof of the goal `g` describes, its open parts proved by facts; a part the claim has no
share in is a fact whole if one states it. -/
partial def proveGoalPart : GoalPart → MetaM (Option Expr)
  | .given _ proof => return some proof
  | .open part => return (← knownPart? (← instantiateMVars part)).map (·.2)
  | g@(.both part a b l r) => do
    if !g.usesClaim then
      if let some (_, fact) ← knownPart? (← instantiateMVars part) then return some fact
    let some pa ← proveGoalPart l | return none
    let some pb ← proveGoalPart r | return none
    return some (mkApp4 (mkConst ``And.intro) a b pa pb)

/-- The `∃ t : α, p t` that a proposition is, as definitions unfold. -/
structure ExistentialForm where
  /-- The type α. -/
  type : Expr
  /-- The property p. -/
  property : Expr
  /-- The letter for t, where a claim's own words write one (`letterOf?`). -/
  letter? : Option Name

/-- The ∃ that `e` is, as definitions unfold, if it is one. The letter of a unique existence is the one
written, the t of `∃! t, φ t`, not the x of `ExistsUnique`'s own definition, which `Rule.takeUnique` shows. -/
def existentialOf? (e : Expr) : MetaM (Option ExistentialForm) := do
  let unique? ← whnfUntil e `ExistsUnique
  let some (type, property) := (← whnf (unique?.getD e)).app2? ``Exists | return none
  let letter? := match ((unique?.map (·.appArg!)).getD property).consumeMData with
    | .lam binder .. => (letterOf? binder).filter Names.writable
    | _ => none
  return some { type, property, letter? }

/-- A goal that says that something exists: `∃ t : type, property t`, and the letter that the text writes
for t. -/
structure Existential where
  type : Expr
  property : Goal
  letter? : Option Name

/-- The goal as an ∃, as definitions unfold, if it is one. What it says is read from the goal that the proof
records, and its letter from the goal that the text writes (`Goal`). -/
def existential? (goal : Goal) : MetaM (Option Existential) := do
  let some { type, property, .. } ← existentialOf? goal.recorded | return none
  let written? ← goal.written?.bindM existentialOf?
  return some { type, property := .of property (written?.map (·.property)), letter? := written?.bind (·.letter?) }

/-- What the ∃ says of `witness`. -/
def Existential.at (found : Existential) (witness : Expr) : Goal :=
  .of (found.property.recorded.beta #[witness]) (found.property.written?.map (·.beta #[witness]))

/-- The witness of the goal's `∃ t : α, p t` that a text need not `Take`: what the letter t names here.
A name in scope is not bound again (`Names`), so it names one thing. None where the text writes no letter,
nothing here has its name, or what has it is of another type. -/
def namedWitness? (found : Existential) : MetaM (Option Expr) := do
  let some letter := found.letter? | return none
  let some (.declared named) := Names.meaning? (← Names.scopeHere) letter | return none
  return if ← isDefEq named.type found.type then some named.toExpr else none

/-- A proof of `target` from a claim that is the goal once a reader supplies what the text leaves
implicit, if there is one (`Rule.closesWith`): the witness of `∃ t, …`, which is the t of the text
(`namedWitness?`), as "φ k" is of the goal "there is a k such that φ k"; and the parts of the goal,
`a ∧ b ∧ …`, that facts already state. A witness with another name, or none, is the text's to give, with
`Take`, as is the basis v where the goal is "T is diagonalizable": a definition says there that a basis exists.

The claim is matched with the goal as it stands before another witness is supplied, since it can say that
something exists itself: `∃ b, φ a b` is `∃ a b, φ a b` for the a of the text (the Definition, §6.5). It
gives one part of what is left at least, and its parts are matched before facts are. `taken` are the
witnesses supplied so far. -/
partial def closingWith? (claim : Expr) (target : Goal) (taken : Array (Existential × Expr) := #[]) :
    MetaM (Option Expr) := do
  let saved ← saveState
  let glue? : Option Expr ← withLocalDeclD `h claim fun h => do
    let given ← conjunctsOf claim h
    let (goal, _) ← (splitGoal given target).run (given.map fun _ => false)
    unless goal.usesClaim do return none
    let some proof ← proveGoalPart goal | return none
    let proof ← taken.foldrM (init := proof) fun (found, witness) proof =>
      mkAppOptM ``Exists.intro #[found.type, found.property.recorded, witness, proof]
    return some (← instantiateMVars (← mkLambdaFVars #[h] proof))
  if glue?.isSome then return glue?
  saved.restore
  -- Read here, where the claim is no fact yet: its name could be a letter of the goal.
  let some found ← existential? target | return none
  let some witness ← namedWitness? found | return none
  closingWith? claim (found.at witness) (taken.push (found, witness))

/--
A proof of the goal from a proof of the claim, if the claim states the goal: the same
statement (`Rule.closes`), or an equation stated the other way round (`Rule.closesSymm`),
since `a = b` and `b = a` are one statement to a mathematician. An unmarked claim states
the goal only up to reducible unfolding, so that a claim is never taken for the goal by
surprise. A claim ending `as desired` says it is the goal, as a reader checks by unfolding
definitions: `v = 0` is what `v ∈ {0}` means; it may also be the goal once a reader supplies
the witnesses that the goal's letters name and the parts already known (`closingWith?`), as "φ k, as
desired" is of "there is a k such that φ k".
-/
def provesGoal (claim proof target : Expr) (unfold : Bool := false) : TacticM (Option Expr) := do
  let same (a b : Expr) : TacticM Bool := statesGoal a b unfold
  if ← same claim target then
    return some (mkAppN (mkConst ``Rule.closes) #[claim, target, ← mkEqRefl claim, proof])
  -- A goal can carry metadata (as after `have`), which `isDefEq` sees through but a
  -- syntactic test does not.
  let (claim', target') := (claim.consumeMData, target.consumeMData)
  if claim'.isAppOfArity ``Eq 3 && target'.isAppOfArity ``Eq 3 then
    let symm ← mkAppM ``Rule.closesSymm #[proof]
    if ← same (← inferType symm) target' then return some symm
  -- A claim the reader completes with witnesses and known facts: only `as desired`.
  if unfold then
    if let some glue ← closingWith? claim (.stated target target) then
      return some (mkAppN (mkConst ``Rule.closesWith) #[claim, target, glue, proof])
  return none

/-- What the inclusion `S ⊆ T` (or any relation `r S T`) says of the element of `x ∈ S`:
`r S T → x ∈ S → x ∈ T`, by the relation's definition, which for the inclusion of sets and the
order of subobjects is membership in `T` of each member of `S`; an error if it says otherwise. -/
def elementWithin (inclusion membership : Expr) : MetaM Expr := do
  let args := membership.getAppArgs
  let target := mkAppN membership.getAppFn #[args[0]!, args[1]!, args[2]!, inclusion.appArg!,
    args[4]!]
  let within ← mkArrow inclusion (← mkArrow membership target)
  let proof ← withLocalDeclD `h inclusion fun h => withLocalDeclD `hx membership fun hx => do
    let body := mkApp2 h args[4]! hx
    unless (← observing? (check body)).isSome do throwError (refused inclusion)
    mkLambdaFVars #[h, hx] body
  unless ← isDefEq (← inferType proof) within do throwError (refused inclusion)
  return proof
where
  refused (relation : Expr) : MessageData :=
    m!"a chain continues from a membership only by a relation that carries the members of its \
      collection along, as an inclusion of sets does{indentExpr relation}"

/-- One step of a chain, `Rule.chain` applied to the chain so far and the next link, as
`calc` applies `Trans.trans`. Chains relate propositions, so the relations are in `Prop`. -/
def mkChain (sofar sofarType link linkType : Expr) : MetaM (Expr × Expr) := do
  let membership := (← instantiateMVars sofarType).consumeMData
  -- A chain continuing from a membership, `x ∈ S = T` or `x ∈ S ⊆ T`, which `calc` reads with
  -- `S` on the left.
  if membership.isAppOfArity ``Membership.mem 5 then
    let relation := (← instantiateMVars linkType).consumeMData
    let chained ← if relation.isAppOfArity ``Eq 3 then mkAppM ``Rule.chainMemEq #[sofar, link]
      else if relation.isApp && relation.appFn!.isApp then
        -- A relation `r S T` that carries the members of `S` into `T`, as `⊆` does.
        let args := membership.getAppArgs
        pure (mkAppN (mkConst ``Rule.chainMemWithin membership.getAppFn.constLevels!)
          #[args[0]!, args[1]!, args[2]!, args[4]!, args[3]!, relation.appArg!,
            relation.appFn!.appFn!, ← elementWithin relation membership, sofar, link])
      else throwError "a chain continues from a membership `x ∈ S` only by an equation or an \
        inclusion of `S`{indentExpr linkType}"
    return (chained, (← instantiateMVars (← inferType chained)).headBeta)
  -- A chain ending in a membership, `a = b ∈ S`, which `calc` reads with `S` on the left.
  if (← instantiateMVars linkType).consumeMData.isAppOfArity ``Membership.mem 5 then
    unless (← instantiateMVars sofarType).consumeMData.isAppOfArity ``Eq 3 do
      throwError "a chain ends in a membership only after equations{indentExpr sofarType}"
    let chained ← mkAppM ``Rule.chainMem #[sofar, link]
    return (chained, (← instantiateMVars (← inferType chained)).headBeta)
  let some (r, a, b) ← Term.getCalcRelation? sofarType
    | throwError "a chain's links must be relations{indentExpr sofarType}"
  let some (s, _, c) ← Term.getCalcRelation? (← instantiateMVars linkType)
    | throwError "a chain's links must be relations{indentExpr linkType}"
  let (α, β, γ) := (← inferType a, ← inferType b, ← inferType c)
  let (u₁, u₂, u₃) := (← getLevel α, ← getLevel β, ← getLevel γ)
  let t ← mkFreshExprMVar (← mkArrow α (← mkArrow γ (mkSort Level.zero)))
  let transType := mkAppN (mkConst ``Trans [Level.zero, Level.zero, Level.zero, u₁, u₂, u₃])
    #[α, β, γ, r, s, t]
  let .some trans ← trySynthInstance transType
    | throwError "these relations do not chain: no `Trans` instance{indentExpr transType}"
  let chained := mkAppN (mkConst ``Rule.chain [u₁, u₂, u₃])
    #[α, β, γ, r, s, t, trans, a, b, c, sofar, link]
  return (chained, (← instantiateMVars (← inferType chained)).headBeta)

/-- Continue the proof with `claim`, proved by `proof`, as a fact: `Rule.note`, the rest of
the proof a function of the fact `this`. -/
def noteFact (claim proof : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← goal.getType
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim target)
  goal.assign (mkAppN (mkConst ``Rule.note) #[claim, target, proof, rest])
  let (_, restGoal) ← rest.mvarId!.intro `this
  replaceMainGoal [restGoal]

/-- What a sentence asserts about its claim's proof beyond what its word asserts: that it
uses a stated reason, as in `Since p, q`, or a cited result, as in `By X, q`. -/
abbrev Assertion := Expr → TacticM Unit

/-- A claim, proved: its statement, its proof, and how the sentence ends it. -/
structure ProvedClaim where
  claim : Expr
  proof : Expr
  ending : Option (Syntax × Ending)
  /-- The conditions a claim `(a) implies (b)` relates, and its syntax. -/
  implication : Option (Nat × Nat × Syntax) := none
  /-- The clause that names the fact the claim leaves, `, and call this h`, a `namingClause`. -/
  named? : Option Syntax := none
  /-- The names that the claim's binding binds, a range's or an `If`'s (`proveIfClaim`). -/
  binds : Array Name := #[]
  deriving Inhabited

/-- The goals open outside the blocks being elaborated, innermost last: beside a case's block,
`In … , S`'s, or a claim's. A sentence saying that the proof is complete speaks of the whole
proof, where these goals remain as much as the block's own. -/
initialize goalsOutside : ProofLocal (Array (Array MVarId)) ← ProofLocal.register #[]

/-- Run `k`, the proof of a block, with `outside` the goals open beside the block. -/
def withGoalsOutside {α : Type} (outside : List MVarId) (k : TacticM α) : TacticM α := do
  goalsOutside.modify (·.push outside.toArray)
  try k finally goalsOutside.modify (·.pop)

/-- The goals still open outside the blocks being elaborated, in the proof's order: those beside
the innermost block first, as a case's later cases come before what follows its analysis. -/
def openGoalsOutside : TacticM (List MVarId) := do
  (← goalsOutside.get).toList.reverse.flatMap (·.toList) |>.filterM
    fun g => return !(← g.isAssigned)

/-- The goals of the whole proof still open, in the proof's order: those of the block being
elaborated, then those outside it (`openGoalsOutside`). -/
def openGoalsOfProof : TacticM (List MVarId) :=
  return (← getUnsolvedGoals) ++ (← openGoalsOutside)

/-- The implication between conditions open in the whole proof (`Conditions.openImplication?`):
within a case's block, or another block in the implication, the goal it returns to is outside
the block. -/
def openImplicationOfProof? : TacticM (Option (Nat × MVarId)) := do
  Conditions.openImplication? (← openGoalsOutside)

/-- The conditions in scope: of the result whose implication is open, its goal perhaps outside
the block being elaborated, or else of a goal of the block (`Conditions.conditionsInScope`). -/
def conditionsOfProof : TacticM (Option (Expr × Array Expr)) := do
  if let some (_, resume) ← openImplicationOfProof? then
    if let some conditions ← Conditions.conditionsOf? (← resume.getType) then
      return some conditions
  Conditions.conditionsInScope

/-- The statement a claim about labeled conditions makes (`Labels.labelStatement`): of the
conditions in scope, or else of the items of the statement's labelled list. -/
def labelClaimProp (stx : Syntax) : TacticM (Expr × Option (Nat × Nat)) := do
  if let some (_, conditions) ← conditionsOfProof then
    return ← Labels.labelStatement stx conditions ((← openImplicationOfProof?).map (·.1))
  if let some items ← Labels.statementItemsHere? stx then
    return (← Labels.formulaProp stx items, none)
  throwErrorAt stx "the text refers to labeled conditions, but the result is not that \
    conditions are equivalent"

/--
Prove `claim`, which says that something exists, perhaps for every value of its leading
binders, from the witness the text names (`taking x = t`): the binders are introduced under
their own names, so that `t` can mention them, `t` is supplied for `x`, and `prove` proves
what remains, the obligation the sentence's justification or draft addresses.
-/
def dischargeTaking (ref : Syntax) (claim : Expr) (name : Name) (value : Syntax)
    (prove : Expr → TacticM Expr) : TacticM Expr := do
  let goal := (← mkFreshExprMVar claim).mvarId!
  -- The binders before the existentials, under their own names.
  let names ← forallTelescopeReducing claim fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  let (_, inner) ← goal.introN names.size names.toList
  inner.withContext do
    -- The existentials before the one the witness is for, their witnesses left to unification
    -- with the witness's type: naming the list w' of "u₁, …, uₘ followed by w'" fixes its
    -- length.
    let mut skipped : Array (Expr × Expr × Expr) := #[]
    let mut target ← whnfR (← instantiateMVars (← inner.getType))
    let mut binders : Array Name := #[]
    let mut found : Option (Expr × Expr) := none
    repeat
      let some (α, p) := target.app2? ``Exists | break
      let .lam binder .. := p | break
      binders := binders.push binder.eraseMacroScopes
      if binder.eraseMacroScopes == name then
        found := some (α, p)
        break
      let witness ← mkFreshExprMVar α
      skipped := skipped.push (α, p, witness)
      target ← whnfR (Expr.headBeta (mkApp p witness))
    let some (α, p) := found
      | if binders.isEmpty then
          throwErrorAt ref "`taking {name} = …` names a witness, but the claim does not say that \
            something exists:{indentExpr target}"
        throwErrorAt ref "`taking {name} = …` names {name}, but the claim's existentials bind \
          {", ".intercalate (binders.toList.map toString)}"
    let w ← classically <| Term.withSynthesize <| Term.elabTermEnsuringType value α
    let w ← instantiateMVars w
    for (_, _, earlier) in skipped do
      if (← instantiateMVars earlier).hasExprMVar then
        throwErrorAt ref "`taking {name} = …` leaves undetermined a witness the claim asks for \
          before {name}"
    let rest := (← instantiateMVars (Expr.headBeta (mkApp p w)))
    let proof ← prove rest
    let mut built := mkApp4 (mkConst ``Exists.intro [← getLevel α]) α (← instantiateMVars p) w proof
    for (α', p', earlier) in skipped.reverse do
      built := mkApp4 (mkConst ``Exists.intro [← getLevel α']) α' (← instantiateMVars p')
        (← instantiateMVars earlier) built
    inner.assign built
  instantiateMVars (mkMVar goal)

/-- Run `k` with the variables of the leading `∀`s of `e` in context, each named as `e` names it
but a hypothesis, which is `this`, as the hypothesis of `If n ∈ S, then …` is. -/
partial def withForallBinders {α : Type} (e : Expr) (k : Array Expr → TacticM α)
    (bound : Array Expr := #[]) : TacticM α := do
  match e.consumeMData with
  | .forallE name type body info =>
    let name := if ← isProp type then `this else name
    withLocalDecl name info type fun x => withForallBinders (body.instantiate1 x) k (bound.push x)
  | _ => k bound

/--
Prove the claim `chain` of the sentence `stx`: discharge each link, combine the links by
`Rule.chain`, and check what `word` and `also` assert. `hints` are results the sentence
cites as a whole, which drafts try. The goal is not touched. A chain under `∀ xs`
(`forallChain?`) is proved within the binders, and claims `∀ xs` of what it proves there.
-/
partial def proveClaim (stx chain : Syntax) (word : Word) (also : Assertion := fun _ => pure ())
    (hints : Array Syntax := #[]) (facts? : Option (Option LocalDecl × Array LocalDecl) := none) :
    TacticM ProvedClaim := withMainContext <| withAssertionAmbient do
  -- The latest fact and the facts of the argument, for the word's assertion: here, or as the
  -- caller found them, outside the variables of a claim's range.
  let here := (← lastFact, ← recentFacts)
  if let some (head, inner) := forallChain? (← getEnv) chain then
    let stated ← instantiateMVars (← elabProposition head)
    return ← withForallBinders stated fun xs => do
      let goals ← getGoals
      setGoals [(← mkFreshExprMVar (mkConst ``True)).mvarId!]
      let proved ← try proveClaim stx inner word also hints (some (facts?.getD here))
        finally setGoals goals
      return { proved with
        claim := ← mkForallFVars xs proved.claim
        proof := ← mkLambdaFVars xs proved.proof }
  let (fact?, recent) := facts?.getD here
  let links ← linksOf chain
  let mut combined : Option (Expr × Expr) := none
  let mut previous : Option Expr := none
  let mut implication := none
  let cites := links.any (!·.cited.isEmpty) || !hints.isEmpty
  -- Words that assert something of the claim alone, `That is`, `By definition`, `Recall`: no
  -- proof meets them if the claim does not, so they are checked of the claim before it is
  -- proved and do not constrain its draft, which would otherwise fail for every proof and
  -- report that inspection found none.
  let claimOnly := links.size == 1 && (word == .restatement || word == .definition ||
    word == .recall)
  -- A claim of one link is its link: a draft for it must meet what the word and `also`
  -- assert of the claim's proof, or the sentence would fail for a draft that ignores them.
  let requirement (claim : Expr) (proof : Expr) : TacticM Bool := do
    if links.size != 1 then return true
    meets (fun proof => do
      unless claimOnly do
        checkWord word stx fact? recent proof claim cites (hints ++ links[0]!.cited)
      also proof) proof
  for link in links do
    let claim ← if isLabelFormula link.statement.raw then do
        let (claim, related) ← labelClaimProp link.statement
        implication := related.map fun (a, b) => (a, b, link.statement.raw)
        pure claim
      else
        let statement ← linkStatement link previous
        instantiateMVars (← elabProposition statement)
    previous := rightSide claim
    if claimOnly then
      checkWord word stx fact? recent (mkConst ``True.intro) claim cites (hints ++ link.cited)
    let required := requirement claim
    let prove (required : Expr → TacticM Bool) : TacticM Expr :=
      match link.witness with
      | none => discharge link.ref claim link.cited link.justification link.indent hints required
      | some (name, value) =>
        dischargeTaking link.ref claim name value fun obligation =>
          discharge link.ref obligation link.cited link.justification link.indent hints required
    let proof ← match link.since? with
      | none => prove required
      | some p =>
        let reason ← instantiateMVars (← elabProposition p)
        if reason.hasExprMVar then throwErrorAt p "the reason is not fully determined:{indentExpr reason}"
        let known ← knownReasonProof p "Since" reason
        withLocalDeclD (.num `reason 1) reason fun r => do
          let check (proof : Expr) : TacticM Bool :=
            return (← required proof) && (← usesReason proof (← r.fvarId!.getDecl) known)
          let proof ← prove check
          unless proof.hasSorry || (← usesReason proof (← r.fvarId!.getDecl) known) do
            assertionFails p m!"Since gives{indentExpr reason}\nas the reason for this link, but its justification does not use it"
          return (← mkLambdaFVars #[r] proof).beta #[known]
    -- Only for "Clearly": `(← …)` inside a condition would run the oracle on every link.
    if word == .clearly then
      unless ← closesByInspection claim do
        assertionFails link.ref m!"Clearly presents this step as easy, but it does not close by \
          inspection"
    combined ← match combined with
      | none => pure (some (proof, claim))
      | some (sofar, sofarType) => some <$> mkChain sofar sofarType proof claim
  let some (proof, claim) := combined | throwError "a claim has at least one link"
  let proof ← instantiateMVars proof
  let claim ← instantiateMVars claim
  -- A draft that failed was admitted; its word is not checked against a `sorry`. A word about
  -- the claim alone was checked before the claim was proved.
  unless proof.hasSorry do
    unless claimOnly do
      checkWord word stx fact? recent proof claim cites (hints ++ links.flatMap (·.cited))
    also proof
  for link in links.pop do
    if let some (ref, _) := link.ending then
      throwErrorAt ref "only the last link of a chain can end the claim"
  -- A clause names the fact the sentence leaves: the last link's.
  for link in links.pop do
    if let some clause := link.named? then
      throwErrorAt clause "this names the fact the sentence leaves, which its last link states: \
        put it after the last link"
  return { claim, proof, ending := links.back!.ending, implication, named? := links.back!.named? }

/-- The head `x` of a dotted identifier `x.f…`, with the whole name, if `stx` is one. -/
def dottedHead? (stx : Syntax) : Option (Name × Name) :=
  if !stx.isIdent then none else
  let n := stx.getId.eraseMacroScopes
  match n.components with
  | head :: _ :: _ => some (head, n)
  | _ => none

/-- Explain Lean's "unknown identifier" for dot notation on a name `If` binds, `x.sum` for a new
`x`: Lean reads it only once `x`'s type is known, which nothing gives before the hypothesis `p` is
read. Only the error Lean logged at such a name is rewritten: a name `p` binds
itself, as `μ` in `∀ μ ∈ S, μ.im = 0`, elaborates, and nothing is logged there. -/
def explainDottedNames (p : Syntax) : TermElabM Unit := do
  let fileMap ← getFileMap
  let mut reasons : Array (Lean.Position × MessageData) := #[]
  for stx in p.topDown do
    let some (head, n) := dottedHead? stx | continue
    let some pos := stx.getPos? | continue
    if ((← getLCtx).findFromUserName? head).isNone && (← resolveGlobalName n).isEmpty then
      reasons := reasons.push (fileMap.toPosition pos,
        m!"`{n}` uses dot notation on `{head}`, a name `If` binds, whose type nothing gives \
          before the hypothesis is read: state its type first (`If {head} : τ and …`), or apply \
          the function to `{head}` by its full name")
  Bounds.rewordLogged reasons

/-- The hypothesis of "If p, then q": `p`, with the names it uses that are not yet in scope
bound, as "If u ∈ U" binds `u`, by Lean's own auto-binding, so that a name `p` binds itself,
as `k` in `∑ k, …`, is not. Returns how many it binds, and `fun xs => p`. -/
def ifHypothesis (p : Syntax) : TermElabM (Nat × Expr) := do
  let bound ← withOptions (fun o => (o.setBool `autoImplicit true).setBool `relaxedAutoImplicit true) do
    Term.withAutoBoundImplicit do
      let hypothesis ← classically do
        let hypothesis ← Term.elabTerm p (some (mkSort Lean.Level.zero))
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars hypothesis
      let xs := ((← read).autoBoundImplicitContext.map (·.boundVariables.toArray)).getD #[]
      return (xs.size, ← instantiateMVars (← mkLambdaFVars xs hypothesis))
  explainDottedNames p
  return bound

/-- What a claim's binding comes to (`Binding.read`). -/
structure BindingReading where
  /-- The names that it binds, in order, each where the text first writes it. -/
  names : Array (Name × Syntax)
  /-- `fun xs => p`, `xs` the names and `p` what the binding supposes of them; `True` if it supposes
  nothing. -/
  statement : Expr
  /-- Whether it supposes anything, as `for every k ∈ Fin n` does not. -/
  supposes : Bool
  /-- The text's own formula for all that it supposes, if there is one: a formula's. -/
  formula? : Option Syntax := none

/-- The type over which the group ranges its names, the `τ` of `x : τ`, or of `x ∈ τ` where `τ` is a
type and no set. It is read before the names are bound. -/
def groupType? (g : Binders.Group) : TermElabM (Option Expr) := do
  match g.domain with
  | .type τ =>
    let names := g.names.foldl (init := ({} : NameSet)) fun names x => names.insert x.getId
    return some (← Bounds.explainingUnbound τ names (Term.withSynthesize (Term.elabType τ)))
  | .pred _ "∈" side =>
    let saved ← saveState
    try
      let e ← Term.withoutErrToSorry <| Term.withSynthesize (Term.elabTerm side none)
      if let some carrier ← Binders.typeCarrier? (← instantiateMVars e) then return some carrier
      saved.restore
      return none
    catch _ =>
      saved.restore
      return none
  | _ => return none

/-- Whether the text can speak of `x`: a variable in scope, or a constant. -/
private def isKnown (x : Name) : TermElabM Bool := do
  if let some d := (← getLCtx).findFromUserName? x then return !d.isAuxDecl
  return !(← resolveGlobalName x).isEmpty

/-- The reading of a binding that lists its names. A name's type is open until all is read, since a
later bound or the condition may give it. -/
private partial def readListed (b : Binding) : TermElabM BindingReading :=
  classically <| groups b.groups.toList #[] #[] #[]
where
  proposition (p : Syntax) : TermElabM Expr := Term.elabTermEnsuringType p (some (mkSort .zero))
  /-- `p ∧ q ∧ r`. -/
  conjunction (ps : Array Expr) : Expr :=
    (ps.pop.foldr (init := ps.back?.getD (mkConst ``True)) fun p rest => mkAnd p rest)
  groups (gs : List Binders.Group) (names : Array (Name × Syntax)) (xs said : Array Expr) :
      TermElabM BindingReading := do
    let g :: gs := gs | finish names xs said
    let type? ← groupType? g
    let bound? : Option (Ident → CoreM Term) := match type?, g.domain with
      | none, .pred pred relation side => some fun x =>
        return ⟨← relationSyntax relation x side (Binders.predRelationAtom? pred)⟩
      | _, _ => none
    if let (.listed, #[x], some bound) := (b.form, g.names, bound?) then
      if ← isKnown x.getId then return ← groups gs names xs (said.push (← proposition (← bound x)))
    let rec declare (left : List Ident) (here : Array Expr) : TermElabM BindingReading := do
      if let x :: left := left then
        let type ← type?.getDM (mkFreshTypeMVar)
        return ← withLocalDecl x.getId (if type?.isSome then .default else .implicit) type fun v =>
          declare left (here.push v)
      let states ← match bound? with
        | none => pure #[]
        | some bound => do
          let each ← g.names.mapM fun x => do
            let stated ← bound (Bounds.hiddenIdent x)
            proposition (Bounds.beforeVariable x fun _ => stated)
          pure (each[0]?.map (each[1:].foldl mkAnd ·)).toArray
      groups gs (names ++ g.names.map fun x => (x.getId, x.raw)) (xs ++ here) (said ++ states)
    declare g.names.toList #[]
  finish (names : Array (Name × Syntax)) (xs said : Array Expr) : TermElabM BindingReading := do
    let said ← match b.condition? with
      | some p => pure (said.push (← proposition p))
      | none => pure said
    Term.synthesizeSyntheticMVarsNoPostponing
    let statement ← instantiateMVars (← mkLambdaFVars xs (conjunction said))
    unless statement.hasSyntheticSorry do
      for (x, ref) in names, v in xs do
        if (← instantiateMVars (← inferType v)).hasExprMVar then
          throwErrorAt ref "nothing says what {x} is: give its type, its set or a bound, as in \
            `{x} ∈ ℕ`"
    return { names, statement, supposes := !said.isEmpty }

/-- The reading of the formula of `If p`. "If k ∈ {1, …, n}", written `If k ∈ Fin n`, ranges `k`
over the type and supposes nothing, and `If k ∈ Fin n ∧ q` supposes `q`. -/
private def readFormula (b : Binding) : TermElabM BindingReading := do
  /- The names that the formula `p` binds, and its statement. -/
  let auto (p : Syntax) : TermElabM (Array (Name × Syntax) × Expr) := do
    let (count, statement) ← ifHypothesis p
    let mut names := #[]
    let mut body := statement
    for _ in [:count] do
      let .lam x _ inner _ := body | break
      names := names.push (x, ((Names.identsIn p).find? (·.getId == x)).getD p)
      body := inner
    return (names, statement)
  let ranged? ← match b.groups[0]? with
    | some g => pure ((← classically (groupType? g)).map (g, ·))
    | none => pure none
  let some (g, type) := ranged?
    | let (names, statement) ← auto b.ref
      return { names, statement, supposes := true, formula? := some b.ref }
  let x := g.names[0]!
  withLocalDecl x.getId .default type fun v => do
    let names := #[(x.getId, x.raw)]
    let some p := b.condition?
      | return { names, statement := ← mkLambdaFVars #[v] (mkConst ``True), supposes := false }
    let (new, statement) ← auto p
    if let some other := new[0]? then
      let words (stx : Syntax) : String := (Binders.written? stx).getD "p"
      throwErrorAt other.2 m!"{other.1} has no meaning here: to bind it too, write \
        `If {words b.ref[0]} and {words p}, then …`"
    let statement ← mkLambdaFVars #[v] statement
    return { names, statement, supposes := true, formula? := some p }

/-- What the binding says here: the names that it binds, in order, each at its type, and what it
supposes of them. The one reading of a binding, for the elaborator, the validator and the
certificate. -/
def Binding.read (b : Binding) : TermElabM BindingReading :=
  match b.form with
  | .formula => readFormula b
  | .listed => readListed b
  | .range => Bounds.withoutNames ((Binders.namesOf b.groups).map (·.getId)) (readListed b)

/-- `k` where the names that the binding binds are declared, and then `this`, what it supposes of
them, if anything: `k` is given these, and how many are names. A name that already has a meaning is
not bound again, except by a range (`Names.refuseBoundName`). -/
def underBinding {α : Type} [Inhabited α] (b : Binding) (k : Array Expr → Nat → TacticM α) :
    TacticM α := do
  let reading ← b.read
  let mut scope ← Names.scopeHere
  for (x, ref) in reading.names do
    Names.refuseBoundName scope x ref (if b.form == .range then none else some Names.chooseAnother)
    scope := scope.enter x
  let count := reading.names.size
  lambdaBoundedTelescope reading.statement count fun xs p =>
    if reading.supposes then withLocalDeclD `this p fun h => k (xs.push h) count else k xs count

/-- `∀ xs, body` with the first `count` binders explicit: the variables of "If u ∈ U, then
…", which auto-binding makes implicit. -/
def explicitBinders : Nat → Expr → Expr
  | count + 1, .forallE n type body _ => .forallE n type (explicitBinders count body) .default
  | _, e => e

/-- `completing the proof`: no goal of the whole proof remains. -/
def checkComplete (ref : Syntax) : TacticM Unit := do
  let remaining ← openGoalsOfProof
  unless remaining.isEmpty do
    assertionFails ref m!"`completing the proof`, but {remaining.length} goal(s) remain, \
      the first being{indentD (MessageData.ofGoal remaining[0]!)}"

/-- What a `Take` makes of a goal that says that something exists. Each is said of the witness. -/
structure Taking where
  /-- The type of the witness. -/
  type : Expr
  /-- The bound that the `Take` has to prove, where the goal writes one. -/
  bound? : Option Expr
  /-- The goal that follows. -/
  rest : Expr
  /-- That the witness is the only one, the goal after that one, where the goal says so. -/
  only? : Option Expr

/-- What `Take` makes of `goal`, if it says that something exists: `Rule.takeUnique` or
`Rule.takeUniqueBounded` where that applies, and otherwise `Rule.take` or `Rule.takeBounded`. -/
def taking? (goal : Expr) : MetaM (Option Taking) := do
  let some { type, property, .. } ← existentialOf? goal | return none
  let (args, _, unique) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels ``Rule.takeUnique))
  if ← isDefEq unique goal then
    let property ← instantiateMVars args[1]!
    let bounded? := (← uniqueProperty? goal).bind existentialBound?
    let only ← withLocalDeclD `t type fun t => do
      let only ← withLocalDeclD `y type fun y => do
        mkForallFVars #[y] (← mkArrow (property.beta #[y]) (← mkEq y t))
      mkLambdaFVars #[t] only
    return some { type, bound? := bounded?.map (·.1), rest := (bounded?.map (·.2)).getD property, only? := some only }
  let bounded? := (← whnfR goal).app2? ``Exists |>.bind fun (_, property) => existentialBound? property
  return some { type, bound? := bounded?.map (·.1), rest := (bounded?.map (·.2)).getD property, only? := none }

/-- The witnesses, each with what its `Take` makes of the goal, after which `claim` is the goal `target` for
the reader (`provesGoal`), if there are such. The claim itself fixes them. -/
partial def takesFor? (claim target : Expr) (taken : Array (Expr × Taking) := #[]) :
    TacticM (Option (Array (Expr × Taking))) := do
  unless taken.isEmpty do
    let saved ← saveState
    if (← provesGoal claim (← mkFreshExprMVar claim) target (unfold := true)).isSome then
      let fixed ← taken.mapM fun (witness, taking) => return (← instantiateMVars witness, taking)
      unless fixed.any (·.1.hasExprMVar) do return some fixed
    saved.restore
  let some taking ← taking? target | return none
  let witness ← mkFreshExprMVar taking.type
  takesFor? claim (taking.rest.beta #[witness]) (taken.push (witness, taking))

/-- How a `Take` before the sentence begins: where only that sentence says that the goal is the condition `aim?`,
the `Take` must say so first. -/
def takeLead (aim? : Option String) : String := aim?.elim "Take" (s!"To prove that {·} holds, take")

/-- The advice to write a `Take` of each of `taken` before the sentence (`takeLead`), and to prove what they
leave after it. Several share one, but a `Take` of the only one stands alone. -/
def takeAdvice (taken : Array (Expr × Taking)) (aim? : Option String) : MetaM MessageData := do
  let sentences := taken.toList.splitBy fun (_, a) (_, b) => a.only?.isNone && b.only?.isNone
  let written ← sentences.zipIdx.mapM fun (taken, i) => do
    let bounds := taken.filterMap fun (witness, taking) => taking.bound?.map (·.beta #[witness])
    let known ← bounds.allM fun bound => do
      (← mkFreshExprSyntheticOpaqueMVar bound).mvarId!.assumptionCore
    let sentence := s!"{takeLead (guard (i == 0) *> aim?)} {", ".intercalate (← taken.mapM (inlineFormula ·.1))}"
    if bounds.isEmpty then return m!"`{sentence}`"
    if known then return m!"`{sentence} := by assumption`"
    let proved ← bounds.mapM fun bound => return m!"`{← inlineFormula bound}`"
    return m!"`{sentence}`, justified by a proof of {.andList proved},"
  let left ← taken.toList.reverse.filterMapM fun (witness, taking) => taking.only?.mapM fun only => do
    return m!"that {witness} is the only one:{indentExpr (only.beta #[witness])}"
  let after := if left.isEmpty then m!"." else m!", and prove after it {MessageData.joinSep left "\nand "}"
  return m!"write {MessageData.joinSep written " and then "} before this sentence{after}"

/-- What to write where the goal `target` says that something exists and `claim`, which the text says
is the goal, is not the goal for the witnesses that the goal's letters name here (`namedWitness?`): the
`Take`s after which the claim is the goal, if there are such (`takesFor?`); or else the goal for what its
letters name; or, where a letter names nothing here, that a `Take` must say what it is. `aim?` is as for
`takeLead`. -/
def witnessNote (claim target : Expr) (aim? : Option String) : TacticM MessageData := withoutModifyingState do
  let taken? ← takesFor? claim target
  let mut goal := Goal.stated target target
  let mut letters : Array MessageData := #[]
  let mut unnamed? : Option MessageData := none
  repeat
    -- Of the ∃s that the `Take`s would take, or of all.
    if taken?.any (·.size == letters.size) then break
    let some found ← existential? goal | break
    let named? ← namedWitness? found
    if named?.isNone then
      unnamed? := unnamed? <|> some (match found.letter? with
        | some letter => m!"No variable of type {found.type} is named {letter} here"
        | none => m!"The goal itself writes no letter for its witness")
    letters := letters.push (found.letter?.elim m!"" (m!"{·}"))
    goal := found.at (← named?.getDM (mkFreshExprMVar found.type))
  if letters.isEmpty then return m!""
  let why := unnamed?.getD m!"The claim is not about the {.andList letters.toList} here"
  if let some taken := taken? then return m!"\n{why}: {← takeAdvice taken aim?}"
  if unnamed?.isNone then
    return m!"\nFor the {.andList letters.toList} here the goal is{indentExpr goal.recorded}"
  return m!"\n{why}: write `{takeLead aim?}` and what it is before this sentence."

/-- Where `claim` and the goal `target` print alike but differ, as `0 ≤ 0` of naturals and of
integers, a line showing them so that the difference shows: with the types of their numerals,
or else with every argument. -/
def alikeNote (claim target : Expr) : MetaM MessageData := do
  let shown (e : Expr) : MetaM String := return toString (← ppExpr e)
  unless (← shown claim) == (← shown target) do return m!""
  let views : List (String × (Options → Options)) :=
    [("the types of their numerals", (·.setBool `pp.numericTypes true)),
     ("every argument", (·.setBool `pp.explicit true))]
  for (what, view) in views do
    let (c, t) ← withOptions view do return (← shown claim, ← shown target)
    if c != t then
      return m!"\nThe two print alike but differ; shown with {what}, the claim is\
        {indentD c}\nand the goal is{indentD t}"
  return m!""

/-- Conclude the implication open from condition `aStx` with condition `bStx`: the claim
closes the main goal, a goal of that implication (`Rule.implied`), and after it no goal of
the implication may remain. If the main goal is the implication's own, whose conclusion
no sentence has named, it is condition (b). The equivalence is then proved if the
implications connect every condition. -/
def concludeImplication (ref aStx bStx : Syntax) (claim proof : Expr) : TacticM Unit :=
    withMainContext do
  let some (from_, resume) ← openImplicationOfProof?
    | throwErrorAt ref "the text concludes an implication, but none is open"
  let some (list, conditions) ← conditionsOfProof
    | throwErrorAt ref "the text concludes an implication, but the result is not that \
        conditions are equivalent"
  let a ← Labels.labelIndex aStx conditions.size
  let b ← Labels.labelIndex bStx conditions.size
  let named := conditions[b]!
  let letter := Conditions.letter
  unless a == from_ do
    throwErrorAt aStx m!"the implication open is from ({letter from_}), but the text concludes \
      one from ({letter a})"
  -- The implication, the fact the proof returns with: `(a) → T`.
  let some implication := (← resume.getDecl).lctx.lastDecl
    | throwErrorAt ref "the implication open has no fact to return with"
  let .forallE _ _ conclusion _ := (← instantiateMVars implication.type).consumeMData
    | throwErrorAt ref "the implication open is not an implication"
  let aim? := if conclusion.isMVar then some s!"({letter b})" else none
  match conclusion with
  | .mvar open_ => open_.assign named
  | conclusion =>
    unless ← isDefEq conclusion named do
      throwErrorAt bStx m!"the implication open from ({letter a}) concludes{indentExpr conclusion}\
        \nwhich is not condition ({letter b}){indentExpr named}"
  let target ← instantiateMVars (← getMainTarget)
  let some closing ← provesGoal claim proof target (unfold := true)
    | throwErrorAt ref m!"the text concludes that ({letter a}) implies ({letter b}) with this \
        claim, but the claim is{indentExpr claim}\nand the goal is{indentExpr target}\
        {← witnessNote claim target aim?}{← alikeNote claim target}"
  closeMainGoal `Arta (mkAppN (mkConst ``Rule.implied)
    #[list, mkNatLit a, mkNatLit b, target, closing])
  -- The whole proof's goals, not only the block's: in a case, the implication ends only in its
  -- last, every earlier case complete.
  let remaining ← openGoalsOfProof
  unless remaining.head? == some resume do
    throwErrorAt ref m!"the text concludes that ({letter a}) implies ({letter b}), but a goal of \
      the implication remains:{indentD (MessageData.ofGoal remaining[0]!)}"
  discard <| Conditions.closeEquivalence? resume

/-- Close `falsity`, a goal `False` in whose context `claimed` is a fact, by `absurd` from
`claimed` and the latest fact before it that it negates or that negates it, if there is one,
or a conjunct of either, as `q` contradicts `p ∧ ¬ q`. The negation must be visible, up to
reducible unfolding, as `x ∉ S` negates `x ∈ S`: nothing is computed, which for a claim in
`ZMod p` could otherwise run unbounded. -/
def directContradiction (falsity : MVarId) (claimed : FVarId) : MetaM Bool :=
    falsity.withContext <| withReducible do
  let claim := mkFVar claimed
  let claimParts ← conjunctsOf (← inferType claim) claim
  let facts := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
    !d.isImplementationDetail && d.fvarId != claimed
  for fact in facts.reverse do
    unless ← isProp fact.type do continue
    for (_, factPart) in ← conjunctsOf fact.type fact.toExpr do
      for (_, claimPart) in claimParts do
        for (p, notP) in [(factPart, claimPart), (claimPart, factPart)] do
          let saved ← saveState
          try
            let proof ← mkAppOptM ``absurd #[none, some (mkConst ``False), some p, some notP]
            falsity.assign proof
            return true
          catch _ => saved.restore
  return false

/-- The constructor `e` visibly applies, and its fields: of an application of one, a numeral,
or `n + k`, a successor, as Lean writes it. Reducible unfolding only, as of a notation's own
definitions, and no metadata. -/
def visibleConstructor? (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let e ← whnfR (← instantiateMVars e)
  if let some (c, args) ← constructorApp? e then
    return some (c.name, args.extract c.numParams args.size)
  let some (base, k) ← (isOffset? e).run | return none
  if k == 0 then return none
  let predecessor ← if k == 1 then pure base else mkAdd base (mkNatLit (k - 1))
  return some (``Nat.succ, #[predecessor])

/-- Whether `a` and `b` are visibly different values: applications of different constructors,
numerals and `n + 1` among them, or of one constructor to visibly different fields, as
`none` and `some v`, or `some (C x)` and `some (D y)`. Nothing is computed: an application of
a function is no constructor, whatever its value. -/
partial def visiblyDistinct (a b : Expr) : MetaM Bool := do
  let some (ca, aFields) ← visibleConstructor? a | return false
  let some (cb, bFields) ← visibleConstructor? b | return false
  if ca != cb then return true
  (aFields.zip bFields).anyM fun (x, y) => visiblyDistinct x y

/-- A proof of `False` from `h₁` and `h₂`, two equations that give one side visibly different
values (`visiblyDistinct`), as `b = true` and `b = false`, if they are such. -/
def equationsClash? (h₁ h₂ : Expr) : MetaM (Option Expr) := do
  let some (_, l₁, r₁) := (← whnfR (← instantiateMVars (← inferType h₁))).eq? | return none
  let some (_, l₂, r₂) := (← whnfR (← instantiateMVars (← inferType h₂))).eq? | return none
  -- The equation between the two values, by whichever sides the equations visibly share:
  -- reducible unfolding only, as nothing is computed.
  let same (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)
  let joined? ← if ← same l₁ l₂ then some <$> mkEqTrans (← mkEqSymm h₁) h₂
    else if ← same l₁ r₂ then some <$> mkEqTrans h₂ h₁
    else if ← same r₁ l₂ then some <$> mkEqTrans h₁ h₂
    else if ← same r₁ r₂ then some <$> mkEqTrans h₁ (← mkEqSymm h₂)
    else pure none
  let some joined := joined? | return none
  let some (_, a, b) := (← whnfR (← inferType joined)).eq? | return none
  unless ← visiblyDistinct a b do return none
  let falsity ← mkFreshExprMVar (mkConst ``False)
  let (clash, g) ← (← falsity.mvarId!.assert `clash (← inferType joined) joined).intro1P
  let saved ← saveState
  try
    unless (← g.cases clash).isEmpty do saved.restore; return none
  catch _ => saved.restore; return none
  instantiateMVars falsity

/-- A proof of `p` from `fact`, of `type`: `fact` itself, or the projection of a conjunct of
it, by reducible unfolding only. -/
partial def conjunctProof? (p fact type : Expr) : MetaM (Option Expr) := do
  if ← withReducible (isDefEq type p) then return some fact
  let some (a, b) := (← whnfR type).and? | return none
  if let some found ← conjunctProof? p (mkApp3 (mkConst ``And.left) a b fact) a then
    return some found
  conjunctProof? p (mkApp3 (mkConst ``And.right) a b fact) b

/-- A proof of `p` that is visibly in the context: a hypothesis stating it, or a conjunct of
one. -/
def visibleFact? (p : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some found ← conjunctProof? p d.toExpr (← instantiateMVars d.type) then
      return some found
  return none

/-- The statement of a hypothesis of `goal` that visibly refutes it, the refutation assigned:
`False`; the negation of another hypothesis, or of an equation whose sides are the same, as
`none ≠ none`; an equation of visibly different values (`visiblyDistinct`), as
`none = some v`, refuted as an inversion's case analysis refutes a rule; or two equations that
give one side visibly different values, their conjunction then the statement. -/
def refuteByHypothesis? (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← whnfR (← instantiateMVars d.type)
    if type.isFalse then
      goal.assign (← mkFalseElim (← goal.getType) d.toExpr)
      return some d.type
    if let some p := type.not? then
      let p ← instantiateMVars p
      let proof? ← match p.eq? with
        | some (_, a, b) => do
          if ← withReducible (isDefEq a b) then pure (some (← mkEqRefl a)) else pure none
        | none => pure none
      let proof? ← match proof? with
        | some proof => pure (some proof)
        | none => visibleFact? p
      if let some proof := proof? then
        goal.assign (← mkAbsurd (← goal.getType) proof d.toExpr)
        return some d.type
    let sides := match type.eq?, type.heq? with
      | some (_, a, b), _ => some (a, b)
      | none, some (_, a, _, b) => some (a, b)
      | none, none => none
    let some (a, b) := sides | continue
    unless ← visiblyDistinct a b do continue
    let saved ← saveState
    try
      if (← goal.cases d.fvarId).isEmpty then return some d.type
      saved.restore
    catch _ => saved.restore
  -- Or two equations that give one side visibly different values, `l[n]? = some m` and
  -- `l[n]? = none`.
  -- Only an equation with a side that is visibly a constructor's value can clash with another.
  let equations ← (← getLCtx).decls.toArray.filterMap id |>.filterM fun d => do
    if d.isImplementationDetail then return false
    let some (_, a, b) := (← whnfR (← instantiateMVars d.type)).eq? | return false
    return (← visibleConstructor? a).isSome || (← visibleConstructor? b).isSome
  for (d₁, i) in equations.zipIdx do
    for d₂ in equations.extract (i + 1) equations.size do
      if let some proof ← equationsClash? d₁.toExpr d₂.toExpr then
        goal.assign (← mkFalseElim (← goal.getType) proof)
        return some (mkAnd d₁.type d₂.type)
  return none

/-- Close `falsity`, a goal `False` in whose context `claimed` is the claim, by the claim's
contradiction with one of `cited`, facts or results, as "which contradicts X": `absurd` between
the claim and the cited fact, or a cited result instantiated so that it negates the claim, or
the claim negates it. Whether it did. -/
def contradictWith (falsity : MVarId) (claimed : FVarId) (cited : Array Syntax) :
    TacticM Bool := falsity.withContext do
  let claim := mkFVar claimed
  for c in ← Numbering.resolveCitations cited do
    let saved ← saveState
    let t? ← try some <$> elabCited c catch error =>
      if error.isRuntime || error.isInterrupt then throw error
      pure none
    let some t := t? | saved.restore; continue
    -- The cited fact applied to as many of its premises as make it negate the claim, or be
    -- negated by it: `n ≠ 3` itself, not `n = 3 → False` applied to one more.
    let arity := (← forallMetaTelescopeReducing (← inferType t)).1.size
    for k in (List.range (arity + 1)).reverse do
      let s ← saveState
      let (args, binders, _) ← forallMetaTelescopeReducing (← inferType t) (some k)
      let applied := mkAppN t args
      for (p, notP) in [(claim, applied), (applied, claim)] do
        let s' ← saveState
        if ← absurdBetween falsity p notP args binders then return true
        s'.restore
      s.restore
    saved.restore
  return false
where
  /-- The cited term `c`, elaborated, its instances left to wait for what fixes their types,
  as the claim may be all that fixes them (`absurdBetween`). -/
  elabCited (c : Syntax) : TacticM Expr := do
    let t ← Term.withoutErrToSorry (Term.elabTerm c none)
    Term.synthesizeSyntheticMVars (postpone := .yes)
    instantiateMVars t
  /-- Close `falsity` by `absurd p notP`, the premises `args` (bound as `binders`) of a cited
  result that it does not fix found among the facts of the argument, or, for an instance,
  synthesized, as are the instances the cited result waits for, once the claim has fixed
  their types. -/
  absurdBetween (falsity : MVarId) (p notP : Expr) (args : Array Expr)
      (binders : Array BinderInfo) : TacticM Bool := do
    try
      -- Unified here, not at a new depth as `mkAppM` would, so that the cited result's
      -- premises the claim fixes are assigned.
      let a ← inferType p
      -- `p` and its negation, or two equations giving one side different values.
      let proof ← if ← isDefEq (← inferType notP) (mkNot a) then
          pure (mkApp4 (mkConst ``absurd [Level.zero]) a (mkConst ``False) p notP)
        else match ← equationsClash? p notP with
          | some proof => pure proof
          | none => return false
      for (arg, binder) in args.zip binders do
        let arg ← instantiateMVars arg
        if arg.isMVar then
          let premise ← instantiateMVars (← inferType arg)
          if binder.isInstImplicit then
            arg.mvarId!.assign (← synthInstance premise)
            continue
          let found ← (← getLCtx).findDeclRevM? fun d => do
            if d.isImplementationDetail then return none
            return if ← isDefEq d.type premise then some d else none
          match found with
          | some decl => arg.mvarId!.assign decl.toExpr
          | none => return false
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasExprMVar then return false
      falsity.assign proof
      return true
    catch error =>
      if error.isRuntime || error.isInterrupt then throw error
      return false

/-- Report each of `cited`, what the text says a fact contradicts, that the contradiction
`falsity` closed by `contradictWith` does not use: "contradicts X and Y" says it involves each, as
the validator checks (`checkContradicted`), while `contradictWith` finds a contradiction with one.
A contradiction admitted, not found, is not checked. -/
def reportUncontradicted (ref : Syntax) (falsity : MVarId) (cited : Array Syntax) :
    TacticM Unit := falsity.withContext do
  let proof ← instantiateMVars (mkMVar falsity)
  if proof.hasSyntheticSorry then return
  for c in ← Numbering.resolveCitations cited do
    unless ← usesCitation proof #[c] do
      assertionFails ref m!"the contradiction does not involve {c}, which the text says the fact \
        contradicts"

/-- Why `claim` is not the goal `target`, if it states again a bound a `Take` took with what
remains (`restatedTakenBound?`): a line for a message that the claim is not the goal. -/
def restatedBoundNote (claim target : Expr) : MetaM MessageData := do
  let some taken ← restatedTakenBound? claim target | return m!""
  return m!"\n{← takenBoundMessage taken s!"state only what remains, `{← inlineFormula target}`"}"

/--
Continue the proof with a proved claim: close the goal if the claim states it (as its
ending may require), close any goal by a contradiction, or else add the claim as the fact
`this`. Every case applies its rule. When the claim is already the fact `this`, as after
a reasoned claim's (`Arta.sinceWith`), `asFact` is false and it is not added again.
-/
def useClaim (proved : ProvedClaim) (asFact : Bool := true) (final : Bool := true) :
    TacticM Unit := withMainContext do
  let { claim, proof, ending, implication, named?, .. } := proved
  -- A claim that consequences follow is a fact for them, whatever it states.
  unless final do
    if let some (ref, _) := ending then
      throwErrorAt ref "a claim that consequences follow cannot end the argument; end the last \
        consequence instead"
    if let some clause := named? then
      throwErrorAt clause "this names the fact the sentence leaves, which its last consequence \
        states: put it after the last consequence"
    if asFact then noteFact claim proof
    return
  -- `Then p, and call this h`: the fact, noted, and named as `(h) S` names it,
  -- a second `Rule.note` of it; a claim that is the goal leaves no fact to name. A claim already
  -- the fact `this`, as after a reasoned claim (`Because r, p, and call this h`), is named as it is,
  -- not noted again, which the validator would read as a second `this`.
  if let some clause := named? then
    checkNamingWord clause
    let name ← namedHypothesis clause[4]
    let saved ← saveState
    let closes := (← provesGoal claim proof (← getMainTarget)).isSome
    saved.restore
    if closes then
      throwErrorAt clause m!"this names the fact the sentence leaves, but the claim is the goal, \
        so no later sentence could cite {name}: end it `, as desired`"
    if asFact then noteFact claim proof
    withMainContext do
      let goal ← getMainGoal
      let some fact := (← getLCtx).lastDecl | throwErrorAt clause "the claim leaves no fact"
      let target ← goal.getType
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkArrow fact.type target)
      goal.assign (mkAppN (mkConst ``Rule.note) #[fact.type, target, fact.toExpr, rest])
      let (_, named) ← rest.mvarId!.intro name
      replaceMainGoal [named]
    return
  -- The claim concludes the implication its ending names, or, as "(a) implies (b)" within
  -- the implication open from (a), the one it states.
  let concluded ← match ending, implication with
    | some (ref, .implies), _ =>
      let some stated := implicationIn? ref | throwErrorAt ref "the ending names no implication"
      concludeImplication ref stated[0] stated[2] claim proof
      pure true
    | some (_, .contradiction), _ | _, none => pure false
    | _, some (a, _, stated) =>
      if (← openImplicationOfProof?).map (·.1) == some a then
        concludeImplication stated stated[0] stated[2] claim proof
        pure true
      else pure false
  if concluded then
    if let some (ref, .completing) := ending then checkComplete ref
    return
  let target ← getMainTarget
  match ending with
  | some (_, .implies) => pure ()  -- concluded above
  | some (ref, .desired) | some (ref, .completing) =>
    let some closing ← provesGoal claim proof target (unfold := true)
      | throwErrorAt ref m!"the ending says this claim is the goal, but the claim is\
          {indentExpr claim}\nand the goal is{indentExpr target}{← restatedBoundNote claim target}\
          {← witnessNote claim target none}{← alikeNote claim target}"
    closeMainGoal `Arta closing
    if ending.map (·.2) == some .completing then checkComplete ref
    -- `, completing the proof of (a)`: no goal of part (a) remains. A label of no part, neither a
    -- letter nor a label the statement declares, completes none.
    if let some written := partCompletedLabel? ref then
      if (partCompleted? (← getEnv) ref).isNone then
        throwErrorAt written m!"`completing the proof of {Labels.spelling written}`, but no part is \
          labelled so: a part's label is a letter, or one the statement declares"
    if let some label := partCompleted? (← getEnv) ref then
      if let some next := (← getUnsolvedGoals).head? then
        unless (← next.getTag).eraseMacroScopes == .mkSimple s!"part_{Char.ofNat (label.toNat + 1)}" do
          assertionFails ref m!"`completing the proof of ({label})`, but a goal of it remains:\
            {indentD (MessageData.ofGoal next)}"
  | some (ref, .contradiction) =>
    -- `absurd` derives `False` from the claim, which it must use.
    let absurd ← mkFreshExprSyntheticOpaqueMVar (← mkArrow claim (mkConst ``False))
    let (claimed, falsity) ← absurd.mvarId!.intro `this
    -- A list written as Lean writes one, `which contradicts X, Y`, is refused.
    if let some list := endingContradictedList? ref then refuseListedAfter list[0] list[1].getArgs
    let cited := endingContradicts ref
    -- A contradiction not found is reported, and admitted, as a draft not found is, so that
    -- the rest of the proof still checks.
    let admit (message : MessageData) : TacticM Unit := do
      assertionFails ref message
      falsity.assign (← mkSorry (mkConst ``False) (synthetic := true))
    if !cited.isEmpty then
      -- `, which contradicts X`: the contradiction is with `X`.
      unless ← contradictWith falsity claimed cited do
        admit m!"the claim{indentExpr claim}\ncontradicts none of what the text says it \
          contradicts"
      reportUncontradicted ref falsity cited
    -- The claim contradicts the latest fact it negates, or that negates it, as "But e ≠ 0, a
    -- contradiction" contradicts the case just supposed; only failing that, what inspection finds.
    else unless ← (directContradiction falsity claimed : TacticM Bool) <||> isEvident falsity do
      admit m!"`a contradiction`, but no contradiction with the claim closes by inspection; \
        state what it contradicts"
    let absurd ← instantiateMVars absurd
    let uses ← falsity.withContext do
      let falsity ← instantiateMVars (mkMVar falsity)
      pure (falsity.hasSyntheticSorry || (← usesFact falsity #[← claimed.getDecl]))
    unless uses do
      assertionFails ref m!"`a contradiction`, but the contradiction does not involve the claim: \
        what precedes it is already contradictory"
    closeMainGoal `Arta (mkAppN (mkConst ``Rule.contradiction) #[claim, target, proof, absurd])
  | none =>
    if let some closing ← provesGoal claim proof target then
      closeMainGoal `Arta closing
    else if asFact then
      -- A claim that states again a bound `Take` took, with what remains, was written for the
      -- goal: as a fact it would leave the goal open at the end of the proof.
      if let some taken ← restatedTakenBound? claim target then
        throwError (← takenBoundMessage taken
          s!"state only what remains, `{← inlineFormula target}`")
      noteFact claim proof
      -- A fact about the conditions may complete the equivalence.
      discard <| Conditions.closeEquivalence? (← getMainGoal)

/-- The refusal of the consequence `chain` of a claim under the binding `b` where its conclusion names
nothing that `b` binds, `xs`: there may be nothing of the kind, and the conclusion is then not known.
But a conclusion that ends in a contradiction, `contradicts`, refutes what an `If` supposes, and that
names what the `If` binds. A range supposes nothing. -/
def namesWhatIsBound (b : Binding) (chain : Syntax) (contradicts : Bool) (xs : Array Expr)
    (conclusion : Expr) : MetaM (Except Misread Unit) := do
  if contradicts && b.form != .range then return .ok ()
  let conclusion ← instantiateMVars conclusion
  if xs.isEmpty || xs.any (conclusion.containsFVar ·.fvarId!) then return .ok ()
  let names ← xs.mapM fun x => return (← x.fvarId!.getUserName).eraseMacroScopes.toString
  let none_ := if h : names.size = 1 then s!"no {names[0]}"
    else s!"none of {", ".intercalate names.toList}"
  let stated := if chain[1].getNumArgs == 0 then (Binders.written? chain[0][0]).getD "q" else "q"
  let (known, advice) := if b.form == .range then
      let range := (Binders.written? b.ref).getD "for every x ∈ S"
      (s!"{range}, and there may be none", s!"{range.capitalize}, {stated}")
    else
      let supposed := (Binders.written? b.ref).getD "x ∈ S"
      (s!"if {supposed}, which may hold for none", s!"If {supposed}, then {stated}")
  return .error (chain[0][0], s!"this conclusion names {none_}, so it is known only {known}: give it \
    a sentence of its own, or say `{advice}`")

/-- The claim "if `b`, then" the claim `chain` of the sentence `stx` states, proved in the context
of the variables `b` binds and of `this`, what it supposes; for a consequence, also of `this`, the
claim before it, `previous` applied to them. Then its consequences, under `b` too. -/
def proveIfClaim (stx : Syntax) (b : Binding) (chain : Syntax) (word : Word)
    (previous? : Option Expr) (also : Assertion := fun _ => pure ()) (hints : Array Syntax := #[])
    (ranged : Bool := false) : TacticM ProvedClaim := withMainContext <| withAssertionAmbient do
  -- A claim over a range is a claim of the argument as it stands: its word's assertion
  -- concerns the facts here, not the range's variable.
  let outside : Option (Option LocalDecl × Array LocalDecl) ←
    if ranged then pure (some (← lastFact, ← recentFacts)) else pure none
  -- `If p, then q, a contradiction`: the ending applies under `p`, so the conclusion is the
  -- `False` that `q` and its contradiction give, and the claim is `¬ p` ( ;
  -- the specification, D7).
  let contradicts := (← linksOf chain).back?.any (·.ending matches some (_, .contradiction))
  let inContext (binders : Array Expr) (count : Nat) : TacticM ProvedClaim := do
    -- "The equation above" is the latest equation where the claim is proved, so a hypothesis of
    -- the claim's own range that is an equation, `q for all x ≠ 0`, would be read in its place.
    if word == .equation then
      if ← binders.anyM fun b => return statesEquation (← instantiateMVars (← inferType b)) then
        throwErrorAt stx "`The equation above` before a claim whose range supposes an equation \
          would read that supposition: name the equation and cite it, `By h, q for all x ≠ 0`"
    let proveStated : TacticM ProvedClaim := do
      let proved ← proveClaim stx chain word also hints outside
      if previous?.isSome then
        orRefuse (← namesWhatIsBound b chain contradicts (binders.extract 0 count) proved.claim)
      return proved
    let prove : TacticM ProvedClaim := do
      let goals ← getGoals
      if contradicts then
        let falsity ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        setGoals [falsity.mvarId!]
        try
          useClaim (← proveStated) (asFact := false)
          pure { claim := mkConst ``False, proof := ← instantiateMVars falsity, ending := none }
        finally setGoals goals
      else
        setGoals [(← mkFreshExprMVar (mkConst ``True)).mvarId!]
        try proveStated finally setGoals goals
    let conclusion ← match previous? with
      | none => prove
      | some previous =>
        let before := mkAppN previous binders
        withLocalDeclD `this (← inferType before) fun h' => do
          let conclusion ← prove
          pure { conclusion with proof := (← mkLambdaFVars #[h'] conclusion.proof).beta #[before] }
    return { conclusion with
      claim := explicitBinders count (← mkForallFVars binders conclusion.claim)
      proof := ← mkLambdaFVars binders conclusion.proof
      binds := ← (binders.extract 0 count).mapM fun x => return (← x.fvarId!.getUserName) }
  underBinding b inContext

/-- Prove the claim "if `b`, then" the claim `chain` states (`proveIfClaim`), then continue
with it and its consequences, which hold under `b` too. -/
partial def elabIfClaim (stx : Syntax) (b : Binding) (chain : Syntax) (word : Word)
    (previous? : Option Expr) (also : Assertion := fun _ => pure ()) (hints : Array Syntax := #[])
    (ranged : Bool := false) : TacticM Unit := withMainContext do
  let proved ← proveIfClaim stx b chain word previous? also hints ranged
  let more := consequencesOf chain
  useClaim proved (final := more.isEmpty)
  if let c :: rest := more then
    let some fact := (← (← getMainGoal).getDecl).lctx.lastDecl
      | throwErrorAt c "the claim before this consequence is not a fact"
    let enclosing := Enclosing.ofClaim b (some proved.binds)
    let under? ← orRefuse (bindingUnder enclosing (consequenceChain c rest))
    elabIfClaim c (under?.getD b) (consequenceChain c rest) (consequenceWord c) (some fact.toExpr)

/-- Elaborate the consequences `more` of a claim just used, each a claim that follows from
the one before it. A consequence for every value in a range, "so T|G(λₖ, T) = λₖ(I + Tₖ/λₖ)
for each k", is the claim "if k ∈ Fin m, then …", the consequences after it under the range
too. -/
def elabConsequences : List Syntax → TacticM Unit
  | [] => pure ()
  | c :: more => do
    if let some range ← orRefuse (bindingUnder none (consequenceChain c more)) then
      return ← elabIfClaim c range (consequenceChain c more) (consequenceWord c) none
        (ranged := true)
    useClaim (← proveClaim c (consequenceChain c []) (consequenceWord c)) (final := more.isEmpty)
    elabConsequences more

/-- Elaborate the claim `chain` of the sentence `stx`, then continue the proof with it and its
consequences. A claim for every value in a range, "Thus p(T)v = 0 for all v ∈ V", is the claim "if v
∈ V, then …". -/
def elabClaimChain (stx chain : Syntax) (word : Word) (also : Assertion := fun _ => pure ())
    (hints : Array Syntax := #[]) : TacticM Unit := do
  if let some range ← orRefuse (bindingUnder none chain) then
    return ← elabIfClaim stx range chain word none also hints (ranged := true)
  let more := consequencesOf chain
  useClaim (← proveClaim stx chain word also hints) (final := more.isEmpty)
  elabConsequences more


end Arta
