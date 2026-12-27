import ArtaSemantics.Core

/-!
# The printer

The core text printed back into ArtaReader's surface syntax, for the round trip: `arta check`
prints the certificate's core text and requires it to be the source, sentence by sentence, up to
layout. `ArtaSemantics.PrinterInjective` proves the printer injective, so that the source
determines the core text the checker read.

## Tokens

The printer writes tokens, not a string, so that "up to layout" is exact: no token is layout,
and the round trip compares two lists of tokens. A token is
- a claim word (`Word`), one token for its group of synonyms;
- a phrase (`Phrase`), the fixed words of a form between its slots, `it suffices to show`;
- a relation, `=`, `≤`, `∈`, or punctuation, `,`, `:`, `:=`, `=`, `…`;
- a lead (`Sentence.lead?`), as the core records it: `Then`, `Now`;
- a name the text writes, or a step's number;
- a label, of one kind by its spelling and place: a part's `(a)`, a condition's `(a)`, a fact's
  `(hlen)`, a display's `(2.29)`;
- a formula, opaque;
- a sentence's end, or a block's start or end, as layout shows them;
- `draft` or `implied`, an obligation left undischarged or one nothing discharges, which no
  source has, so that a draft never passes the round trip, as it never passes the check.

The token type is generic in what a formula carries (`Tok φ`). The printer writes `Tok Term`,
each formula the term the core text records for it; the ArtaReader side reads the source as
`Tok String`, each formula its source text. The two agree where they are the same token but for
their formulas, and each formula's text elaborates, in its slot, to the term (`Tok.Agrees`,
`Text.print_determined`).

## One spelling

Where the core merges spellings that assert the same, the printer writes one of them and the
source is normalized to it; where they assert different things, the core keeps them apart, as
`Supposition.byContradiction` keeps `Suppose for a contradiction that p` apart from `Suppose p`.
The printer's spelling is regular, so that a print decodes from its first tokens:
- a claim word is its group, and a phrase stands for its synonyms (`Phrase` says which);
- optional words are dropped: the comma after a claim word or a lead, `that`, `we have`;
- a list's items are joined by `and` and closed by a comma, `X and Y ,`, whatever the source
  writes between them;
- a claim's binders come first, `if … then`, and a link's obligation before its chain's ending;
- every field of the core is printed, so that what the source leaves implicit, the printer
  writes: a binding's property and its set as a type, the names `If p` binds, the goal of `The
  desired result follows`, the supposition of `Suppose not`, a case's constructor and fields.

## What the ArtaReader side does

`arta check` tokenizes each sentence from its parse tree, in source order, and requires each
token to agree with the printed core text's (`Tok.AgreeAll`):
1. a claim word as its group in ArtaReader's word table, and a lead as the validator records it;
2. a form's fixed words as the phrase printed for its core value, its optional words dropped;
3. names, labels, and numbers as written, and each formula slot's text as one formula;
4. `stop` after each sentence, and `indent` and `dedent` around each block;
5. lists, endings, and binders in the printer's order and form, and what the source leaves
   implicit, inserted: each implicit formula elaborated from the slot that implies it (a bound
   `x ∈ S` implies the property `x ∈ S`), or, where the relation itself pins the term (the goal
   of `The desired result follows`, the negation of `Suppose not`), any term; and the discharge
   of a contradiction, which the source never justifies, `by inspection`.
The synonyms it maps:
- the consequence leads, `which implies that`, `which shows that`, `thus`, `hence`, `showing
  that`: `so`;
- `, as required`, `, as claimed`: `, as desired`; `, contradicting X`: `, which contradicts X`;
  `, a contradiction`, `, which contradicts X`, and `This contradicts X`, each followed by `by
  inspection`, the contradiction ArtaReader finds;
  `, proving that (a) implies (b)`: `, completing the proof that (a) implies (b)`;
- `If p, then q`, `q for every x ∈ S`, and a chain from `∀ x, s`: `if <binders> then q`;
  `If x ∈ T ∧ q`, its bound and the further property after it, `if x ∈ T ∧ q such that <the
  bound's property> as the type <T> then`;
  a consequence of the first two, `which implies that r`, `so if <binders> then r`, the binders
  it holds under written again (`Consequence`);
- `The desired result follows from X`: `by X , this is the desired result`; `If p, then the
  desired result holds`: its own phrases, `if <binders> then the desired result holds`, the goal
  left implicit, as the relation compares it;
- `There exist` and `There is`: `choose`; typed witnesses, `(x : α) (y : β)`: `x and y , of the
  types α and β ,`; `Let … be such that`, which only introduces: `let`; `Let x
  = t`: `define`;
  `Define x : τ = t`, one formula that the sentence splits at its relation: `define x : τ = t`;
- `Now suppose p, and the desired result holds for all smaller values of n` (or `for n - 1`):
  the clause first, with the frames, `, and the desired result holds for all smaller values of n
  now suppose p`;
- `Assume`: `suppose`; `Suppose not`: `suppose for a contradiction that <the goal's negation>`;
  `Suppose (a) holds`: `suppose (a) holds <the condition's statement>`;
- `By definition, it suffices to show p`: `we need to show p`;
- `To show`, `check`, `verify`, and `To complete the proof that p`: `to prove that p`; `To prove
  that (b) holds`: `to prove (b)`; `To complete the proof`, `To get started`: `to do this`; the
  inclusion, implication, or inequality in the other or opposite direction: `to prove the other
  direction`; `In the case p`: `in the cases p ,`;
- `We use induction on the size of x`, strong or not: `we use strong induction on <sizeOf x>`;
  `We use induction on x, y, and z using P`, the targets of a principle: `we use induction on x
  and y and z using P`, unclosed, since `using` ends the list;
  `We consider how h was derived`: `we consider the cases of h`; `We consider how f x was
  computed`: `we consider how f x was computed`, its own phrases; `We prove the following
  simultaneously, by induction on h:` and its claims: its phrase, the name `h`, `:`, and each claim its
  part's label and its statement; `(b) for t`, a simultaneous induction's hypothesis cited by its
  claim's label: the hypothesis's name;
- `the definition of S`: `the definitions of S ,`; `the induction hypothesis`: `the induction
  hypotheses`;
- an operation, `Applying f to both sides of h, we get`, `Adding t to both sides`: `applying`, the
  operation's name, the variables it replaces, its operands, `to`, the facts, each list closed by
  its comma, `Taking x = t in h`: `applying instantiate x , t , to h ,`, and `Replacing w with u
  and S with I in h`: `applying replace w and S , u and I , to h ,`; `this equation`, `the last
  equation`: `the equation above`; `these two equations`: the equation above, twice;
- a case's pattern, as the validator resolves it: its constructor and fields' names, or, for a
  disjunction's case, its premise after `where`;
- `We have shown that (a) ⇒ (b) ⇒ (c)`: `we have shown that (a) and (b) and (c) ,`, then `,
  completing the proof`, or `, which shows that` for `, which proves that`, and the result, the
  formula its labels state;
- the end of the implication open from (a), `, proving that (a) implies (b)`, `, showing that`,
  `, which shows that`: `, completing the proof that (a) implies (b)`; and `(a) implies (b)`
  itself, which within that implication states (b) (`Thus (a) implies (b)`): `<condition (b)> ,
  completing the proof that (a) implies (b)`, the condition implicit, as the relation compares
  it; with `, completing the proof` after it, which ends the whole proof too
  (`Completed.implicationAndProof`), that phrase after the implication's end, `<condition (b)> ,
  completing the proof that (a) implies (b) , completing the proof`;
- `Similarly, q`: `similarly , q`; `Similarly with g, v for f, u, q`: `similarly with g and v ,
  for f and u , q`; a block a replay names, `(A)`, `(6.3)`, or `6.3`, as written;
- `We use induction on k, proving P for k = a, …, b`: `we use induction on k , proving P for k = a
, … , b`, its first phrase the stated motive's own; its cases `Case a` and `Case j + 1`: `case a`
  and `case j + 1`, the case's phrase the stated motive's own, then the block.

Each clause of the printer prints one constructor, or one shape of it, so that a form the core
gains is a clause here and a case of the proof (`ArtaSemantics.PrinterInjective`).
-/

namespace ArtaSemantics

/-- The fixed words of ArtaReader's forms, as the printer spells them (`Phrase.spelling`): each the
words of one form between its slots, one phrase for the form's synonyms. -/
inductive Phrase where
  /-- The source states a labelled implication, distinct from an explicit implication ending. -/
  | conditionImplication
  /-- `Because p,`. -/
  | because
  /-- `By X,`, before a move. -/
  | «by»
  /-- `By extensionality`, a backward reduction, distinct from a citation named extensionality. -/
  | byExtensionality
  /-- `using X`, after an obligation's claim. -/
  | «using»
  /-- An operation on facts, `Applying`, `Adding`, …, its name after it. -/
  | applying
  /-- `to`, before the facts an operation operates on. -/
  | «to»
  /-- `Unfolding f`. -/
  | unfolding
  /-- `in`, before the places an unfolding is made. -/
  | «in»
  /-- `the definitions of`, for `the definition of`. -/
  | theDefinitionsOf
  /-- `the derivations of`, before the judgments a simultaneous induction is on. -/
  | theDerivationsOf
  /-- `the induction hypotheses`, for `the induction hypothesis`, the only one. -/
  | theInductionHypotheses
  /-- `the induction hypothesis for`. -/
  | theInductionHypothesisFor
  /-- `the equation above`, for `this equation`, `the last equation`. -/
  | theEquationAbove
  /-- `the goal`. -/
  | theGoal
  /-- `and`, between the items of a list. -/
  | «and»
  /-- `To prove that`, for `To show that`, `To complete the proof that`. -/
  | toProveThat
  /-- `To prove`, before a part's or a condition's label. -/
  | toProve
  /-- `To prove uniqueness`. -/
  | toProveUniqueness
  /-- `To prove the other direction`, for `the inclusion in the other direction`, …. -/
  | toProveTheOtherDirection
  /-- `To do this`, for `To complete the proof`, `To get started`. -/
  | toDoThis
  /-- `In each case`. -/
  | inEachCase
  /-- `In each remaining case`. -/
  | inEachRemainingCase
  /-- `In the cases`, for `In the case`. -/
  | inTheCases
  /-- `Remark:`. -/
  | remark
  /-- `Step`, as a label (`Label.step`). -/
  | stepLabel
  /-- `such that`, before a binding's property. -/
  | suchThat
  /-- `as the type`, before the set of a bound read as a type, which the source leaves implicit
  (`Binders.asType?`). -/
  | asTheType
  /-- `∧`, before the further property after a bound, `If x ∈ T ∧ q` (`Binders.further?`). -/
  | andFurther
  /-- `of the types`, before the type of each name, for typed witnesses `(x : α) (y : β)`. -/
  | ofTheTypes
  /-- A singular declared noun domain. -/
  | nounSingular
  /-- A plural declared noun domain. -/
  | nounPlural
  /-- `For each`, before a pointwise choice. -/
  | forEach
  /-- The implicit pointwise statement of a choice. -/
  | pointwiseObligation
  /-- `If`, before a claim's binders. -/
  | «if»
  /-- `then`, after them. -/
  | «then»
  /-- `taking`, before a witness a claim names. -/
  | taking
  /-- `, as desired`, for `as required`, `as claimed`. -/
  | asDesired
  /-- `, a contradiction`. -/
  | aContradiction
  /-- `, which contradicts`, for `, contradicting`. -/
  | whichContradicts
  /-- `, completing the proof`. -/
  | completingTheProof
  /-- `of`, before a part's label: `completing the proof of (a)`. -/
  | «of»
  /-- `that`, before what a proof completes: `completing the proof that (a) implies (b)`. -/
  | «that»
  /-- `implies`, between two conditions. -/
  | «implies»
  /-- `so`, a consequence's lead, for `which implies that`, `thus`, `hence`, `showing that`. -/
  | so
  /-- `Let`, also for `Now let` and `Similarly, let`. -/
  | «let»
  /-- `Choose`, for `There exist` and `There is`. -/
  | choose
  /-- `We need to show`, for `By definition, it suffices to show`. -/
  | weNeedToShow
  /-- `It remains to show`. -/
  | itRemainsToShow
  /-- `It suffices to show`. -/
  | itSufficesToShow
  /-- `Take`. -/
  | take
  /-- `Define`, for `Let x = t`. -/
  | define
  /-- `Suppose`, for `Assume`. -/
  | suppose
  /-- `Suppose for a contradiction that`, for `Suppose not`, its supposition implicit. -/
  | supposeForAContradictionThat
  /-- `Without loss of generality, suppose`. -/
  | withoutLossOfGeneralitySuppose
  /-- `First suppose`. -/
  | firstSuppose
  /-- `Conversely, suppose`. -/
  | converselySuppose
  /-- `holds`, after a condition: `Suppose (a) holds`. -/
  | holds
  /-- `Substituting`. -/
  | substituting
  /-- `for`, in `Substituting e for x` and `Step k, for k = 2, …, m`. -/
  | «for»
  /-- `This completes the proof`. -/
  | thisCompletesTheProof
  /-- `This contradicts`. -/
  | thisContradicts
  /-- `This is the desired result`: a close that states the goal, which no form writes. -/
  | thisIsTheDesiredResult
  /-- `We use induction on`. -/
  | weUseInductionOn
  /-- `We use strong induction on`, for `We use induction on the size of`. -/
  | weUseStrongInductionOn
  /-- `along`, before the relation an induction is along. -/
  | along
  /-- `, for every`, before what an induction generalizes. -/
  | forEvery
  /-- `We consider the cases of`, for `We consider how … was derived`. -/
  | weConsiderTheCasesOf
  /-- `We consider the cases`, before the cases a text lists. -/
  | weConsiderTheCases
  /-- `We consider how`, before the computation a functional inversion takes apart. -/
  | weConsiderHow
  /-- `We prove the following simultaneously, by induction on`, before the value a simultaneous
  induction is on. -/
  | weProveTheFollowingSimultaneouslyByInductionOn
  /-- `was computed`, after it. -/
  | wasComputed
  /-- `We use induction on`, before the variable of a stated motive (`Split.statedMotive`). -/
  | statedInductionOn
  /-- `, proving`, before the statement a stated motive proves at each value. -/
  | proving
  /-- `Case`. -/
  | «case»
  /-- `where`, before the premises a case states: `Case app, where p`. -/
  | «where»
  /-- `naming`, before the names a case of no constructor gives, which no form writes. -/
  | naming
  /-- `Case`, a case of a stated motive. -/
  | motiveCase
  /-- `+ 1`, after the name of the value before a stated motive's general case. -/
  | plusOne
  /-- `Similarly`, a replay of the block just completed. -/
  | similarly
  /-- `By symmetry`, a replay of it by an exchange. -/
  | bySymmetry
  /-- `As in`, before the block a label or a number names. -/
  | asIn
  /-- `By the argument for`, before it. -/
  | byTheArgumentFor
  /-- `with`, before the images a replay states: `Similarly with g for f, q`. -/
  | «with»
  /-- `If`, before the binders of `If p, then the desired result holds`: a phrase of its own, so
  that the form's print is told from a claim's by its first token. -/
  | ifDesired
  /-- `then the desired result holds`, after them. -/
  | thenTheDesiredResultHolds
  /-- `, and the desired result holds for`, a supposition's clause acknowledging the induction
  hypothesis, which the printer writes first, with the sentence's frames. -/
  | andTheDesiredResultHoldsFor
  /-- `all smaller values of`, after it. -/
  | allSmallerValuesOf
  /-- `, and call this`, after a supposition, before the name it gives the hypothesis. -/
  | andCallThis
  /-- `We have shown that`, before the implications a result's proof has shown. -/
  | weHaveShownThat
  /-- `, which shows that`, for `, which proves that`, before the result they show. -/
  | whichShowsThat
  /-- `by inspection`, the discharge of a contradiction the source leaves to ArtaReader, which no
  form writes (`Discharge.inspection`). -/
  | byInspection
  /-- The explicit citations whose contradiction is independently replayed. -/
  | byCitedContradiction
  deriving DecidableEq, Repr, Inhabited

/-- How the source spells a phrase, as the printer writes it. -/
def Phrase.spelling : Phrase → String
  | .byExtensionality => "by extensionality"
  | .because => "because" | .by => "by" | .using => "using" | .applying => "applying"
  | .to => "to" | .unfolding => "unfolding" | .in => "in"
  | .theDefinitionsOf => "the definitions of" | .theDerivationsOf => "the derivations of"
  | .theInductionHypotheses => "the induction hypotheses"
  | .theInductionHypothesisFor => "the induction hypothesis for"
  | .theEquationAbove => "the equation above" | .theGoal => "the goal" | .and => "and"
  | .toProveThat => "to prove that" | .toProve => "to prove"
  | .toProveUniqueness => "to prove uniqueness"
  | .toProveTheOtherDirection => "to prove the other direction" | .toDoThis => "to do this"
  | .inEachCase => "in each case" | .inEachRemainingCase => "in each remaining case"
  | .inTheCases => "in the cases" | .remark => "remark:" | .stepLabel => "step"
  | .suchThat => "such that" | .asTheType => "as the type" | .andFurther => "∧"
  | .ofTheTypes => "of the types"
  | .nounSingular => "a" | .nounPlural => "several"
  | .forEach => "for each" | .pointwiseObligation => "pointwise obligation"
  | .if => "if" | .then => "then"
  | .taking => "taking" | .asDesired => ", as desired" | .aContradiction => ", a contradiction"
  | .whichContradicts => ", which contradicts" | .completingTheProof => ", completing the proof"
  | .conditionImplication => "as an implication between conditions"
  | .of => "of" | .that => "that" | .implies => "implies" | .so => "so" | .let => "let"
  | .choose => "choose" | .weNeedToShow => "we need to show"
  | .itRemainsToShow => "it remains to show" | .itSufficesToShow => "it suffices to show"
  | .take => "take" | .define => "define" | .suppose => "suppose"
  | .supposeForAContradictionThat => "suppose for a contradiction that"
  | .withoutLossOfGeneralitySuppose => "without loss of generality, suppose"
  | .firstSuppose => "first suppose" | .converselySuppose => "conversely, suppose"
  | .holds => "holds" | .substituting => "substituting" | .for => "for"
  | .thisCompletesTheProof => "this completes the proof" | .thisContradicts => "this contradicts"
  | .thisIsTheDesiredResult => "this is the desired result"
  | .weUseInductionOn => "we use induction on"
  | .weUseStrongInductionOn => "we use strong induction on" | .along => "along"
  | .forEvery => ", for every" | .weConsiderTheCasesOf => "we consider the cases of"
  | .weConsiderTheCases => "we consider the cases"
  | .weConsiderHow => "we consider how" | .wasComputed => "was computed"
  | .weProveTheFollowingSimultaneouslyByInductionOn =>
    "we prove the following simultaneously, by induction on"
  | .statedInductionOn => "we use induction on" | .proving => ", proving" | .case => "case"
  | .where => "where" | .naming => "naming" | .motiveCase => "case" | .plusOne => "+ 1"
  | .similarly => "similarly"
  | .bySymmetry => "by symmetry" | .asIn => "as in" | .byTheArgumentFor => "by the argument for"
  | .with => "with" | .byInspection => "by inspection" | .ifDesired => "if"
  | .byCitedContradiction => "by cited contradiction"
  | .thenTheDesiredResultHolds => "then the desired result holds"
  | .andTheDesiredResultHoldsFor => ", and the desired result holds for"
  | .andCallThis => ", and call this"
  | .weHaveShownThat => "we have shown that" | .whichShowsThat => ", which shows that"
  | .allSmallerValuesOf => "all smaller values of"

/-- How the source spells a claim word, as the printer writes it: the first phrase of its group in
ArtaReader's word table, standing for all of them (`Word`). -/
def Word.spelling : Word → String
  | .note => "note"
  | .consequence => "hence"
  | .latest false => "this implies"
  | .latest true => "the equation above implies"
  | .clearly => "clearly"
  | .recall => "recall"
  | .restatement => "that is"
  | .definition => "by definition"
  | .induction => "our induction hypothesis implies"

/-- The punctuation of ArtaReader's forms. -/
inductive Punct where
  /-- `,`. -/
  | comma
  /-- `:`, before a type. -/
  | colon
  /-- `:=`, before a justification. -/
  | assign
  /-- `=`, in a definition, a witness a claim names, and a stated motive's range. -/
  | equals
  /-- `…`, in a stated motive's range. -/
  | ellipsis
  /-- `(`, before a claim's own consequences, which no form writes apart from its sentence's. -/
  | lparen
  /-- `)`, after them. -/
  | rparen
  deriving DecidableEq, Repr, Inhabited

/-- A token of a text: what the round trip compares, up to layout. A formula carries `φ`: its
term, as the printer writes it (`Token`), or its source text, as the ArtaReader side reads it. -/
inductive Tok (φ : Type) where
  /-- A claim word, as the core reads it: one token for its group of synonyms, `Hence` for
  `Thus`, `So`, and `It follows that` (`Word.spelling`). -/
  | word (w : Word)
  /-- The fixed words of a form. -/
  | phrase (p : Phrase)
  /-- A chain's relation, or a bound's. -/
  | relation (r : Relation)
  /-- Punctuation. -/
  | punct (p : Punct)
  /-- A lead, as the core records it: `Then`, `Now`, `But`. -/
  | lead (words : String)
  /-- A name the text writes. -/
  | name (n : Lean.Name)
  /-- The written kind of an operation's implicit source. -/
  | selection (kind : LatestSelection)
  /-- A number. -/
  | number (n : Nat)
  /-- A part's label, `(a)`. -/
  | part (letter : Char)
  /-- A condition's label, `(a)` of a result that the following are equivalent. -/
  | condition (letter : Char)
  /-- A fact's label, `(hlen)`. -/
  | factLabel (h : Lean.Name)
  /-- A display's number, `(2.29)`. -/
  | display (number : String)
  /-- A formula, opaque. -/
  | formula (f : φ)
  /-- An obligation the text leaves undischarged, a draft. No source has it. -/
  | draft
  /-- An obligation nothing needs to discharge, where the form does not say so. No source has
  it. -/
  | implied
  /-- The end of a sentence. -/
  | stop
  /-- An indented block's start. -/
  | indent
  /-- An indented block's end. -/
  | dedent
  deriving DecidableEq, Repr, Inhabited

/-- A token as the printer writes it, its formulas terms of the model. -/
abbrev Token := Tok Term

/-- How a relation reads. -/
def Relation.spelling : Relation → String
  | .eq => "=" | .le => "≤" | .lt => "<" | .ge => "≥" | .gt => ">" | .ne => "≠"
  | .subset => "⊆" | .ssubset => "⊂" | .mem => "∈" | .iff => "↔" | .other s => s

/-- How punctuation reads. -/
def Punct.spelling : Punct → String
  | .comma => "," | .colon => ":" | .assign => ":=" | .equals => "=" | .ellipsis => "…"
  | .lparen => "(" | .rparen => ")"

/-! ### Names

How a name reads, as `Name.toString` writes it, but by structural recursion. `Name.toString`
decides whether to escape a component through a `partial` function (`needsNoEscapeAsciiRest`)
and an opaque one (`String.Internal.contains`), which neither the kernel nor a proof can unfold:
a `decide +kernel` replay that reaches either stalls, as one through `motiveHypothesisName` did.
These read each component as its list of characters instead.
`ArtaSemanticsTest.KernelReduction` checks them against `Name.toString` on ordinary and escaped
names. -/

/-- Whether a name component reads as an identifier, unescaped: its first character `isIdFirst`,
the rest `isIdRest`, as `Name.escapePart` decides it. -/
def identifierComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest

/-- A name component as `Name.escapePart` writes it: an identifier as it is, anything else
between `«` and `»`, unless it contains `»`, which cannot be escaped. -/
def escapedComponent (s : String) : String :=
  if identifierComponent s || s.toList.contains '»' then s else "«" ++ s ++ "»"

/-- A name's components joined by `.`, each string component as `part` writes it, as
`Name.toStringWithSep "."` writes them. -/
def nameWith (part : String → String) : Lean.Name → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => part s
  | .num .anonymous n => Nat.repr n
  | .str p s => nameWith part p ++ "." ++ part s
  | .num p n => nameWith part p ++ "." ++ Nat.repr n

/-- Whether a name is one Lean made inaccessible, `x✝`, as `Name.isInaccessibleUserName` says. -/
def inaccessibleName : Lean.Name → Bool
  | .str _ s => s.toList.contains '✝' || s == "_inaccessible"
  | .num p _ => inaccessibleName p
  | .anonymous => false

/-- How a name reads, as `Name.toString` writes it: escaped, except a name Lean made
inaccessible, one with macro scopes, and the delaborator's pseudo-syntax, `_`, `#0`, `?u`. -/
def nameSpelling (n : Lean.Name) : String :=
  let pseudo := n == `_ || match n.getRoot with
    | .str _ s => "#".isPrefixOf s || "?".isPrefixOf s
    | _ => false
  nameWith (if !inaccessibleName n && !n.hasMacroScopes && !pseudo then escapedComponent else id) n

/-- How a token reads, its formula as `formula` writes it: layout as `.`, `{`, and `}`, and an
obligation left undischarged or discharged by nothing as `[draft]` and `[implied]`. -/
def Tok.spelling {φ : Type} (formula : φ → String) : Tok φ → String
  | .word w => w.spelling
  | .phrase p => p.spelling
  | .relation r => r.spelling
  | .punct p => p.spelling
  | .lead w => w
  | .name n => nameSpelling n
  | .selection .equations => "[latest equations]"
  | .selection .equation => "[latest equation]"
  | .selection .inequality => "[latest inequality]"
  | .selection .relation => "[latest equation or inequality]"
  | .selection (.about x) => "[latest fact about " ++ nameSpelling x ++ "]"
  | .number n => toString n
  | .part c | .condition c => s!"({c})"
  | .factLabel h => "(" ++ nameSpelling h ++ ")"
  | .display n => s!"({n})"
  | .formula f => formula f
  | .draft => "[draft]"
  | .implied => "[implied]"
  | .stop => "."
  | .indent => "{"
  | .dedent => "}"

/-- Tokens as they read, one space between each two: a text in the printer's spelling. -/
def Tok.render {φ : Type} (formula : φ → String) (ts : List (Tok φ)) : String :=
  " ".intercalate (ts.map (Tok.spelling formula))

namespace Print

/-- An optional slot: nothing, or what `slot` prints. -/
def opt {α : Type} (slot : α → List Token) : Option α → List Token
  | none => []
  | some a => slot a

/-- A list, its items joined by `and` and closed by a comma: `X ,`, `X and Y ,`, `X and Y and
Z ,`, the source's `X, Y, and Z`. An empty list is the comma alone. -/
def andList {α : Type} (item : α → List Token) : List α → List Token
  | [] => [.punct .comma]
  | [x] => item x ++ [.punct .comma]
  | x :: y :: zs => item x ++ .phrase .and :: andList item (y :: zs)

/-- Names joined by `and`, unclosed: what an unfolding unfolds, before `in` or its comma. -/
def andNames : List Lean.Name → List Token
  | [] => []
  | [n] => [.name n]
  | n :: m :: ns => .name n :: .phrase .and :: andNames (m :: ns)

/-- A name. -/
def name (n : Lean.Name) : List Token := [.name n]

/-- A formula. -/
def formula (t : Term) : List Token := [.formula t]

/-- Something a reason names. -/
def cited : Cited → List Token
  | .result n => [.name n]
  | .definitionOf ns => .phrase .theDefinitionsOf :: andList name ns
  | .inductionHypotheses none => [.phrase .theInductionHypotheses]
  | .inductionHypotheses (some f) => [.phrase .theInductionHypothesisFor, .name f]
  | .term t => [.formula t]

/-- A fact an operation operates on: one named or written as a term, or the equation above. -/
def operand : Option Cited → List Token
  | none => [.phrase .theEquationAbove]
  | some c => cited c

/-- A place an unfolding is made: a hypothesis, or the goal. -/
def place : Option Lean.Name → List Token
  | none => [.phrase .theGoal]
  | some h => [.name h]

/-- A reason, `cite` the phrase of its citations: `by` before a move, `using` after an
obligation's claim. -/
def reason (cite : Phrase) : Reason → List Token
  | .extensionality => [.phrase .byExtensionality]
  | .word w => [.word w]
  | .fact p => [.phrase .because, .formula p, .punct .comma]
  | .cited xs => .phrase cite :: andList cited xs
  | .derived op variables operands on selection =>
    .phrase .applying :: .name op :: .selection selection :: andList name variables ++ andList formula operands ++
      .phrase .to :: andList operand on
  | .unfolding ns none => .phrase .unfolding :: andNames ns ++ [.punct .comma]
  | .unfolding ns (some ps) => .phrase .unfolding :: andNames ns ++ .phrase .in :: andList place ps

/-- A sentence's reasons, before its move. -/
def reasons (rs : List Reason) : List Token := rs.flatMap (reason .by)

/-- An obligation's own reasons, after its claim. -/
def ownReasons (rs : List Reason) : List Token := rs.flatMap (reason .using)

/-- What a naming clause names, `, and call this h`: a fact's name; any other label as it is. -/
def labelName : Label → List Token
  | .fact h => [.name h]
  | l => label' l
where
  /-- Any other label, as `label` prints it. -/
  label' : Label → List Token
    | .part c => [.part c]
    | .fact h => [.factLabel h]
    | .display n => [.display n]
    | .condition c => [.condition c]
    | .step k => [.phrase .stepLabel, .formula k]

/-- A naming clause, `, and call this h`, after what it names: nothing, or the
phrase and the name. -/
def called : Option Label → List Token
  | none => []
  | some l => .phrase .andCallThis :: labelName l

/-- A label. -/
def label : Label → List Token
  | .part c => [.part c]
  | .fact h => [.factLabel h]
  | .display n => [.display n]
  | .condition c => [.condition c]
  | .step k => [.phrase .stepLabel, .formula k]

/-- The types a binding writes: one for all its names, `: τ`; or one for each, `of the types α
and β ,`. -/
def binderTypes : BinderTypes → List Token
  | .none => []
  | .shared τ => [.punct .colon, .formula τ]
  | .each τs => .phrase .ofTheTypes :: andList formula τs
  | .noun c plural holes =>
    [.phrase (if plural then .nounPlural else .nounSingular), .name c] ++ andList formula holes

/-- What a binding introduces: its names, their types, its bound, the further property after its
bound, its property, and its bound's set as a type, each written after the word that marks it. -/
def binders (xs : Binders) : List Token :=
  andList name xs.names ++ binderTypes xs.types ++
    opt (fun (b : Relation × Term) => [.relation b.1, .formula b.2]) xs.bound? ++
    opt (fun q => [.phrase .andFurther, .formula q]) xs.further? ++
    opt (fun p => [.phrase .suchThat, .formula p]) xs.property? ++
    opt (fun σ => [.phrase .asTheType, .formula σ]) xs.asType?

/-- What a claim holds under: nothing, or `if` its binders `then`. -/
def under (xs : Binders) : List Token :=
  if xs = { names := [] } then [] else .phrase .if :: binders xs ++ [.phrase .then]

/-- What an induction generalizes: nothing, or `, for every` its binders. -/
def generalized (xs : Binders) : List Token :=
  if xs = { names := [] } then [] else .phrase .forEvery :: binders xs

/-- What a sentence completes, after `completing the proof`. -/
def completed : Completed → List Token
  | .proof => []
  | .part l => .phrase .of :: label l
  | .implication a b => .phrase .that :: label a ++ .phrase .implies :: label b
  | .implicationAndProof a b =>
    .phrase .that :: label a ++ .phrase .implies :: label b ++ [.phrase .completingTheProof]
  | .statement p => [.phrase .that, .formula p]

/-- What `To …,` aims at, with its comma. -/
def aim : Aim → List Token
  | .goal p => [.phrase .toProveThat, .formula p, .punct .comma]
  | .label l => .phrase .toProve :: label l ++ [.punct .comma]
  | .uniqueness => [.phrase .toProveUniqueness, .punct .comma]
  | .otherDirection => [.phrase .toProveTheOtherDirection, .punct .comma]
  | .nothing => [.phrase .toDoThis, .punct .comma]

/-- A case's pattern, as the elaborator resolves it: the constructor and the fields it names, or,
for a case of no constructor, the names it gives, after `naming`. -/
def pattern : Option Lean.Name → List Lean.Name → List Token
  | none, [] => []
  | none, n :: ns => .phrase .naming :: (n :: ns).map .name
  | some c, ns => .name c :: ns.map .name

/-- Which cases `In …,` speaks of, with its comma. -/
def selector : CaseSelector → List Token
  | .each false => [.phrase .inEachCase, .punct .comma]
  | .each true => [.phrase .inEachRemainingCase, .punct .comma]
  | .named ps => .phrase .inTheCases :: andList formula ps
  | .constructors first rest =>
    .phrase .inTheCases :: andList (fun (c, ns) => pattern (some c) ns) (first :: rest)

/-- What the induction hypothesis gives, as a supposition's clause says. -/
def inductionClause : InductionClause → List Token
  | .smallerValuesOf n => [.phrase .allSmallerValuesOf, .formula n]
  | .value t => [.formula t]

/-- A frame. -/
def frame : Frame → List Token
  | .label l => label l
  | .aim a => aim a
  | .scope s => selector s
  | .aside => [.phrase .remark]
  | .inductionHypothesis c => .phrase .andTheDesiredResultHoldsFor :: inductionClause c
  | .conditionImplication => [.phrase .conditionImplication]

/-- A sentence's frames. -/
def frames (fs : List Frame) : List Token := fs.flatMap frame

/-- A sentence's lead. -/
def lead : Option String → List Token
  | none => []
  | some w => [.lead w]

/-- A witness a claim names: `taking a = t`. -/
def witness : Option (Lean.Name × Term) → List Token
  | none => []
  | some (a, t) => [.phrase .taking, .name a, .punct .equals, .formula t]

/-- A relation that begins a link. -/
def relation : Option Relation → List Token
  | none => []
  | some r => [.relation r]

/-- A case of a stated motive: its start, `a`, or the value after `j`, `j + 1`. -/
def motiveCase : MotiveCase → List Token
  | .start a => [.formula a]
  | .next j => [.name j, .phrase .plusOne]

/-- A block a replay names, by its label or number: `(A)` and `(6.3)` as a label is written, `6.3`
as a name. -/
def block (b : Lean.Name) (parenthesized : Bool) : Token :=
  if parenthesized then .factLabel b else .name b

/-- How a replay names its block: `Similarly`, `By symmetry`, `As in (A)`, `By the argument for
6.3`. -/
def replay : Replay → List Token
  | .similarly => [.phrase .similarly]
  | .symmetry => [.phrase .bySymmetry]
  | .asIn b p => [.phrase .asIn, block b p]
  | .argumentFor b p => [.phrase .byTheArgumentFor, block b p]

/-- The substitution a replay states, `with g and v , for f and u ,`, or, stating none, the comma
after its lead. -/
def stated : List (Term × Lean.Name) → List Token
  | [] => [.punct .comma]
  | p :: ps =>
    .phrase .with :: andList formula ((p :: ps).map (·.1)) ++
      .phrase .for :: andList name ((p :: ps).map (·.2))

/-- A premise a case states, with its label. -/
def premise : Option Label × Term → List Token
  | (l?, p) => .formula p :: called l?

/-- The premises a case states: nothing, or `where` and the list of them. -/
def premises : List (Option Label × Term) → List Token
  | [] => []
  | p :: ps => .phrase .where :: andList premise (p :: ps)

/-- The values an induction by a cited principle is on after the first, each after `and`: `x and
y and z`, whatever the source writes between them. Before `using`, which ends the list. -/
def furtherTargets (ts : List Term) : List Token :=
  ts.flatMap fun t => [.phrase .and, .formula t]

/-- What a simultaneous induction is on: the variable's name; `the derivations of` and its
judgments, a list; or the values a cited principle is applied to, then `using` and the principle. -/
def inducted : Inducted → List Token
  | .named name => [.name name]
  | .derivations judgments => .phrase .theDerivationsOf :: andList formula judgments
  | .principle x ys c => .formula x :: furtherTargets ys ++ .phrase .using :: cited c

/-- A claim of a simultaneous induction: its label, then its statement. -/
def claimOf : Char × Term → List Token
  | (c, p) => [.part c, .formula p]

/-- A substitution, `e for x`. -/
def substitution : Term × Term → List Token
  | (e, x) => [.formula e, .phrase .for, .formula x]

/-- Whether an obligation is `We show p`'s: its reason that the claim holds by definition, its
discharge nothing (`Move.suffices`). -/
def _root_.ArtaSemantics.Obligation.restatesByDefinition : Obligation → Bool
  | .mk [.word .definition] .implied => true
  | _ => false

/-- Whether an obligation is nothing at all: no reasons, nothing to discharge. -/
def _root_.ArtaSemantics.Obligation.isNothing : Obligation → Bool
  | .mk [] .implied => true
  | _ => false

/-- An induction's expression, with the name the source gives its value when it writes one. -/
def inductionValue (name? : Option Lean.Name) (value : Term) : List Token :=
  match name? with
  | none => [.formula value]
  | some name => [.name name, .punct .equals, .formula value]

mutual

/-- A text: its sentences in turn. -/
def text : List Sentence → List Token
  | [] => []
  | s :: ss => sentence s ++ text ss

/-- A sentence: its frames, lead, reasons, move, and consequences, then its end. -/
def sentence : Sentence → List Token
  | .mk fs lead? rs m cs =>
    frames fs ++ lead lead? ++ reasons rs ++ move m ++ consequences cs ++ [.stop]

/-- How an obligation is discharged. -/
def discharge : Discharge → List Token
  | .term j => [.punct .assign, .formula j]
  | .block body => .indent :: text body ++ [.dedent]
  | .draft => [.draft]
  | .implied => [.implied]
  | .inspection => [.phrase .byInspection]
  | .citedContradiction against => .phrase .byCitedContradiction :: andList cited against

/-- An obligation: its own reasons, then its discharge. -/
def obligation : Obligation → List Token
  | .mk rs d => ownReasons rs ++ discharge d

/-- An obligation a move may have. -/
def optObligation : Option Obligation → List Token
  | none => []
  | some ob => obligation ob

/-- A link of a chain: its relation, its statement, its obligation's reasons, the witness it
names, and its discharge, in the source's order. -/
def link : Link → List Token
  | .mk r? statement w? (.mk rs d) =>
    relation r? ++ .formula statement :: ownReasons rs ++ witness w? ++ discharge d

/-- A chain's links. -/
def links : List Link → List Token
  | [] => []
  | l :: ls => link l ++ links ls

/-- How a claim ends. -/
def ending : Ending → List Token
  | .desired => [.phrase .asDesired]
  | .contradiction [] ob => .phrase .aContradiction :: obligation ob
  | .contradiction (x :: xs) ob =>
    .phrase .whichContradicts :: andList cited (x :: xs) ++ obligation ob
  | .completing what => .phrase .completingTheProof :: completed what

/-- How a claim may end. -/
def optEnding : Option Ending → List Token
  | none => []
  | some e => ending e

/-- How a sentence closes, `This completes the proof`, `This contradicts X`. -/
def closing : Ending → List Token
  | .desired => [.phrase .thisIsTheDesiredResult]
  | .contradiction xs ob => .phrase .thisContradicts :: andList cited xs ++ obligation ob
  | .completing what => .phrase .thisCompletesTheProof :: completed what

/-- How `We have shown that …` ends. -/
def shownEnding : ShownEnding → List Token
  | .completing => [.phrase .completingTheProof]
  | .shows S => [.phrase .whichShowsThat, .formula S]

/-- A claim: what it holds under, its links, how it ends, and its own consequences. -/
def chain : Chain → List Token
  | .mk xs ls e? cs => under xs ++ links ls ++ optEnding e? ++ nested cs

/-- A claim's own consequences, which no form writes apart from its sentence's: nothing, or the
consequences in parentheses. -/
def nested : List Consequence → List Token
  | [] => []
  | c :: cs => .punct .lparen :: consequence c ++ consequences cs ++ [.punct .rparen]

/-- A consequence: `so`, its reasons, its claim. -/
def consequence : Consequence → List Token
  | .mk rs c => .phrase .so :: reasons rs ++ chain c

/-- Consequences in turn. -/
def consequences : List Consequence → List Token
  | [] => []
  | c :: cs => consequence c ++ consequences cs

/-- A split. -/
def split : Split → List Token
  | .induction x .structural g => [.phrase .weUseInductionOn, .formula x] ++ generalized g
  | .induction x (.along r name?) g =>
    (if r = .natLt then [.phrase .weUseStrongInductionOn]
      else [.phrase .weUseInductionOn]) ++
      inductionValue name? x ++
      (if r = .natLt then [] else [.phrase .along, .formula r]) ++ generalized g
  | .induction x (.named c ys) g =>
    [.phrase .weUseInductionOn, .formula x] ++ furtherTargets ys ++ .phrase .using :: cited c ++
      generalized g
  | .cases x p? =>
    [.phrase .weConsiderTheCasesOf, .formula x] ++ opt (fun c => .phrase .using :: cited c) p?
  | .computed e => [.phrase .weConsiderHow, .formula e, .phrase .wasComputed]
  | .simultaneous on claims =>
    .phrase .weProveTheFollowingSimultaneouslyByInductionOn :: inducted on ++ .punct .colon ::
      claims.flatMap claimOf
  | .listed ps ob => .phrase .weConsiderTheCases :: andList formula ps ++ obligation ob
  | .excludedMiddle p q => .phrase .weConsiderTheCases :: andList formula [p, q]
  | .statedMotive k state start last =>
    [.phrase .statedInductionOn, .name k, .phrase .proving, .formula state, .phrase .for, .name k,
      .punct .equals, .formula start, .punct .comma, .punct .ellipsis, .punct .comma, .formula last]
  | .case c? ns l? ps body =>
    .phrase .case :: pattern c? ns ++ called l? ++ premises ps ++ .indent :: text body ++
      [.dedent]
  | .motiveCase c body =>
    .phrase .motiveCase :: motiveCase c ++ .indent :: text body ++ [.dedent]

/-- A move. -/
def move : Move → List Token
  | .claim c => chain c
  | .bindEach indices xs pointwise ob =>
    .phrase .forEach :: binders indices ++ [.phrase .choose] ++ binders xs ++
      [.phrase .pointwiseObligation, .formula pointwise] ++ obligation ob
  | .bind xs none => .phrase .let :: binders xs
  | .bind xs (some ob) => .phrase .choose :: binders xs ++ obligation ob
  | .suffices q ob true =>
    [.phrase .itRemainsToShow, .formula q] ++ (if ob.isNothing then [] else obligation ob)
  | .suffices q ob false =>
    if ob.restatesByDefinition then [.phrase .weNeedToShow, .formula q]
    else [.phrase .itSufficesToShow, .formula q] ++ obligation ob
  | .witness ts ob? => .phrase .take :: andList formula ts ++ optObligation ob?
  | .define x τ? t ob? =>
    [.phrase .define, .name x] ++ opt (fun τ => [.punct .colon, .formula τ]) τ? ++
      [.punct .equals, .formula t] ++ optObligation ob?
  | .defineBy x τ spec ob =>
    [.phrase .define, .name x, .punct .colon, .formula τ, .phrase .by, .formula spec] ++
      (if ob.isNothing then [] else obligation ob)
  | .defineUnique x τ spec ob =>
    [.phrase .define, .name x, .relation .mem, .formula τ, .phrase .suchThat, .formula spec] ++
      obligation ob
  | .suppose p .plain => [.phrase .suppose, .formula p]
  | .suppose p (.named h) => [.phrase .suppose, .formula p, .phrase .andCallThis, .name h]
  | .suppose p (.case ob name?) =>
    [.phrase .suppose, .formula p] ++ called (name?.map Label.fact) ++ obligation ob
  | .suppose p .byContradiction => [.phrase .supposeForAContradictionThat, .formula p]
  | .suppose p (.withoutLoss ob) =>
    .phrase .withoutLossOfGeneralitySuppose :: .formula p :: obligation ob
  | .suppose p (.direction true) => [.phrase .firstSuppose, .formula p]
  | .suppose p (.direction false) => [.phrase .converselySuppose, .formula p]
  | .suppose p (.condition l) => .phrase .suppose :: label l ++ [.phrase .holds, .formula p]
  | .substitute ps ob? => .phrase .substituting :: andList substitution ps ++ optObligation ob?
  | .split s => split s
  | .close e ob? => closing e ++ optObligation ob?
  | .similarly lead st ψ e? => replay lead ++ stated st ++ .formula ψ :: optEnding e?
  | .ifDesired xs ob =>
    .phrase .ifDesired :: binders xs ++ .phrase .thenTheDesiredResultHolds :: obligation ob
  | .shown labels e? => .phrase .weHaveShownThat :: andList label labels ++ opt shownEnding e?
  | .block body => .indent :: text body ++ [.dedent]

end

end Print

/-- A core text, printed into ArtaReader's surface syntax, as tokens. -/
def Text.print (t : Text) : List Token := Print.text t

end ArtaSemantics
