import Lean
import ArtaReader
import ArtaSemantics.Printer
import ArtaReader.Certify.Tokens

/-!
# The translator from the surface to the core text

 of the certified check: each ArtaReader
sentence, read from its parse tree, as the core text's sentence (arta-semantics' `Sentence`),
one clause per form. A clause reads the move, the reasons, the frames, the ending, and the labels
from the syntax alone, and never sees the proof term. What the source writes as a formula, and
what it leaves implicit, the clause asks of its slots (`Slots`):
- `elab`, for each formula the source writes, in its role, with what its elaboration needs
  besides its sentence's context (`FormulaSlot`): the sentence's binders it is under, the type it
  is elaborated against, what a chain's link continues, and where in a case it is elaborated;
- `implicit`, for each item the source leaves implicit (`ImplicitSlot`): the goal of `The desired
  result follows`, a case's pattern as the elaborator resolves it, a binding's property, the
  constant a cited name resolves to, and the others `ImplicitSlot` lists. Its answer has the
  type the core records for the item (`ImplicitSlot.Value`): a term, a pattern, names, or a name.

The walk implements the slots in its local context (step 5). Until then the round trip's stub
(`ArtaReader.Certify.RoundTrip`) carries each formula as its source text, and the comparison of the
printed text with the source's tokens checks the structure alone.

The syntax decides every reading: `Let` only introduces, and `Let x be such
that p` is its introduction with the supposition `p`, never a choice; `Suppose` only supposes, so
`Suppose v ∈ S` supposes the fact; `Let x : τ = t` always defines `x`, and `Let x : τ ∈ S` always
binds it in `S`, split at the trailing relation as the elaborator splits them. A text the elaborator
refuses for its reading, as `Let h : p` for a proposition, never reaches the translator.

A form the core cannot record is a refusal (`RefusalKind.gap`), the core's gap, never the
translator's guess. A sentence the translator cannot read is a refusal of the other kind
(`RefusalKind.unread`), the translator's fault, or the elaborator's, where the source does not
elaborate.

This module is not part of the `ArtaReader` library: `ArtaCli.lean` and the tests import it, as they
import the other certified-check modules, so that no text's build depends on it.
-/

namespace Arta.Certify.Core

open Lean (Name Syntax mkNode mkNullNode choiceKind groupKind scientificLitKind)
open ArtaSemantics

/-! ## Slots -/

/-- What a formula the source writes is, to its elaborator. -/
inductive FormulaRole where
  /-- A statement: a claim, a supposition, a property, a case. -/
  | statement
  /-- A value: a witness, a definiens, an operand, what an induction or a case analysis is on, a
  bound's side. -/
  | value
  /-- A type. -/
  | type
  /-- A justification, `:= j`. -/
  | justification
  /-- A fact a reason cites or an operation operates on, written as a term: `‹p›`, `ha.2`,
  `(null_adjoint T)` (`Cited.term`), a proof elaborated with no expected type. -/
  | fact
  /-- A judgment a simultaneous induction's head names, `Ev n`, its names not in scope the
  variables its claims bind, which it is abstracted over, `fun n => Ev n` (`Inducted`). -/
  | judgment
  /-- The expression of strong induction: `n = e` names `e` rather than stating an equation. -/
  | inducted
  deriving BEq, Repr, Inhabited

/-- What a binder of a sentence's own ranges over, as the source gives it. -/
inductive BinderDomain where
  /-- A type written for it, `x : τ`, `(x : α)`. -/
  | type (τ : Syntax)
  /-- A bound written for it, `x ∈ S`, `n > 0`: its type is what the bound's side ranges over. -/
  | bound (relation side : Syntax)
  /-- What the claim's binding `form` says, a range or an `If`'s (`Arta.bindingOf`): the type at
  which ArtaReader binds it (`Arta.Binding.read`). -/
  | binding (form : Syntax)
  /-- Nothing written: the type Lean infers for it from the formula `form` it occurs in, as
  ArtaReader's elaborator elaborates `Choose x such that p x` (`textLinks`). -/
  | inferred (form : Syntax)
  /-- Nothing written: the type of the goal's "for every" it introduces, `Let x be such that p`. -/
  | goal
  /-- The value of a stated motive, a natural number. -/
  | step
  /-- The function and its index, inferred independently from a pointwise choice. -/
  | eachFunction (source : Syntax)
  | eachIndex (source : Syntax)
  /-- The function type reconstructed from a pointwise definition. -/
  | eachDefinition (source : Syntax)

/-- Whether it is what the claim's binding `form` says. -/
def BinderDomain.isBinding (form : Syntax) : BinderDomain → Bool
  | .binding other => other == form
  | _ => false

/-- A binder of the sentence's own that a formula is under: its name and what it ranges over. -/
structure BinderSpec where
  name : Name
  domain : BinderDomain

/-- What the relation reads a value against, of the goal its sentence is read against. -/
inductive FromReading where
  /-- The domain of the goal's `i`th existential, for `Take`'s `i`th witness: `1` in `Take 1` for
  `∃ C : ℝ, C > 0` is a real. -/
  | witness (i : Nat)
  /-- The type of the variable the goal's `∀` binds, which a `Let` introduces, for the side `S`
  of its bound `x r S`: `Set.univ` in `Let v ∈ Set.univ` for `∀ v : ℕ, …` is a set of naturals.
  The relation, as written, is what relates the two. -/
  | letBound (relation : Syntax)

/-- The type a formula is elaborated against. -/
inductive Expected where
  /-- None: a value whose type its own text decides, a fact written as a term, a justification
  (which enters by position, never elaborated again). -/
  | none
  /-- A proposition: a statement. -/
  | prop
  /-- A sort: a type. -/
  | sort
  /-- The type another formula of the sentence writes, the slot whose syntax is `type`: the
  definiens of `Define x : τ = t` against `τ`. -/
  | ofSlot (type : Syntax)
  /-- The type of the term another formula of the sentence writes, the slot whose syntax is
  `term`: `e` in `Substituting e for x` against `x`'s type. -/
  | typeOf (term : Syntax)
  /-- The type of the sides of the equation an operation operates on, the fact `fact?` (none: the
  equation above): `t` in `Adding t to both sides of h`. -/
  | sideOf (fact? : Option Syntax)
  /-- A function applied to either side of the named equation. Its domain comes from that
  equation, and its codomain is inferred from the function's own text. -/
  | functionOn (fact? : Option Syntax)
  /-- A multiplicative operand, read in its application to an equation's side. Multiplication
  may be heterogeneous, as a rectangular matrix times its transpose. -/
  | multiplier (fact? : Option Syntax) (onRight : Bool)
  /-- The type of the variable `name` that the statement or fact `of?` binds (none: the equation
  above): `t` in `Taking x = t in h`. -/
  | boundBy (of? : Option Syntax) (name : Syntax)
  /-- An operand against the input domain of the declared operation. -/
  | operationOperand (operation : Syntax)
  /-- A claim's named existential witness, under its leading universals. Earlier existential
  witnesses must be determined by the written value's type. -/
  | namedWitness (statement name : Syntax)
  /-- A function of the goal the relation reads the sentence against. -/
  | fromReading (r : FromReading)

/-- A link of a chain after the first, which the core records whole (`b ≤ c` for the link `≤ c`
after `a = b`): the previous link's statement, whose right side as elaborated this one continues
from (ArtaReader's `rightSide`), and the link's relation. -/
structure LinkContinuation where
  previous : Syntax
  relation : Syntax

/-- Where in its sentence a formula is elaborated: at the sentence, or, for a case's premises and a
computation's conditions, after the branch's binders, inside the case (`caseTelescope`), which
mention the fields its pattern names. -/
inductive SlotPoint where
  | sentence
  | caseBranch
  /-- The induction-hypothesis clause after a supposition, read where its hypothesis is bound. -/
  | afterSupposition
  deriving BEq, Repr, Inhabited

/-- Native whole-form elaboration keeps inferred domains and their property together. -/
inductive BindingSource (α : Type) where
  | choice (witnesses : α)
  | hypothesis (condition : α)

def BindingSource.map {α β : Type} (f : α → β) : BindingSource α → BindingSource β
  | .choice a => .choice (f a)
  | .hypothesis a => .hypothesis (f a)

def BindingSource.value {α : Type} : BindingSource α → α
  | .choice a | .hypothesis a => a

/-- A formula the source writes: its syntax and role, and what its elaboration needs besides the
context of its sentence: the sentence's binders it is under, in order;
the type it is elaborated against; for a link after the first, what it continues; and the point
in the sentence where it is elaborated. The stub slots read the syntax alone. -/
structure FormulaSlot where
  stx : Syntax
  role : FormulaRole
  under : List BinderSpec := []
  expected : Expected := .none
  whole? : Option LinkContinuation := none
  /-- A choice's written names/range; set memberships precede this written property. -/
  choiceRange? : Option (List Name × Syntax) := none
  /-- The relation of a choice's range, `∈` unless the range writes another, as `x > 0`. -/
  choiceRelation : String := "∈"
  point : SlotPoint := .sentence
  /-- Original syntax whose whole elaboration supplies inferred binders and their property. -/
  sourceBinders? : Option (BindingSource Syntax) := none

/-- A case's pattern, as the elaborator resolves it: a constructor and the names of its fields, or,
for a disjunction's case, its premise (`Split.case`). -/
inductive CasePattern where
  | constructor (name : Name) (fields : List Name)
  | premise (p : ArtaSemantics.Term)
  deriving BEq, Inhabited

/-- What the source leaves implicit and the core records, asked of the slot `implicit`: each the
tokenizer's hole of the same name (`Arta.Certify.Hole`). -/
inductive ImplicitSlot where
  /-- The goal, the claim of `The desired result follows`, at the sentence `ref`. -/
  | goal (ref : Syntax)
  /-- The supposition of `Suppose not`: P for a goal ¬ P, otherwise the goal's negation. -/
  | negatedGoal (ref : Syntax)
  /-- The statement of condition `(c)`, in the sentence `ref`. -/
  | condition (label : Char) (ref : Syntax)
  /-- The result the labels state, that the conditions are equivalent, in the sentence `ref`. -/
  | equivalence (labels : List Char) (ref : Syntax)
  /-- A case's pattern, `stx` as the source writes it. -/
  | pattern (stx : Syntax)
  /-- The names the claim's binding `form` binds (`Arta.Binding.read`), as those of `If p` are the
  names of `p` not yet in scope. -/
  | binderNames (form : Syntax)
  /-- The type at which it binds each of them, under one binder for each before it. -/
  | binderTypes (form : Syntax)
  /-- What it supposes of them, if anything, as one statement of them all, under one binder for
  each, in order, and then `after` more: `u ∈ U ∧ w ∈ U` for `If u, w ∈ U`. -/
  | hypothesis (form : Syntax) (after : Nat)
  /-- The property a bound implies, `x ∈ S` from `∈ S`, if the binding states it: of the first
  of `names` alone, under one binder for it, as a binding that introduces each name with a
  hypothesis of its own reads it (`Binders`). -/
  | property (names : List Name) (relation side : Syntax)
  /-- The set of a bound `∈ S` as a type, if the binding introduces its names at it. -/
  | asType (side : Syntax)
  /-- What the noun phrase of the group `group` says of the first of `names`, under one binder for
  it, if it supposes something of each name (`Preamble.NounReading.supposed`), as `hm` says that
  `m` is a multiple of 3. -/
  | nounProperty (names : List Name) (group : Syntax)
  /-- The type the noun phrase of the group `group` gives its names, if it gives one
  (`Preamble.NounReading.unconstrained`, `former`), as a linear map's structure. -/
  | nounType (group : Syntax)
  /-- A choice ranges over the side itself only when its own type is a sort. -/
  | choiceType (side : Syntax)
  /-- A mixed choice group's domain, read from its whole source existential. Earlier witnesses
  are abstracted, as for an explicitly dependent typed witness. -/
  | witnessType (witnesses property : Syntax) (index : Nat)
  /-- A generalized variable's existing type, where its group leaves it implicit. -/
  | generalizedType (name : Syntax)
  /-- The known domain predicates stated of generalized variables already in scope. -/
  | generalizedProperty (binding : Syntax)
  /-- The pointwise existence stated by a `For each` choice. -/
  | eachPointwise (source : Syntax)
  /-- The independently inferred function type of a pointwise definition. -/
  | eachDefinitionType (source : Syntax)
  /-- The size of `stx`, that `We use induction on the size of x` inducts on. -/
  | sizeOf (stx : Syntax)
  /-- The underlying type of a unique definition's bound witness. -/
  | uniqueType (source : Syntax)
  /-- Its defining predicate, including membership when the domain is a set. -/
  | uniquePredicate (source : Syntax)
  /-- The missing premise identified by a library descriptor and the source goal's context. -/
  | namedPremise (descriptor : Syntax)
  /-- The name a reason cites, `stx` a name or a number: the constant the command's scope
  resolves it to, unless the context shadows it (decision F). -/
  | cited (stx : Syntax)
  /-- The operation declaration chosen from the written operands and source context. -/
  | operation (stx : Syntax)

/-- What the core records for an implicit item. -/
def ImplicitSlot.Value : ImplicitSlot → Type
  | .generalizedType _ | .witnessType .. => ArtaSemantics.Term
  | .pattern _ => CasePattern
  | .binderNames _ => List Name
  | .binderTypes _ => BinderTypes
  | .hypothesis .. | .property .. | .generalizedProperty _ => Option ArtaSemantics.Term
  | .asType _ | .choiceType _ | .nounProperty .. | .nounType _ => Option ArtaSemantics.Term
  | .cited _ | .operation _ => Name
  | .goal _ | .negatedGoal _ | .condition .. | .equivalence .. | .sizeOf _ | .eachPointwise _ | .eachDefinitionType _ | .namedPremise _ | .uniqueType _ | .uniquePredicate _ =>
    ArtaSemantics.Term

instance : (s : ImplicitSlot) → BEq s.Value
  | .pattern _ => inferInstanceAs (BEq CasePattern)
  | .binderNames _ => inferInstanceAs (BEq (List Name))
  | .binderTypes _ => inferInstanceAs (BEq BinderTypes)
  | .hypothesis .. | .property .. | .generalizedProperty _ | .asType _ | .choiceType _
  | .nounProperty .. | .nounType _ => inferInstanceAs (BEq (Option ArtaSemantics.Term))
  | .cited _ | .operation _ => inferInstanceAs (BEq Name)
  | .goal _ | .negatedGoal _ | .condition .. | .equivalence .. | .sizeOf _ | .eachPointwise _
  | .eachDefinitionType _ | .namedPremise _ | .uniqueType _ | .uniquePredicate _
  | .generalizedType _ | .witnessType .. => inferInstanceAs (BEq ArtaSemantics.Term)

/-- An implicit item's value with `f` of each of its terms in the term's place, in order. -/
def ImplicitSlot.mapTermsM {m : Type → Type} [Monad m]
    (f : ArtaSemantics.Term → m ArtaSemantics.Term) : (s : ImplicitSlot) → s.Value → m s.Value
  | .pattern _, (.premise p : CasePattern) => return CasePattern.premise (← f p)
  | .pattern _, (.constructor c fields : CasePattern) => return CasePattern.constructor c fields
  | .binderNames _, (names : List Name) => return names
  | .binderTypes _, (types : BinderTypes) => match types with
    | .none => return BinderTypes.none
    | .shared τ => return BinderTypes.shared (← f τ)
    | .each τs => return BinderTypes.each (← τs.mapM f)
    | .noun c plural holes => return BinderTypes.noun c plural (← holes.mapM f)
  | .hypothesis .., (p? : Option ArtaSemantics.Term)
  | .property .., (p? : Option ArtaSemantics.Term)
  | .generalizedProperty _, (p? : Option ArtaSemantics.Term)
  | .asType _, (p? : Option ArtaSemantics.Term) | .choiceType _, (p? : Option ArtaSemantics.Term)
  | .nounProperty .., (p? : Option ArtaSemantics.Term)
  | .nounType _, (p? : Option ArtaSemantics.Term) => p?.mapM f
  | .cited _, (n : Name) | .operation _, (n : Name) => return n
  | .goal _, (t : ArtaSemantics.Term) | .negatedGoal _, (t : ArtaSemantics.Term)
  | .condition .., (t : ArtaSemantics.Term) | .equivalence .., (t : ArtaSemantics.Term)
  | .sizeOf _, (t : ArtaSemantics.Term) | .eachPointwise _, (t : ArtaSemantics.Term)
  | .eachDefinitionType _, (t : ArtaSemantics.Term) | .namedPremise _, (t : ArtaSemantics.Term)
  | .uniqueType _, (t : ArtaSemantics.Term) | .uniquePredicate _, (t : ArtaSemantics.Term)
  | .generalizedType _, (t : ArtaSemantics.Term)
  | .witnessType .., (t : ArtaSemantics.Term) => f t

/-- The translator's callbacks, which the walk implements in its local context: one for each
formula the source writes, one for each item it leaves implicit. -/
structure Slots (m : Type → Type) where
  «elab» : FormulaSlot → m ArtaSemantics.Term
  implicit : (s : ImplicitSlot) → m s.Value

/-! ## Refusals -/

/-- Whose a refusal is: the core's, which cannot record the sentence as the source writes it, a
open question; or the translator's, which has no reading of it, a fault. -/
inductive RefusalKind where
  | gap
  | unread
  deriving BEq, Repr, Inhabited

/-- Why the translator refuses a sentence, and where. -/
structure Refusal where
  kind : RefusalKind
  ref : Syntax
  why : String
  deriving Inhabited

/-- The numbered displays and resolved explicit definition citations encountered while reading
the proof. A cited number names a display before a book's result. -/
structure State where
  displays : Array String := #[]
  definitionCitations : List Name := []
  deriving Inhabited

variable {m : Type → Type} [Monad m] [MonadExceptOf Refusal m] [Lean.MonadEnv m]

/-- What the translator reads under: its slots, the binders of the sentence it is in that a
formula it asks for is under, and an optional hook that intercepts nested proof blocks without
descending into them (`SentenceParts`). -/
structure TransScope (m : Type → Type) where
  slots : Slots m
  under : List BinderSpec := []
  onBlock? : Option (Syntax → m Unit) := none

/-- The translator, given its slots, with the displays numbered so far. -/
abbrev TransM (m : Type → Type) := ReaderT (TransScope m) (StateT State m)

/-- A sentence read: a sentence, or a label alone, as `(a)` on its own line, whose frames are the
next sentence's. -/
inductive Translated where
  | sentence (s : Sentence)
  | frames (fs : List Frame)

instance : Inhabited Translated := ⟨.frames []⟩

/-- A translation that asks, as data, for the formulas and implicit items its slots give and for
the sentences it contains to be read, so that it runs in any monad (`interpretProg`): what a
registered clause runs in (`RegisteredClause`). -/
inductive Prog (α : Type) where
  | pure (a : α)
  | refuse (r : Refusal)
  | ask (s : FormulaSlot) (k : ArtaSemantics.Term → Prog α)
  | askImplicit (s : ImplicitSlot) (k : s.Value → Prog α)
  /-- Read the sentence `stx` under the binders `under`, in the state `state`: its reading, and
  the state after it. -/
  | readSentence (stx : Syntax) (under : List BinderSpec) (state : State)
      (k : Translated × State → Prog α)
  /-- The environment the translation reads, as its labels' declarations (`ArtaReader.Labels`). -/
  | env (k : Lean.Environment → Prog α)

/-- `p`, then `f` of what it gives. -/
def Prog.bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .pure a, f => f a
  | .refuse r, _ => .refuse r
  | .ask s k, f => .ask s fun t => (k t).bind f
  | .askImplicit s k, f => .askImplicit s fun v => (k v).bind f
  | .readSentence stx under state k, f => .readSentence stx under state fun r => (k r).bind f
  | .env k, f => .env fun e => (k e).bind f

instance : Monad Prog where
  pure := .pure
  bind := Prog.bind

/-- `p`, or, if it refuses, `h` of the refusal. -/
def Prog.tryCatch {α : Type} : Prog α → (Refusal → Prog α) → Prog α
  | .pure a, _ => .pure a
  | .refuse r, h => h r
  | .ask s k, h => .ask s fun t => (k t).tryCatch h
  | .askImplicit s k, h => .askImplicit s fun v => (k v).tryCatch h
  | .readSentence stx under state k, h => .readSentence stx under state fun r => (k r).tryCatch h
  | .env k, h => .env fun e => (k e).tryCatch h

instance : MonadExceptOf Refusal Prog where
  throw := .refuse
  tryCatch := Prog.tryCatch

/-- A registered clause reads the environment by asking for it; it never changes it. -/
instance : Lean.MonadEnv Prog where
  getEnv := .env .pure
  modifyEnv _ := .pure ()

/-- Refuse: the core cannot record what `ref` writes. -/
def gap {α : Type} (ref : Syntax) (why : String) : TransM m α :=
  throwThe Refusal { kind := .gap, ref, why }

/-- Refuse: the translator cannot read `ref`. -/
def unread {α : Type} (ref : Syntax) (why : String) : TransM m α :=
  throwThe Refusal { kind := .unread, ref, why }

/-- A formula the source writes, as its slot elaborates it, under the binders in scope. -/
def formula (role : FormulaRole) (stx : Syntax) (expected : Expected := .none)
    (whole? : Option LinkContinuation := none) (point : SlotPoint := .sentence)
    (choiceRange? : Option (List Name × Syntax) := none) (sourceBinders? : Option (BindingSource Syntax) := none)
    (choiceRelation : String := "∈") :
    TransM m ArtaSemantics.Term := do
  let scope ← read
  scope.slots.«elab»
    { stx, role, under := scope.under, expected, whole?, choiceRange?, point, sourceBinders?,
      choiceRelation }

/-- A statement the source writes, a proposition. -/
def statement (stx : Syntax) (whole? : Option LinkContinuation := none)
    (point : SlotPoint := .sentence) : TransM m ArtaSemantics.Term :=
  formula .statement stx .prop whole? point

/-- A value the source writes, against `expected`. -/
def value (stx : Syntax) (expected : Expected := .none) : TransM m ArtaSemantics.Term :=
  formula .value stx expected

/-- A type the source writes. -/
def typeOf (stx : Syntax) : TransM m ArtaSemantics.Term := formula .type stx .sort

/-- An item the source leaves implicit, as its slot gives it. -/
def implicit (s : ImplicitSlot) : TransM m s.Value := do
  (← read).slots.implicit s

/-- What ArtaReader reads, or, where it misreads the text, its refusal. -/
def asRead {α : Type} : Except Arta.Misread α → TransM m α
  | .ok a => pure a
  | .error (ref, why) => unread ref why

/-- Read `k` under the binders `bs` of the sentence besides those in scope. -/
def withUnder {α : Type} (bs : List BinderSpec) (k : TransM m α) : TransM m α :=
  withReader (fun s => { s with under := s.under ++ bs }) k

/-! ## Names, labels, relations, citations -/

/-- A name the text writes, as a binder's. -/
def nameOf (stx : Syntax) : TransM m Name := do
  unless stx.isIdent do unread stx "a name was expected here"
  return identName stx

/-- The letter of a label `(a)`, given its words (`(a)`'s identifier) or the label: the letter of
the item it names, a declared label's by its declared index (`Labels.letterIn`), so that the core
records a label by the item it names, as it records a cited name by the constant it resolves to
(decision F). -/
def letterOf (body : Syntax) : TransM m Char := do
  if body.isIdent then
    let s := (identName body).toString
    -- An undeclared label of several letters, as before declared labels.
    unless s.length == 1 || Labels.declared (← Lean.getEnv) body do
      unread body s!"a condition or part is labeled by one letter, not `{s}`"
  match Labels.letterIn (← Lean.getEnv) body with
  | .ok c =>
    unless c.isLower do gap body "the core labels at most 26 items, `(a)` to `(z)`"
    return c
  | .error why => unread body why

/-- A label `(a)` or `(hlen)` as its spelling alone reads: one lowercase letter a part's, any other
a fact's, as a case's label is. -/
def plainLabel (ident : Syntax) : Label :=
  let s := (identName ident).toString
  if s.length == 1 && s.front.isLower then .part s.front else .fact (identName ident)

/-- A label `(a)` or `(hlen)` before a sentence or in an aim: a part's label is one lowercase
letter, or one the statement declares, by the letter of its item; any other a fact's. -/
def partOrFactLabel (ident : Syntax) : TransM m Label := do
  if Labels.declared (← Lean.getEnv) ident then return .part (← letterOf ident)
  return plainLabel ident

/-- The relation a bound `stx` writes: the core's named one, or any other by its symbol
(`Relation.other`), as a chain's link reads it (`chainRelationOf`), since a claim's range and a
binding bound by any relation a chain continues by (`Arta.isRelationIn`). Its meaning is the
bound's property, an implicit slot elaborated from the relation as written. -/
def relationOf (stx : Syntax) : TransM m Relation :=
  return chainRelationOf (firstAtomText stx)

/-- A result or fact a reason cites by name or number: a display numbered before, by its number;
otherwise as the slot resolves it; an earlier part, `(a)`, by its fact `part_a`; or a fact written
as a term, `‹p›`, `ha.2`, as its slot elaborates it (`Cited.term`). -/
def citedTermOf (stx : Syntax) : TransM m ArtaSemantics.Cited := do
  if stx.isIdent then return .result (← implicit (.cited stx))
  -- `the positivity hypothesis`, as the text names it (`Supposition.named`).
  if let some words := Numbering.hypothesisPhrase? stx then
    return .result (Numbering.phraseIdentifier words)
  if let some number := stx.isLit? scientificLitKind then
    if (← get).displays.contains number then return .result (.mkSimple number)
    return .result (← implicit (.cited stx))
  if stx.getKind == ``Lean.Parser.Term.paren && stx[1].isIdent then
    let label := (identName stx[1]).toString
    if label.length == 1 && label.front.isLower then return .result (.mkSimple s!"part_{label}")
  return .term (← formula .fact stx)

/-- The name `the definition of x` writes, as the slot resolves a cited name (`implicit (.cited
x)`): the constant it names in the command's scope, or the name written, a value the proof
defined. -/
def definedName (stx : Syntax) : TransM m Name := do
  unless stx.isIdent do unread stx "a name was expected here"
  let name ← implicit (.cited stx)
  modify fun state => { state with definitionCitations := name :: state.definitionCitations }
  return name

/-- A label cited (`Arta.labelCited`), one item, read from the syntax and the environment
alone (`Numbering.labelCitation?` resolves it natively): an undeclared letter, an earlier part,
`part_a`, as before labels; any other, the fact it names, as its slot elaborates it
(`Labels.labelFact`), a structure's axiom as its projection. -/
def labelCitedOf (stx : Syntax) : TransM m ArtaSemantics.Cited := do
  let label := stx[0][0]
  if (Numbering.labelsIn stx[0]).size == 1 && !Labels.declared (← Lean.getEnv) label then
    if let [w] := Labels.words label then
      if w.length == 1 && w.front.isLower then return .result (.mkSimple s!"part_{w}")
  return .term (← formula .fact stx)

/-- The items a label citation names (`labelCitedOf`), a range's one by one. -/
def labelCitedItems (stx : Syntax) : TransM m (List ArtaSemantics.Cited) := do
  match Numbering.rangeMembers (← Lean.getEnv) stx with
  | .ok members => members.toList.mapM labelCitedOf
  | .error why => unread stx why

/-- One thing a list of reasons cites, in any of the grammars that cite: a result, a definition,
or the induction hypotheses. -/
partial def citedOf (stx : Syntax) : TransM m ArtaSemantics.Cited := do
  let kind := stx.getKind
  if kind == `Arta.labelCited then
    match ← labelCitedItems stx with
    | [one] => return one
    | _ => gap stx "a range of labels cites several facts, which the core cites only in a list \
        of reasons"
  -- An item of another statement, `1.34(b)`: that statement, as the slot resolves its number.
  if kind == `Arta.crossCited then return .result (← implicit (.cited stx))
  -- A statement label written as words, or a reserved-word label of a structure axiom:
  -- re-elaborate the ordinary label citation in its source context.
  if let some ws := Numbering.citedWords? stx then
    let asLabel := Numbering.labelCitedNode (Numbering.labelNode stx ws)
    if Labels.declared (← Lean.getEnv) asLabel[0][0] ||
        kind == `Arta.IdentSlot.wordLabel then
      return .term (← formula .fact asLabel)
  if kind == `Arta.inductionHypothesis && !absent stx[3] then
    return .inductionHypotheses (some (← nameOf stx[3][1]))
  if kind == `Arta.inductionHypothesis || kind == `Arta.inductionHypotheses then
    return .inductionHypotheses none
  -- `the definition of x`: `x` as the command's scope resolves it, as ArtaReader's validator does
  -- (`resolvedReason?`), so that the library's definition under an `open` is the one cited.
  if kind == `Arta.definitionOf then return .definitionOf [← definedName stx[3]]
  -- `the definitions of f and g`: one item, of each name.
  if kind == `Arta.definitionsOf then
    return .definitionOf (← (Arta.definedNamesParts stx[3]).1.toList.mapM definedName)
  -- A simultaneous induction's hypothesis by its claim's label: the hypothesis, by its name.
  if kind == `Arta.claimHypothesis then return .result (Arta.citedReason stx).getId
  -- `this` among results: the fact named `this`, the latest (arta-semantics'
  -- `Denotes.latestFact`), by its name.
  if kind == `Arta.citedThis then return .result `this
  -- A name, as `namedResult` groups it after its `notFollowedBy`.
  if kind == groupKind && stx.getNumArgs == 1 then return ← citedOf stx[0]
  citedTermOf stx

/-- The things a list cites, a range of labels each of its items. -/
def citedList (l : SourceList) : TransM m (List ArtaSemantics.Cited) :=
  l.items.toList.flatMapM fun item => do
    if item.getKind == `Arta.labelCited then labelCitedItems item else return [← citedOf item]

/-- `using X and Y` after an obligation's claim: the reason that cites them, or none. -/
def citationReasons (stx : Syntax) : TransM m (List Reason) := do
  if absent stx then return []
  let c := if stx.getKind == `Arta.citation then stx else stx[0]
  let (items, separators) := Arta.usingListParts c
  return [.cited (← citedList { items, separators })]

/-- `:= j`: the justification, if written. -/
def justificationOf? (stx : Syntax) : TransM m (Option ArtaSemantics.Term) := do
  if absent stx then return none
  let j := if stx.getKind == `Arta.justification then stx else stx[0]
  return some (← formula .justification j[1])

/-- An obligation a form may have, `using X := j`: none if neither is written. A citation alone
discharges nothing the core prints: no core discharge is written as nothing. -/
def obligationOf? (citationGroup justificationGroup : Syntax) : TransM m (Option Obligation) := do
  let reasons ← citationReasons citationGroup
  match ← justificationOf? justificationGroup with
  | some j => return some (.mk reasons (.term j))
  | none =>
    if reasons.isEmpty then return none
    gap citationGroup "an obligation discharged by its citation alone, with no `:= j`: the core \
      writes every discharge"

/-- An obligation a form always has: a draft where nothing is written. -/
def obligationOf (citationGroup justificationGroup : Syntax) : TransM m Obligation := do
  return (← obligationOf? citationGroup justificationGroup).getD (.mk [] .draft)

/-! ## Binders -/

/-- The set of a bound `∈ S` as a type, as the slot gives it; none for any other relation. -/
def setAsType (relation side : Syntax) : TransM m (Option ArtaSemantics.Term) :=
  if firstAtomText relation == "∈" then implicit (.asType side) else pure none

/-- The binding of `names` with a bound, `∈ S`, `> 0`: the bound, the property it implies of each
name alone, and, for `∈`, its set as a type, each as the slot gives it. -/
def boundBinders (names : List Name) (relation side : Syntax) (types : BinderTypes := .none)
    (sideExpected : Expected := .none) : TransM m Binders := do
  let r ← relationOf relation
  let s ← value side sideExpected
  let property? ← implicit (.property names relation side)
  return { names, types, bound? := some (r, s), property?, asType? := ← setAsType relation side }

/-- The names of a list. -/
def namesOf (l : SourceList) : TransM m (List Name) :=
  l.items.toList.mapM nameOf

/-- The binders `∀ xs, s` writes over a chain whose links continue `s` (`Arta.forallChain?`),
and the binders its links are under: each name at the type written, or, with none written, the
type Lean infers from the chain. -/
def forallBinders (head inner : Syntax) : TransM m (Binders × List BinderSpec) := do
  if head.getKind == ``Lean.Parser.Term.forall then
    let binders := head[1].getArgs
    unless binders.all (·.isIdent) do
      gap head[1] "a chain under `∀` binds its names plainly, as `∀ n m : ℕ`"
    let names := binders.toList.map identName
    if absent head[2] then
      -- The first relation determines the binders, as the native `∀` head does.
      -- The enclosing claimChain also holds justifications and is not a Lean term.
      return ({ names }, names.map fun name => { name, domain := .inferred inner[0][0] })
    let τ := head[2][0][1]
    return ({ names, types := .shared (← typeOf τ) }, names.map fun name => { name, domain := .type τ })
  -- `∀ n ∈ S, s`: a name and its bound.
  let pred := head[2]
  let name ← nameOf head[1][0]
  return (← boundBinders [name] pred[0] pred[1], [{ name, domain := .bound pred[0] pred[1] }])

/-- `e`, a statement of a name under one binder for it, under `k` more binders after that one: its
loose bound variables raised by `k`, from `depth` binders within it. -/
def raiseLoose (k : Nat) : Nat → ArtaSemantics.Term → ArtaSemantics.Term
  | depth, .bvar j => if depth ≤ j then .bvar (j + k) else .bvar j
  | depth, .app f a => .app (raiseLoose k depth f) (raiseLoose k depth a)
  | depth, .lam n t b => .lam n (raiseLoose k depth t) (raiseLoose k (depth + 1) b)
  | depth, .pi n t b => .pi n (raiseLoose k depth t) (raiseLoose k (depth + 1) b)
  | depth, .letE n t v b =>
    .letE n (raiseLoose k depth t) (raiseLoose k depth v) (raiseLoose k (depth + 1) b)
  | depth, .proj s i e => .proj s i (raiseLoose k depth e)
  | _, e => e

/-- What a claim holds under, the binding `b`, in the shape in which the core records it
(`bindingShape`), and the binders that the claim's statements are under. ArtaReader's own reading of
the binding (`Arta.Binding.read`) gives what the source leaves implicit: the names, where the text
alone does not decide them, the type of each, and what the binding supposes of them.
* A bound, `x, y ∈ S`, implies its property and its set as a type: `x ∈ S ∧ y ∈ S` for a set, and
  nothing for a type, over which `k ∈ Fin n` ranges `k` with no hypothesis.
* `If x ∈ X ∧ q` states `q` besides, of all the names. The bound's own property is of `x` alone, put
  under the names after it, and with `q` it is what ArtaReader supposes.
* Any other formula is the property.
* Any other list states each name's type, and its property is all that ArtaReader supposes: the
  bounds, and the condition that the source writes after them. -/
def bindingBinders (b : Arta.Binding) : TransM m (Binders × List BinderSpec) := do
  let under (names : List Name) : List BinderSpec :=
    names.map fun name => { name, domain := .binding b.ref }
  match bindingShape b with
  | .bound g relation side =>
    let names ← if b.form == .formula then implicit (.binderNames b.ref)
      else g.names.toList.mapM (nameOf ·.raw)
    let bound := (← relationOf relation, ← value side)
    return ({ names, bound? := some bound, property? := ← implicit (.hypothesis b.ref 0),
              asType? := ← setAsType relation side }, under names)
  | .boundFurther x relation side further =>
    let names : List Name ← implicit (.binderNames b.ref)
    if names.contains (identName x) && names.head? != some (identName x) then
      unread x s!"`If x ∈ X ∧ q` binds {names} with `{identName x}` not first"
    let bound := (← relationOf relation, ← value side)
    let further ← withUnder (under names) (statement further)
    let property? ← implicit (.hypothesis b.ref[0] (names.length - 1))
    return ({ names, bound? := some bound, further? := some further, property?,
              asType? := ← setAsType relation side }, under names)
  | .formula p =>
    let names ← implicit (.binderNames p)
    let property ← withUnder (under names) <| formula .statement p .prop
      (sourceBinders? := if names.isEmpty then none else some (.hypothesis p))
    return ({ names, property? := some property }, under names)
  | .list _ condition? =>
    let names ← implicit (.binderNames b.ref)
    let types ← implicit (.binderTypes b.ref)
    let property? ← match condition? with
      | some p => do
        let whole := some (.hypothesis b.ref)
        let said ← withUnder (under names) (formula .statement p .prop (sourceBinders? := whole))
        pure (some said)
      | none => implicit (.hypothesis b.ref 0)
    return ({ names, types, property? }, under names)

/-- The witnesses a choice names, with the property it states (`witnessNames`): their names and
bound, or their type, one group of the binder grammar (`Arta.Binders.groups`), or their types,
`(x : α) (y : β)`, one type for each name. A stated property is the binding's, a bound's included,
so the bound implies none of its own. One noun domain records its declared constant, number and
parameters. Several groups normalize to a type per witness and the full source predicate. -/
def witnessBinders (stx property : Syntax) : TransM m Binders := do
  let inner := stx[0]
  if inner.getKind == ``Arta.Binders.groups then
    let gs := Arta.Binders.groupsOf inner
    if gs.size > 1 then
      let names ← (gs.toList.flatMap (·.names.toList)).mapM (nameOf ·.raw)
      let types ← (List.range names.length).mapM fun i => implicit (.witnessType stx property i)
      let p ← withUnder (names.map fun name => { name, domain := .inferred property })
        (formula .statement property .prop (sourceBinders? := some (.choice stx)))
      return { names, types := .each types, property? := some p }
    if gs.isEmpty then gap inner "a choice binds no witnesses"
    let g := gs[0]!
    let names ← g.names.toList.mapM (nameOf ·.raw)
    match g.domain with
    | .none =>
      let p ← withUnder (names.map fun name => { name, domain := .inferred property })
        (formula .statement property .prop (sourceBinders? := some (.choice stx)))
      return { names, property? := some p }
    | .type τ =>
      let p ← withUnder (names.map fun name => { name, domain := .type τ }) (statement property)
      return { names, types := .shared (← typeOf τ), property? := some p }
    | .pred pred relation side =>
      let r ← relationOf pred[0]
      let s ← value side
      let asType? ← if relation == "∈" then implicit (.choiceType side) else pure none
      let p ← withUnder (names.map fun name => { name, domain := .bound pred[0] side })
        (formula .statement property .prop (choiceRange? := some (names, side))
          (choiceRelation := relation))
      return { names, bound? := some (r, s), property? := some p, asType? }
    | .noun constant plural holes =>
      let p ← withUnder (names.map fun name => { name, domain := .inferred property })
        (formula .statement property .prop (sourceBinders? := some (.choice stx)))
      return {
        names, types := .noun constant plural (← holes.toList.mapM (value ·.raw)),
        property? := some p }
  let groups := inner.getArgs
  if let some g := groups.find? (·[1].getArgs.size != 1) then
    gap g "typed witnesses each with a type of their own: the core writes one type for each name"
  let names ← groups.toList.mapM (nameOf ·[1][0])
  -- Each type under the names before it, `(x : α) (y : β x)`; the property under all of them.
  let specs := (names.zip groups.toList).map fun (name, g) => { name, domain := .type g[3] }
  let types ← (List.range groups.size).mapM fun i =>
    withUnder (specs.take i) (typeOf groups[i]![3])
  let p ← withUnder specs (statement property)
  return { names, types := .each types, property? := some p }

/-! ## Claims -/

/-- A claim's statement about labeled conditions (`Labels.conditionClaim?`): `(b) holds`, the
condition's statement; `(a) implies (b)`, within the implication open from (a), the statement of
(b), and the implication it ends; or the equivalence the labels state. Any other label formula is a
formula, as its slot elaborates it. -/
def labelStatement (stx : Syntax) :
    TransM m (ArtaSemantics.Term × Option (Char × Char)) := do
  match Labels.conditionClaim? stx with
  | some (.holds refs) => return (← implicit (.condition (← letterOf refs[0]![0]) stx), none)
  | some (.implies a b) =>
    let (a, b) := (← letterOf a, ← letterOf b)
    return (← implicit (.condition b stx), some (a, b))
  | some (.equivalent refs) =>
    let labels ← refs.toList.mapM (letterOf ·[0])
    return (← implicit (.equivalence labels stx), none)
  | none => return (← statement stx, none)

/-- An implication between two conditions, `(a) implies (b)`, as what a sentence completes. -/
def implicationOf (impl : Syntax) : TransM m ArtaSemantics.Completed :=
  return .implication (.condition (← letterOf impl[0][1])) (.condition (← letterOf impl[2][1]))

/-- How a claim ends (`claimEnding`): a cited contradiction retains the named opponents;
an uncited contradiction is found by inspection. Neither asks for a written justification. -/
def endingOf (stx : Syntax) : TransM m ArtaSemantics.Ending := do
  let alt := stx[1]
  let words := alt.getArgs
  let byInspection : Obligation := .mk [] .inspection
  match firstAtomText alt with
  | "as" => return .desired
  | "a" => return .contradiction [] byInspection
  | "which" =>
    let written := (ending.contradictedList words[2]!).1
    let against ← citedList written
    -- Each printed copy has its own source slots: the independent source check must
    -- authenticate the replay's opponents as well as the ending's citation-use claims.
    return .contradiction against (.mk [] (.citedContradiction (← citedList written)))
  | "contradicting" =>
    let written := (ending.contradictedList words[1]!).1
    let against ← citedList written
    return .contradiction against (.mk [] (.citedContradiction (← citedList written)))
  | "completing" =>
    let what := words[3]!
    if absent what then return .completing .proof
    let what := what[0]
    if firstAtomText what == "that" then return .completing (← implicationOf what[1])
    return .completing (.part (.part (← letterOf what[1][1])))
  | "proving" => return .completing (← implicationOf words[2]!)
  | other => unread stx s!"no ending reads `{other}`"

/-- A link's own citations and known reason, discharged by its written leaf. -/
def linkObligation (citationGroup sinceGroup justificationGroup : Syntax) : TransM m Obligation := do
  let obligation ← obligationOf citationGroup justificationGroup
  if absent sinceGroup then return obligation
  let .mk reasons discharge := obligation
  return .mk (reasons ++ [.fact (← statement sinceGroup[0][2])]) discharge

/-- A link of a chain: its relation (none for the first), statement, witness, and obligation. -/
def linkOf (relation? : Option Syntax) (stmt citationGroup witnessGroup justificationGroup :
    Syntax) (whole? : Option LinkContinuation := none)
    (sinceGroup : Syntax := mkNullNode) : TransM m ArtaSemantics.Link := do
  let r := relation?.map (chainRelationOf ∘ firstAtomText)
  let s ← statement stmt whole?
  let w ← if absent witnessGroup then pure none else do
    let w := witnessGroup[0]
    pure (some (← nameOf w[2], ← value w[4] (.namedWitness stmt w[2])))
  return .mk r s w (← linkObligation citationGroup sinceGroup justificationGroup)

instance : Inhabited Chain := ⟨.mk { names := [] } [] none []⟩

/-- What a claim's consequences hold under, as ArtaReader reads them (`Validate.walkClaim`,
`Arta.elabIfClaim`): the binders of `If p, then q` or of the claim's range, `q for every v ∈
V`, so that `If u ∈ U, then q, which implies that r` claims `r` for every `u ∈ U` as well; with neither, a consequence's own range, `so q for each k`, for the consequences
after it. Nothing for a chain under `∀ xs`, whose consequences follow the claim it proves, nor for
the range of `Because p, q` and of an operation's claim, whose consequences ArtaReader reads after
the claim (`Arta.sinceWith`, `Validate.walkSince`). -/
structure Opening where
  /-- The binders. -/
  binders : Binders
  /-- The binders the consequences' statements are under. -/
  specs : List BinderSpec
  /-- The binding they record, which a consequence's own range may say again
  (`Arta.bindingUnder`). -/
  binding : Arta.Binding

mutual

/-- A claim (`claimChain`), and its consequences, which the core records as its sentence's: what
it holds under, its links, and its ending. A chain of equivalences is read as the elaborator reads
it (`Arta.regroupChainShape`), a chain under `∀ xs` within the binders
(`Arta.forallChain?`). Each consequence is a claim under what the claim's consequences hold
under (`Opening`): `opening?`, an `If p, then`'s around the chain, or else the chain's range, if
`rangeOpens`. -/
partial def chainOf (stx : Syntax) (holdsUnder : List BinderSpec := [])
    (opening? : Option Opening := none) (rangeOpens := true) : TransM m (Chain × List Consequence) := do
  let stx := Arta.regroupChainShape (← Lean.getEnv) stx
  if let some (head, inner) := Arta.forallChain? (← Lean.getEnv) stx then
    let (under, specs) ← forallBinders head inner
    -- The consequences hold under the binders around the chain, not under its `∀`'s.
    let (.mk innerUnder links ending? nested, cs) ←
      chainOf inner (holdsUnder ++ specs) opening? rangeOpens
    unless innerUnder == { names := [] } do
      gap head "a claim under `∀` and a range at once: the core's claim holds under one binding"
    return (.mk under links ending? nested, cs)
  let head := stx[0]
  let steps := stx[1].getArgs.map fun s =>
    if s.getKind == `Arta.chainStep || s.getKind == `Arta.iffStep then s else s[0]!
  -- What the claim holds under, its range `… for every n`, which every link's statement is under.
  -- ArtaReader refuses a second range, and one under a binding that it does not say again.
  discard <| asRead (Arta.bindingUnder (opening?.map (.ofClaim ·.binding none)) stx)
  let own? ← (Arta.rangesOf stx)[0]?.mapM fun range => do
    let binding ← asRead (Arta.bindingOf range)
    let (binders, specs) ← bindingBinders binding
    pure { binders, specs, binding : Opening }
  let under := (own?.map (·.binders)).getD { names := [] }
  let specs := (own?.map (·.specs)).getD []
  let (links, ending?) ← withUnder (holdsUnder ++ specs) (linksOf stx head steps)
  let opening? := opening? <|> if rangeOpens then own? else none
  return (.mk under links ending? [], ← consequencesOf stx[2].getArgs.toList opening?)

/-- A claim's links, each with its obligation, and how it ends. -/
partial def linksOf (stx head : Syntax) (steps : Array Syntax) :
    TransM m (List ArtaSemantics.Link × Option ArtaSemantics.Ending) := do
  let mut links : Array ArtaSemantics.Link := #[]
  let mut endings : Array ArtaSemantics.Ending := #[]
  -- The statement the next link continues from, none after a labelled condition.
  let mut previous : Option Syntax := none
  if isLabelFormula head[0] then
    let (s, implication?) ← labelStatement head[0]
    links := links.push (.mk none s none (← linkObligation head[3] head[5] head[6]))
    let completion := head[2]
    match implication? with
    | some (a, b) =>
      -- `(a) implies (b), completing the proof`: the implication's end, and the whole proof's.
      let whole := !absent completion && firstAtomText completion[0][1] == "completing" &&
        absent completion[0][1][3]
      if whole then
        endings := endings.push (.completing (.implicationAndProof (.condition a) (.condition b)))
      else
        unless absent completion do endings := endings.push (← endingOf completion[0])
        endings := endings.push (.completing (.implication (.condition a) (.condition b)))
    | none => unless absent completion do endings := endings.push (← endingOf completion[0])
  else
    links := links.push (← linkOf none head[0] head[3] head[4] head[6] (sinceGroup := head[5]))
    unless absent head[2] do endings := endings.push (← endingOf head[2][0])
    previous := some head[0]
  for step in steps do
    let whole? := previous.map fun p => { previous := p, relation := step[0] }
    links := links.push (← linkOf (some step[0]) step[1] step[4] mkNullNode step[6] whole? step[5])
    unless absent step[3] do endings := endings.push (← endingOf step[3][0])
    previous := some step[1]
  let ending? ← match endings with
    | #[] => pure none
    | #[e] => pure (some e)
    | _ => gap stx "a chain that ends more than once: the core's claim ends once"
  return (links.toList, ending?)

/-- Consequences, `which implies that r`, each a claim, its reasons none of its own, under
`opening?`, its statements under those binders; or else under its own range, if it has one. As
ArtaReader reads it (`Arta.consequenceChain`), each is a claim whose consequences are those after
it, so that they hold under its range too. A consequence whose own range says its claim's again
(`Arta.bindingUnder`) is read under it, as the source writes it there. -/
partial def consequencesOf (cs : List Syntax) (opening? : Option Opening) :
    TransM m (List Consequence) := do
  let some c := cs.head? | return []
  let chainStx := mkNode `Arta.claimChain #[c[3], c[4], mkNullNode cs.tail.toArray]
  match opening? with
  | some o =>
    if (Arta.rangesOf chainStx).isEmpty then
      let (.mk _ links ending? nested, rest) ← chainOf chainStx o.specs opening?
      return .mk [] (.mk o.binders links ending? nested) :: rest
    let (chain, rest) ← chainOf chainStx (opening? := opening?)
    return .mk [] chain :: rest
  | none =>
    let (chain, rest) ← chainOf chainStx
    return .mk [] chain :: rest

end

/-! ## Sentences -/

/-- How a sentence starts, before its move: the lead the core records, and the reasons. -/
structure Start where
  lead? : Option String := none
  reasons : List Reason := []

/-- The start that a word before the verb makes: `Thus`, `Hence`, `So`, the consequence word,
which asserts the same before every move; any other a lead, spelled as the
word table spells it. -/
def startOf (word : Syntax) : Start :=
  let w := atomText word
  if ["Thus", "Hence", "So", "thus", "hence", "so"].contains w then
    { reasons := [.word .consequence] }
  else { lead? := some w.capitalize }

/-- Both starts, the first's lead kept: a lead, then reasons. -/
def Start.append (a b : Start) : Start :=
  { lead? := a.lead? <|> b.lead?, reasons := a.reasons ++ b.reasons }

/-- A sentence with nothing but its start and its move. -/
def moved (start : Start) (move : Move) (consequences : List Consequence := []) : Translated :=
  .sentence (.mk [] start.lead? start.reasons move consequences)

/-- A sentence that is a claim; its consequences under its range, if `rangeOpens` (`Opening`). -/
def claimSentence (start : Start) (chainStx : Syntax) (rangeOpens := true) :
    TransM m Translated := do
  let (c, cs) ← chainOf chainStx (rangeOpens := rangeOpens)
  let head := (Arta.regroupChainShape (← Lean.getEnv) chainStx)[0][0]
  let frames := if head.getKind == `Arta.labelImplies then [Frame.conditionImplication] else []
  return .sentence (.mk frames start.lead? start.reasons (.claim c) cs)

/-- The start of `Let` and its lead (`letVerb`), or of a supposition's verb (`supposeVerb`): the
lead before it, if any. -/
def verbStart (verb : Syntax) : Start :=
  if verb.getKind == groupKind then startOf verb[0] else {}

/-- A choice's move: the witnesses, their property, and its obligation. -/
def chooseMove (witnesses property citationGroup justificationGroup : Syntax) :
    TransM m Move :=
  return .bind (← witnessBinders witnesses property)
    (some (← obligationOf citationGroup justificationGroup))

/-- What `, and the desired result holds for …` says the induction hypothesis gives. -/
def inductionClauseOf (stx : Syntax) : TransM m InductionClause := do
  let what := stx[0][8]
  if what.getKind == groupKind && what.getNumArgs == 5 then
    return .smallerValuesOf (← formula .value what[4] (point := .afterSupposition))
  return .value (← formula .value what (point := .afterSupposition))

/-- What an induction generalizes, `, for every y and z`. -/
def generalizedOf (stx : Syntax) : TransM m Binders := do
  if absent stx then return { names := [] }
  let binding := stx[0][3]
  let groups := Arta.Binders.groupsOf binding
  let ns := Arta.Binders.namesOf groups
  let names ← ns.toList.mapM (nameOf ·.raw)
  let further? ← (Arta.Binders.suchThat? binding).mapM (statement ·.raw)
  if groups.all (fun g => match g.domain with | .none => true | _ => false) then
    return { names, further? }
  let hasProperty := groups.any fun g => match g.domain with | .pred .. | .noun .. => true | _ => false
  let property? ← if hasProperty then implicit (.generalizedProperty binding) else pure none
  if groups.size == 1 then
    match groups[0]!.domain with
    | .type τ => return { names, types := .shared (← typeOf τ), further? }
    | .pred pred _ side =>
      return {
        names, bound? := some (← relationOf pred[0], ← value side), further?, property?,
        asType? := ← implicit (.choiceType side) }
    | .noun constant plural holes =>
      return {
        names, types := .noun constant plural (← holes.toList.mapM (value ·.raw)),
        property?, further? }
    | .none => return { names, further? }
  let types ← groups.toList.flatMapM fun g => g.names.toList.mapM fun x =>
    match g.domain with
    | .type τ => typeOf τ
    | _ => implicit (.generalizedType x.raw)
  return { names, types := .each types, property?, further? }

/-- What `To …,` aims at (`toAim`). -/
def aimOf (aimStx : Syntax) : TransM m ArtaSemantics.Aim := do
  let a := aimStx[0]
  let conditionOrGoal (p : Syntax) : TransM m ArtaSemantics.Aim := do
    if p.getKind == `Arta.conditionHolds then
      return .label (.condition (← letterOf p[0][1]))
    return .goal (← statement p)
  if a.getKind == groupKind && a[0].getKind == `Arta.showVerb then
    let what := a[1]
    match firstAtomText what with
    | "that" => return ← conditionOrGoal what[1]
    | "(" => return .label (← partOrFactLabel (if Labels.declared (← Lean.getEnv) what then what else what[1]))
    | _ => match Arta.PremiseNames.kindOf? (← Lean.getEnv) (Arta.atomsOf what) with
      | some .uniqueness => return .uniqueness
      | some .otherDirection => return .otherDirection
      | some .goal => return .goal (← implicit (.namedPremise what))
      | none => unread what "this is not a declared premise name"
  match firstAtomText a with
  | "complete" => if absent a[3] then return .nothing else conditionOrGoal a[3][1]
  | _ => return .nothing

/-- The fact an operation operates on: the equation above, or one named or written as a term. -/
def operandFact (ref : Syntax) : TransM m (Option ArtaSemantics.Cited) := do
  let r := ref[0]
  if r.getKind == `Arta.latestFact then return none
  return some (← citedOf r)

/-- The native implicit-reference rule selected by the words of an operation. -/
def operationSelection (stx : Syntax) : LatestSelection :=
  match Arta.operationSelectionOf stx with
  | .equations => .equations | .equation => .equation | .inequality => .inequality
  | .relation => .relation | .about name => .about name.eraseMacroScopes

/-- The declared operation's name is resolved from the source in its independently checked
context. Instantiation and replacement retain their reserved logical names. -/
def operationOf (op : Syntax) : TransM m Reason := do
  let op := Arta.operationForm op
  let selection := operationSelection op
  let factOf (ref : Syntax) : Option Syntax :=
    if ref[0].getKind == `Arta.latestFact then none else some ref[0]
  if let some call := Arta.operationCall? op then
    let name ← implicit (.operation op)
    let operands ← match call.operand? with
      | none => pure []
      | some operand =>
        -- Function operands and heterogeneous products need their native application context.
        -- The declaration name alone is not used to infer a formula's value.
        let expected := Expected.operationOperand op
        pure [← value operand expected]
    let sources ← if call.latestTwo then pure [none, none]
      else if call.references.isEmpty then pure [none]
      else call.references.toList.mapM operandFact
    return .derived name [] operands sources selection
  let taking := op.getKind == `Arta.operationTakeValue
  let replacements := if taking then #[(op[1], op[3])]
    else op[1].getSepArgs.map fun r => (r[0], r[2])
  let ref? := if taking then
      (if absent op[4] then none else some op[4][1]) else some op[3]
  let variables ← replacements.toList.mapM fun (name, _) => nameOf name
  let operands ← replacements.toList.mapM fun (name, term) =>
    value term (.boundBy (ref?.bind factOf) name)
  let sources ← match ref? with
    | none => pure [none]
    | some ref => do pure [← operandFact ref]
  return .derived (if taking then `instantiate else `replace) variables operands sources selection

/-- Whether a frame names the fact its sentence leaves: a label other than a part's. -/
def namesFact : Frame → Bool
  | .label (.part _) => false
  | .label _ => true
  | _ => false

/-- Sentences in turn, each label alone framing the sentence after it. A sentence read as several
(`Arta.splitSentence?`), a `Let` of several groups or a `Suppose` of several suppositions, on
its own or after a label or an aim that frames it, is its pieces, one core sentence each, in order,
as the validator walks them: the core binds one group and supposes one proposition a sentence. The
frames before such a sentence frame its first piece, as a part's label begins the part there. -/
def sentencesOf (read : Syntax → TransM m Translated) (ss : Array Syntax) : TransM m Text := do
  let mut out := #[]
  let mut pending : List Frame := []
  for s in ss.flatMap Arta.namedChoiceSentences do
    let pieces := Arta.sentencePieces s
    for piece in pieces do
      match ← read piece with
      | .frames fs => pending := pending ++ fs
      | .sentence (.mk fs lead? rs move cs) =>
        -- A label names the fact its whole sentence leaves, the last piece's, but frames the first.
        if pieces.size > 1 && (pending ++ fs).any namesFact then
          gap s "a label on a sentence the core reads as several: the label names the fact the \
            last piece leaves, but frames the first"
        out := out.push (.mk (pending ++ fs) lead? rs move cs)
        pending := []
  unless pending.isEmpty do
    gap (ss.back?.getD .missing) "a label frames the sentence after it, and no sentence follows it"
  return out.toList

/-- The block of sentences a form opens. When `TransScope.onBlock?` is set, records the block
without descending so a syntactic extractor can walk child sentences independently. -/
def blockOf (read : Syntax → TransM m Translated) (stx : Syntax) : TransM m Text := do
  if let some onBlock := (← ReaderT.read).onBlock? then
    onBlock stx
    return []
  sentencesOf read (blockSentences stx)

/-- A frame on what it takes: the frame first, then the sentence's own. -/
def framed (frames : List Frame) : Translated → Translated
  | .frames fs => .frames (frames ++ fs)
  | .sentence (.mk fs lead? rs move cs) => .sentence (.mk (frames ++ fs) lead? rs move cs)

/-- The block a replay names, by its label or number, and whether it is in parentheses. -/
def blockNameOf (b : Syntax) : Name × Bool :=
  let inner := b[0]
  if inner.getKind == groupKind then
    let n := inner[1]
    (if n.isIdent then identName n else .mkSimple ((n.isLit? scientificLitKind).getD ""), true)
  else (.mkSimple ((inner.isLit? scientificLitKind).getD ""), false)

/-! ## The forms' clauses -/

/-- A form's clause: its sentence's core reading, given how to read a sentence it contains. -/
abbrev Clause (m : Type → Type) := (Syntax → TransM m Translated) → Syntax → TransM m Translated

/-! ## Registered clauses

A library that adds a sentence form, a move or a reason reads it by a clause of its own, registered
by syntax kind, `@[core_clause kind]` (`RegisteredClause`) and `@[core_reason kind]`
(`RegisteredReason`), so that it edits no shared list.
The translator runs in its caller's monad, whatever that caller's slots are in; a registered clause
runs in `Prog`, which asks for what it needs as data, so that one type holds every registered
clause, and `interpretProg` answers it in the caller's monad. -/

/-- The slots a registered clause asks (`Prog`). -/
def askingSlots : Slots Prog where
  «elab» s := .ask s .pure
  implicit s := .askImplicit s .pure

/-- How a registered clause reads a sentence it contains: asked of the translator
(`Prog.readSentence`), under its binders and in its state. -/
def askRead (stx : Syntax) : TransM Prog Translated := do
  let scope ← read
  let (t, state) ← (monadLift (Prog.readSentence stx scope.under (← get) Prog.pure :
    Prog (Translated × State)) : TransM Prog (Translated × State))
  set state
  return t

/-- A registered form's clause: its sentence's core reading (`Clause`), in `Prog`. -/
abbrev RegisteredClause := Clause Prog

/-- A registered reason's clause: the reasons the core records for it. -/
abbrev RegisteredReason := Syntax → TransM Prog (List Reason)

/-- `@[core_clause kind]`: the core reading of a sentence form or a move of the syntax kind
`kind` (`RegisteredClause`). -/
initialize coreClauseAttribute : Lean.KeyedDeclsAttribute RegisteredClause ←
  unsafe Lean.KeyedDeclsAttribute.init {
    name := `core_clause
    descr := "the core reading of a ArtaReader sentence form or move of this syntax kind"
    valueTypeName := ``RegisteredClause
    evalKey := fun _ stx => Lean.Elab.syntaxNodeKindOfAttrParam `Arta stx
  }

/-- `@[core_reason kind]`: the reasons the core records for a reason of the syntax kind `kind`
(`RegisteredReason`). -/
initialize coreReasonAttribute : Lean.KeyedDeclsAttribute RegisteredReason ←
  unsafe Lean.KeyedDeclsAttribute.init {
    name := `core_reason
    descr := "the core reading of a ArtaReader reason of this syntax kind"
    valueTypeName := ``RegisteredReason
    evalKey := fun _ stx => Lean.Elab.syntaxNodeKindOfAttrParam `Arta stx
  }

instance {α : Type} : Inhabited (TransM m α) := ⟨throwThe Refusal default⟩

/-- Run `p`, a registered clause's translation, in the translator's monad: what it asks of its
slots asked of the translator's, the sentences it contains read by `readSentence`. -/
partial def interpretProg {α : Type} (readSentence : Syntax → TransM m Translated) :
    Prog α → TransM m α
  | .pure a => pure a
  | .refuse r => throwThe Refusal r
  | .ask s k => do interpretProg readSentence (k (← (← read).slots.«elab» s))
  | .askImplicit s k => do interpretProg readSentence (k (← (← read).slots.implicit s))
  | .readSentence stx under state k => do
    let saved ← get
    set state
    let t ← withReader (fun scope => { scope with under }) (readSentence stx)
    let after ← get
    set saved
    interpretProg readSentence (k (t, after))
  | .env k => do interpretProg readSentence (k (← Lean.getEnv))

/-- Run `x`, in `Prog`, in the translator's monad, from its binders and its state. -/
def runProg {α : Type} (readSentence : Syntax → TransM m Translated) (x : TransM Prog α) :
    TransM m α := do
  let scope ← read
  let (a, state) ← interpretProg readSentence
    ((x.run { slots := askingSlots, under := scope.under }).run (← get))
  set state
  return a

/-- A registered clause's reading of `stx` (`coreClauseAttribute`), in the translator's monad. -/
def runRegisteredClause (clause : RegisteredClause) (readSentence : Syntax → TransM m Translated)
    (stx : Syntax) : TransM m Translated :=
  runProg readSentence (clause askRead stx)

/-- `Let x, y ∈ S`, `Let x : S`: the same binding, whether the goal introduces a member with
its membership hypothesis or a term of the type `S`. `Let x = t` defines. `Let x : τ = t` and
`Let x : τ ∈ S`, split at the trailing relation as the elaborator splits them, define `x` and
bind it in `S` at the stated type. `Let x, y be such that p`: introductions followed by the
supposition `p`, never a choice; a written type or bound is checked by the introductions, and
`further?` records the independent supposition after all the named variables. A noun phrase,
`Let m and n be multiples of 3`, binds its names at the noun (`BinderTypes.noun`), with what the
phrase says of each, `hm`, or the type it gives them (`ImplicitSlot.nounProperty`, `nounType`), as
`Preamble.nounReading` reads it. The core binds one group of names a sentence: a `Let` of several
groups is read as that many sentences (`sentencesOf`), and read alone, as a quotation reads one
sentence, is a gap. -/
def letClause : Clause m := fun _ stx => do
  let start := verbStart stx[0][0]
  if let some (x, typed?, written) := Arta.letDefinition? stx then
    match typed? with
    | none => return moved start (.define (← nameOf x) none (← value written) none)
    | some (τ, _) =>
      return moved start (.define (← nameOf x) (some (← typeOf τ)) (← value written (.ofSlot τ)) none)
  let (citation, justification) := Arta.letObligation stx
  unless absent citation && absent justification do
    unread stx "`Let` with a justification or a citation, which the elaborator refuses: an \
      introduction has none"
  let binders := stx[1]
  let groups := Arta.Binders.groupsOf binders
  let some g := groups[0]? | gap stx "a `Let` that binds no name"
  if groups.size > 1 then
    gap stx "a `Let` of several groups read alone: the core binds one group of names a sentence, \
      and reads a `Let` of several in a text as that many sentences"
  let names ← g.names.toList.mapM (nameOf ·.raw)
  if let .noun constant plural holes := g.domain then
    let types := .noun constant plural (← holes.toList.mapM (value ·.raw))
    let further? ← (Arta.Binders.suchThat? binders).mapM fun p =>
      withUnder (names.map fun name => { name, domain := .goal }) (statement p)
    return moved start (.bind {
      names, types, further?, property? := ← implicit (.nounProperty names g.ref),
      asType? := ← implicit (.nounType g.ref) } none)
  -- The relation and side a group states, `∈ S` for `: S` as the elaborator reads it.
  let bound? : Option (Syntax × Syntax) := match g.domain, g.stated? with
    | .type _, some typed => some (Lean.mkAtomFrom typed[0] "∈", typed[1])
    | .pred pred _ _, _ => some (pred[0], pred[1])
    | _, _ => none
  match Arta.Binders.suchThat? binders with
  | some p =>
    match bound? with
    | none =>
      let p ← withUnder (names.map fun name => { name, domain := .goal }) (statement p)
      return moved start (.bind { names, property? := some p } none)
    | some (relation, side) =>
      let xs ← boundBinders names relation side (sideExpected := .fromReading (.letBound relation))
      let p ← withUnder (names.map fun name => { name, domain := .bound relation side })
        (statement p)
      return moved start (.bind { xs with further? := some p } none)
  | none =>
    match g.domain, g.stated? with
    | .type _, some typed =>
      if let some (τ, relation, rest) := trailingRelation? typed[1] then
        let xs ← boundBinders names relation rest (.shared (← typeOf τ))
          (sideExpected := .fromReading (.letBound relation))
        return moved start (.bind xs none)
      let relation := Lean.mkAtomFrom typed[0] "∈"
      return moved start (.bind (← boundBinders names relation typed[1]
        (sideExpected := .fromReading (.letBound relation))) none)
    | .pred pred _ _, _ =>
      return moved start (.bind (← boundBinders names pred[0] pred[1]
        (sideExpected := .fromReading (.letBound pred[0]))) none)
    | _, _ => return moved start (.bind { names } none)

/-- `Suppose p`; `Suppose p := j`, a case; `Suppose not`, with its contrary assumption
implicit; `Suppose p, and call this h`, the hypothesis named (`Supposition.named`); the induction
hypothesis's clause a frame. `Suppose` only supposes. A `Suppose` of several
suppositions is read as that many sentences (`sentencesOf`), the last with the clause, citation and
justification; read alone, it is a gap. -/
def supposeClause : Clause m := fun _ stx => do
  let start := verbStart stx[0][0]
  if (Arta.splitSuppositions stx).isSome then
    gap stx "a `Suppose` of several suppositions read alone: the core supposes one proposition a \
      sentence, and reads a `Suppose` of several in a text as that many sentences"
  let p := Arta.supposedFormulaOf stx
  let naming := Arta.supposedNamingOf stx
  let name? := if absent naming then none else
    let named := naming[0][4]
    if named.getKind == ``Arta.hypothesisPhrase then
      some (Numbering.phraseIdentifier (Arta.phraseWordsOf named))
    else some (identName named)
  let frames ← if absent stx[3] then pure [] else
    pure [Frame.inductionHypothesis (← inductionClauseOf stx[3])]
  let ob? ← obligationOf? stx[4] stx[5]
  let sentence (move : Move) : Translated :=
    .sentence (.mk frames start.lead? start.reasons move [])
  if p.isIdent && p.getId == `not then
    if name?.isSome then unread naming "`Suppose not, and call this h`, which the elaborator refuses"
    if ob?.isSome then gap stx[5] "`Suppose not` with a justification: the core's supposition by \
      contradiction has none"
    return sentence (.suppose (← implicit (.negatedGoal stx)) .byContradiction)
  let q ← statement p
  match ob?, name? with
  | some ob, name? => return sentence (.suppose q (.case ob name?))
  | none, some h => return sentence (.suppose q (.named h))
  | none, none => return sentence (.suppose q .plain)

/-- `Suppose for a contradiction that p`. -/
def supposeContradictionClause : Clause m := fun _ stx => do
  return moved (verbStart stx[0][0]) (.suppose (← statement stx[6]) .byContradiction)

/-- `Without loss of generality, suppose p := j`. -/
def wlogClause : Clause m := fun _ stx => do
  return moved {} (.suppose (← statement stx[2]) (.withoutLoss (← obligationOf stx[3] stx[4])))

/-- `We use strong induction on n, for every y`: along `<`. -/
def strongInductionClause : Clause m := fun _ stx => do
  let measure := stx[5]
  let (name?, value) ← if measure.getKind == ``«term_=_» && measure[0].isIdent then
      pure (some (← nameOf measure[0]), measure[2])
    else pure (none, measure)
  return moved {} (.split (.induction (← formula .inducted value) (.along .natLt name?)
    (← generalizedOf stx[6])))

/-- `We use induction on x using P, for every y`, and `on x, y and z using P`, the further values
the principle takes. -/
def inductionClause : Clause m := fun _ stx => do
  let further := Arta.furtherTargetsOf stx
  let principle ← if absent stx[6] then do
      if let some t := further[0]? then gap t "a type's own induction is on one value"
      pure .structural
    else pure (.named (← citedOf stx[6][1]) (← further.toList.mapM fun t => value t))
  return moved {} (.split (.induction (← value stx[4]) principle (← generalizedOf stx[7])))

/-- `We use [strong] induction on the size of x`: strong induction on its size; `the size n of
x` names it, as `on n = sizeOf x` does. -/
def sizeInductionClause : Clause m := fun _ stx => do
  let name? ← (Arta.sizeName? stx).mapM nameOf
  return moved {} (.split (.induction (← implicit (.sizeOf stx[9])) (.along .natLt name?)
    (← generalizedOf stx[10])))

/-- `We consider the cases of x using P`. -/
def casesOf (stx : Syntax) : TransM m Split := do
  let principle? ← if absent stx[6] then pure none else pure (some (← citedOf stx[6][1]))
  return .cases (← value stx[5]) principle?

/-- `We consider the cases p, q, and r := j`: the cases listed, in order; or, with no reason, `the
cases p and ¬ p`, the excluded middle's. -/
def casesListed (stx : Syntax) : TransM m Split := do
  if let some (p, q) := Arta.unjustifiedPair? stx then
    return .excludedMiddle (← statement p) (← statement q)
  let cases ← (groupedList stx[4] stx[5].getArgs).items.toList.mapM statement
  return .listed cases (← obligationOf stx[6] stx[7])

/-- `casesOf` as a sentence. -/
def casesClause : Clause m := fun _ stx => return moved {} (.split (← casesOf stx))

/-- `casesListed` as a sentence. -/
def enumeratedCasesClause : Clause m := fun _ stx => return moved {} (.split (← casesListed stx))

/-- `We consider how h was derived`: the cases of `h`. -/
def inversionClause : Clause m := fun _ stx => do
  return moved {} (.split (.cases (← value stx[3]) none))

/-- `We prove the following simultaneously, by induction on h:` and its claims: the name `h`, of a
variable in scope, or the judgments whose derivations the claims concern. -/
def simultaneousClause : Clause m := fun _ stx => do
  let claims ← stx[11].getArgs.toList.mapM fun c => do
    let some l := (match c[1].getId.toString.toList with | [l] => some l | _ => none)
      | gap c "a claim's label is a letter"
    return (l, ← statement c[3])
  let inducted ← match Arta.simultaneousSubjectOf stx with
    | .value x => pure (Inducted.named (← nameOf x))
    | .derivations judgments => pure (.derivations (← judgments.toList.mapM (formula .judgment)))
    | .principle targets principle =>
      let some first := targets[0]? | gap stx[9] "a simultaneous induction is on no value"
      pure (.principle (← value first) (← (targets.extract 1 targets.size).toList.mapM
        fun t => value t) (← citedOf principle))
  return moved {} (.split (.simultaneous inducted claims))

/-- `We consider how f x was computed`: the cases of its computation. -/
def computationClause : Clause m := fun _ stx => do
  return moved {} (.split (.computed (← value stx[3])))

/-- `Unfolding f and g in h and the goal, we consider the cases of e using P`, or `the cases p and
¬ p`: the unfolding its reason. -/
def unfoldingCasesClause : Clause m := fun _ stx => do
  let names ← (groupedList stx[1] stx[2].getArgs).items.toList.mapM fun n =>
    implicit (.cited n[0])
  let places? ← if absent stx[3] then pure none else do
    let ps := groupedList stx[3][1] stx[3][2].getArgs
    pure (some (← ps.items.toList.mapM fun p => do
      let p := p[0]
      if p.getKind == groupKind then return none
      if p.isIdent then return some (← implicit (.cited p))
      gap p "an unfolding is made in a hypothesis named, or the goal"))
  let analysis := Arta.unfoldedCases stx
  let cases ← if analysis.isOfKind ``Arta.enumeratedCases then casesListed analysis
    else casesOf analysis
  return moved { reasons := [.unfolding names places?] } (.split cases)

/-- `Case (h) p, where (hx) q and r`, then its block: the pattern as the slot resolves it. -/
def caseClause : Clause m := fun read stx => do
  -- The supposition named after the patterns, `, and call this h`.
  let named (group : Syntax) : Option Label :=
    if absent group then none else some (.fact (Arta.namingName group[0]))
  let label? := if absent stx[1] then named stx[2][2] else some (plainLabel stx[1][0][1])
  let pattern ← implicit (.pattern (Arta.casePatternsNode stx))
  let stated ← (Arta.statedPremiseItems stx[3]).toList.flatMapM fun item =>
    (Arta.casePremiseParts item).toList.mapM fun (p, name?) => do
      return (name?.map Label.fact, ← formula .type p .sort (point := .caseBranch))
  let body ← blockOf read stx[4]
  -- A stated motive's cases, as the walk resolved them: its start, the value the text writes, and
  -- the value after `j`.
  let case ← match pattern with
    | .constructor c fields =>
      if c == `Arta.Rule.statedMotive.start then
        pure (Split.motiveCase (.start (← value (Arta.casePattern stx))) body)
      else if c == `Arta.Rule.statedMotive.next then
        match fields with
        | j :: _ => pure (Split.motiveCase (.next j) body)
        | [] => gap stx "the stated motive's general case names the value before it"
      else pure (Split.case (some c) fields label? stated body)
    | .premise q => pure (Split.case none [] label? ((none, q) :: stated) body)
  return moved {} (.split case)

/-- `Proof of the base case`, then its block: the case of the induction its part name names, as the
walk resolved it, the constructor and its fields' names, as `Case` writes them. -/
def caseHeadingClause : Clause m := fun read stx => do
  let pattern ← implicit (.pattern stx[2])
  let body ← blockOf read stx[3]
  match pattern with
  | .constructor c fields => return moved {} (.split (Split.case (some c) fields none [] body))
  | .premise _ => gap stx "a part heading names an induction's case, not a disjunct"

/-- `We use induction on k, proving P for k = a, …, b`: the variable, the statement at it, under
one binder for it, the start, and the last value. -/
def statedMotiveClause : Clause m := fun _ stx => do
  let (kStx, stated, start, last) := Arta.statedMotiveParts stx
  let k ← nameOf kStx
  let state ← withUnder [{ name := k, domain := .step }] (statement stated)
  return moved {} (.split (.statedMotive k state (← value start) (← value last)))

/-- `The desired result follows from X and Y := j`: close the actual goal, without copying an
implicit formula from one branch into another. -/
def desiredFollowsClause : Clause m := fun _ stx => do
  let reasons ← if absent stx[4] then pure [] else
    pure [Reason.cited (← citedList { items := (Arta.citedListParts stx[4][1][0]).1 })]
  let d := match ← justificationOf? stx[5] with
    | some j => Discharge.term j
    | none => .draft
  return moved { reasons } (.close .desired (some (.mk [] d)))

/-- `In each case, S`, `In each remaining case, S`, `In the cases p and q, S`: the scope, a
frame. -/
def eachCaseClause : Clause m := fun read stx => do
  let sel := stx[1][0]
  let selector ← if sel.getKind == `Arta.eachCaseSelector then
      pure (CaseSelector.each (!absent sel[1]))
    else do
      let written := if sel.getKind == `Arta.namedCaseSelector then [sel[2]]
        else (namedCasesList sel).items.toList
      let patterns ← written.mapM (fun p => implicit (.pattern p))
      match patterns with
      | .constructor c names :: rest =>
        let rest ← rest.mapM fun p => match p with
          | .constructor c names => pure (c, names)
          | .premise _ => gap sel "a case group mixes constructors and propositions"
        pure (.constructors (c, names) rest)
      | _ =>
        pure (.named (← patterns.mapM fun p => match p with
          | .premise p => pure p
          | .constructor .. => gap sel "a case group mixes propositions and constructors"))
  let inner := stx[3]
  -- A block after the comma is read as one sentence, the block.
  if inner.getKind == ``Lean.Parser.Tactic.tacticSeqIndentGt ||
      inner.getKind == ``Lean.Parser.Tactic.tacticSeq then
    return framed [.scope selector] (moved {} (.block (← blockOf read inner)))
  return framed [.scope selector] (← read inner)

/-- `(2.29) S`: the display's number, a frame; a later citation of `2.29` names its fact. -/
def numberedDisplayClause : Clause m := fun read stx => do
  let number := (stx[1].isLit? scientificLitKind).getD ""
  let inner ← read stx[3]
  modify fun s => { s with displays := s.displays.push number }
  return framed [.label (.display number)] inner

/-- `Suppose (a) holds, so p`: the condition supposed, implicit; `, so p` its consequence. -/
def supposeConditionClause : Clause m := fun _ stx => do
  let l := stx[0][0]
  let start : Start := if l.getKind == `Arta.supposeVerb then verbStart l[0] else
    -- `First suppose`, `Finally, suppose`: the words before the verb a lead.
    let words := l.getArgs.pop.flatMap atomsOf |>.filter (atomText · != ",")
    { lead? := some (" ".intercalate (words.toList.map atomText) |>.capitalize) }
  let c ← letterOf stx[2][1]
  let move := Move.suppose (← implicit (.condition c stx)) (.condition (.condition c))
  if absent stx[4] then return moved start move
  -- Walked under no opening (`Validate.walkClaim`, `.restatement`).
  let (chain, cs) ← chainOf stx[4][1] (rangeOpens := false)
  return moved start move (.mk [] chain :: cs)

/-- `This completes the proof that (a) implies (b)`. -/
def completesImplicationClause : Clause m := fun _ stx => do
  return moved {} (.close (.completing (← implicationOf stx[5])) none)

/-- `We have shown that (a) ⇒ (b) ⇒ (a), completing the proof`: the labels, and how it ends. -/
def implicationsShownClause : Clause m := fun _ stx => do
  let labels ← (groupedList stx[4] stx[5].getArgs).items.toList.mapM fun l =>
    return Label.condition (← letterOf l[1])
  let ending? ← if absent stx[6] then pure none else do
    let what := stx[6][1]
    if firstAtomText what == "completing" then pure (some ShownEnding.completing)
    else pure (some (.shows (← labelStatement what[3]).1))
  return moved {} (.shown labels ending?)

/-- `First suppose p`. -/
def firstSupposeClause : Clause m := fun _ stx => do
  return moved {} (.suppose (← statement stx[2]) (.direction true))

/-- `Conversely, suppose q`. -/
def converselySupposeClause : Clause m := fun _ stx => do
  return moved {} (.suppose (← statement stx[3]) (.direction false))

/-- `Take t, u := j`. -/
def takeClause : Clause m := fun _ stx => do
  let witnesses := (groupedList stx[1] stx[2].getArgs).items.toList
  let ts ← (witnesses.zip (List.range witnesses.length)).mapM fun (t, i) =>
    value t (.fromReading (.witness i))
  let ob? := (← justificationOf? stx[3]).map fun j => Obligation.mk [] (.term j)
  return moved {} (.witness ts ob?)

/-- `Define x = t`, `Define x : τ = t`. -/
def defineClause : Clause m := fun _ stx => do
  let x ← nameOf stx[1]
  let what := stx[2]
  if atomText what[0] == "=" then return moved {} (.define x none (← value what[1]) none)
  -- Split at the trailing relation, as the elaborator splits it; it accepts nothing else.
  let some (τ, relation, t) := trailingRelation? what[1]
    | unread what[1] "`Define` names a term: `Define x = t` or `Define x : τ = t`"
  unless atomText relation == "=" do
    unread what[1] "`Define` names a term: `Define x = t` or `Define x : τ = t`"
  return moved {} (.define x (some (← typeOf τ)) (← value t (.ofSlot τ)) none)

/-- `We need to show that p`: it suffices by definition, nothing written. -/
def weShowClause : Clause m := fun _ stx => do
  return moved {} (.suffices (← statement stx[5]) (.mk [.word .definition] .implied) false)

/-- `It remains to show that p`. -/
def remainsClause : Clause m := fun _ stx => do
  return moved {} (.suffices (← statement stx[5]) (.mk [] .implied) true)

/-- `This completes the proof`. -/
def completesClause : Clause m := fun _ _ => do
  return moved {} (.close (.completing .proof) none)

/-- `We claim that p`, then its block: the claim, discharged by the block. -/
def weClaimClause : Clause m := fun read stx => do
  let p ← statement stx[3]
  let body ← blockOf read stx[5]
  return moved {} (.claim (.mk { names := [] } [.mk none p none (.mk [] (.block body))] none []))

/-- `It suffices to show that p using X := j`. -/
def sufficesClause : Clause m := fun _ stx => do
  return moved {} (.suffices (← statement stx[5]) (← obligationOf stx[6] stx[7]) false)

/-- `Substituting e for x and f for y := j`; with no justification, none, as the source writes
it, the equation the latest hypothesis that states it. -/
def substitutionClause : Clause m := fun _ stx => do
  -- Each pair as the elaborator reads it (`Arta.substitutionPairs`): what is replaced is a
  -- term, the application of its first word to the others, not the words' list.
  let pairs ← (Arta.substitutionPairs stx).toList.mapM fun (replacement, replaced) =>
    return (← value replacement (.typeOf replaced), ← value replaced)
  return moved {} (.substitute pairs (← obligationOf? mkNullNode stx[5]))

/-- `Choose x, y such that p := j`, `Choose (x : α) (y : β) such that p`. -/
def chooseClause : Clause m := fun _ stx => do
  return moved {} (← chooseMove stx[1] stx[4] stx[6] stx[7])
    (← consequencesOf stx[8].getArgs.toList none)

/-- `There exist x such that p := j`: a choice. -/
def existClause : Clause m := fun _ stx => do
  return moved {} (← chooseMove stx[1] stx[4] stx[6] stx[7])
    (← consequencesOf stx[8].getArgs.toList none)

/-- `(a) S`, `(hlen) S`: a part's label or a fact's, a frame; `(a)` alone frames the sentence
after it. -/
def partClause : Clause m := fun read stx => do
  let frame := Frame.label (← partOrFactLabel stx[1])
  if absent stx[3] then return .frames [frame]
  return framed [frame] (← read stx[3][0])

/-- `(closed under addition) S`: the part a declared label of several words begins, by its item's
letter, a frame. -/
def wordPartClause : Clause m := fun read stx => do
  return framed [Frame.label (.part (← letterOf stx[0]))] (← read stx[1])

/-- The heading's declared parts use the same goal-aim certificate as `To prove …`. -/
def proofPartClause : Clause m := fun _ stx => do
  return .frames [.aim (.goal (← implicit (.namedPremise stx[0])))]

/-- `To prove that p, S`: the aim, a frame. -/
def toClause : Clause m := fun read stx => do
  let a ← aimOf stx[1]
  return framed [.aim a] (← read stx[3])

/-- `Remark: S`: an aside, a frame. -/
def remarkClause : Clause m := fun read stx => do
  return framed [.aside] (← read stx[2])

/-- `This contradicts X`, retaining the named opponents for replay. -/
def contradictsClause : Clause m := fun _ stx => do
  let written := (ending.contradictedList stx[2]).1
  let xs ← citedList written
  return moved {} (.close
    (.contradiction xs (.mk [] (.citedContradiction (← citedList written)))) none)

/-- `This is a contradiction`: a contradiction the source leaves to ArtaReader, with nothing cited. -/
def isContradictionClause : Clause m := fun _ _ => do
  return moved {} (.close (.contradiction [] (.mk [] .inspection)) none)

/-- `If p, then q`, `If u, w ∈ V, then q`, `If x : τ such that p, then q`: the claim under the
binding, and its consequences under it as well. -/
def ifClause : Clause m := fun _ stx => do
  let binding ← asRead (Arta.ifBindingOf stx)
  let (binders, specs) ← bindingBinders binding
  let (.mk under links ending? nested, cs) ← chainOf stx[4] specs (some { binders, specs, binding })
  unless under == { names := [] } do
    gap stx[4] "`If p, then` a claim under `∀`: the core's claim holds under one binding"
  return moved {} (.claim (.mk binders links ending? nested)) cs

/-- `Similarly, q`, `Likewise with g for f, q`, `As in (A), q`, `By symmetry, q`, `By the argument
for 6.3, q`: the replay, the substitution stated, the claim, its ending. -/
def similarlyClause : Clause m := fun _ stx => do
  let l := stx[0][0]
  let lead : Replay := if l.getKind != groupKind then .similarly
    else match atomText l[0] with
      | "As" | "as" => let (b, p) := blockNameOf l[2]; .asIn b p
      | _ =>
        let what := l[1]
        if what.isAtom || atomText what == "symmetry" then .symmetry
        else let (b, p) := blockNameOf what[3]; .argumentFor b p
  let s := stx[1]
  let stated ← if s.getKind == `Arta.substitutionClause then do
      let images ← (sepList s[1]).items.toList.mapM value
      let replaced ← (s[3].getArgs.toList.map (·[0])).mapM nameOf
      unless images.length == replaced.length do
        gap s "a substitution with as many images as names replaced: the core pairs them"
      pure (images.zip replaced)
    else pure []
  let claim ← statement stx[2]
  let ending? ← if absent stx[3] then pure none else pure (some (← endingOf stx[3][0]))
  unless absent stx[4] do gap stx[4] "a replay takes no justification"
  return moved {} (.similarly lead stated claim ending?)

/-- `Applying f to both sides of the equation above, we get q`: the operation its reason. -/
def operationClause : Clause m := fun _ stx => do
  claimSentence { reasons := [← operationOf stx[0]] } stx[2] (rangeOpens := false)

/-- A unique specification shares its binder reading with a definition under a heading. -/
def definePropertiesClause : Clause m := fun _ stx => do
  let (x, _, _, _) := Arta.propertyDefinitionParts (← Lean.getEnv) stx
  return moved {} (.defineUnique x.getId (← implicit (.uniqueType stx))
    (← implicit (.uniquePredicate stx)) (← obligationOf stx[4] stx[5]))

/-- A visible unique-existence construction precedes the binding of its defined object. -/
def definePropertiesBlockClause : Clause m := fun read stx => do
  let (x, _, _, _) := Arta.propertyDefinitionParts (← Lean.getEnv) stx
  return moved {} (.defineUnique x.getId (← implicit (.uniqueType stx))
    (← implicit (.uniquePredicate stx)) (.mk [] (.block (← blockOf read stx[4]))))

/-- A pointwise choice retains its prefix and its written pointwise obligation. -/
def eachClause : Clause m := fun _ stx => do
  if stx.getKind == ``Arta.eachDefine || stx.getKind == ``Arta.defineApplied then
    let parts := Arta.appliedParts stx
    let x ← nameOf parts.function
    let spec ← withUnder [{ name := x, domain := .eachDefinition stx }] (statement parts.value)
    return moved {} (.defineBy x (← implicit (.eachDefinitionType stx)) spec (.mk [] .implied))
  let (groups, such?) := Arta.eachBinders stx[0]
  unless groups.size == 1 && groups[0]!.names.size == 1 && such?.isNone do
    gap stx[0] "a pointwise choice binds one index over a type"
  let group := groups[0]!
  let k ← nameOf group.names[0]!.raw
  let indexTypes : BinderTypes ← match group.domain with
    | .none => pure BinderTypes.none
    | .type τ => do
      let type ← typeOf τ.raw
      pure (.shared type)
    | _ => gap group.ref "a pointwise choice binds one index over a type"
  let x ← nameOf stx[2]
  let under := [{ name := x, domain := .eachFunction stx },
    { name := k, domain := .eachIndex stx }]
  let p ← withUnder under (statement stx[7])
  let (types, bound?) : BinderTypes × Option (Relation × ArtaSemantics.Term) ←
    match stx[4].getOptional? with
    | none => pure (BinderTypes.none, none)
    | some d => do
      if firstAtomText d[0] == ":" then
        let type ← withUnder [{ name := k, domain := .eachIndex stx }] (typeOf d[1])
        pure (.shared type, none)
      else
        let side ← withUnder [{ name := k, domain := .eachIndex stx }] (value d[1])
        pure (.none, some (Relation.mem, side))
  return moved {} (.bindEach { names := [k], types := indexTypes }
    { names := [x], types, bound?, property? := some p }
    (← implicit (.eachPointwise stx)) (← obligationOf stx[8] stx[9]))

/-- `Define x : τ by x v = e := j`, its obligation nothing where nothing is written. -/
def defineByClause : Clause m := fun _ stx => do
  let x ← nameOf stx[1]
  let spec ← withUnder [{ name := x, domain := .type stx[3] }] (statement stx[5])
  return moved {} (.defineBy x (← typeOf stx[3]) spec
    ((← obligationOf? stx[6] stx[7]).getD (.mk [] .implied)))

/-- A general sentence's lead, as the core records it: its phrase without its optional words
(`Arta.phraseSpelling`), `Note [that]` as `Note`. -/
def leadOf (lead : Syntax) : Option String :=
  (Arta.sentenceWordOf? lead.getKind).map (Arta.phraseSpelling ·.2)

/-- The reasons the core records for one reason of a general sentence: a reason word's word;
what `By X` and a subject cite, or `By definition`'s and `By assumption`'s word; `Because p`, the
fact `p`; any other kind's by its registered clause (`@[core_reason]`). -/
def reasonsOf (read : Syntax → TransM m Translated) (reason : Syntax) :
    TransM m (List Reason) := do
  let kind := reason.getKind
  if let some (word, _) := Arta.sentenceWordOf? kind then
    return [.word (coreWord word)]
  -- `By X` and a subject cite one list (G6), whose words, `definition`, `this` and the rest
  -- (`Arta.citedWord?`), are words.
  if kind == ``Arta.byCited || kind == ``Arta.subjectReason then
    let list := if kind == ``Arta.byCited then reason[1] else reason[0]
    let items := (Arta.citedListParts list).1
    if items.size == 1 then
      match Arta.citedWord? items[0]! with
      | some word => return [.word (coreWord word)]
      | none => return [.cited (← citedList { items })]
    -- Several items give their reasons in order (`Arta.citedRuns`): each word its own, each
    -- run of results between them one citation. `this` among results is the fact named `this`,
    -- the latest (arta-semantics' `Denotes.latestFact`), cited by its name as a result is:
    -- `By this and hb`.
    return ← (Arta.citedRuns items).toList.mapM fun
      | .word _ word => return Reason.word (coreWord word)
      | .results indices => return Reason.cited (← citedList { items := indices.map (items[·]!) })
  if kind == ``Arta.becauseReason then return [.fact (← statement reason[1])]
  match coreReasonAttribute.getValues (← Lean.getEnv) kind with
  | clause :: _ => runProg read (clause reason)
  | [] => unread reason s!"no clause of the translator reads the reason {kind}"

def declaredOperationReason : RegisteredReason := fun ref =>
  return [← operationOf ref[0]]

initialize coreReasonAttribute.addBuiltin ``Arta.operationReason ``declaredOperationReason declaredOperationReason

/-- The general sentence (`Arta.generalSentence`): its lead and its reasons begin the core
sentence, then its move: the claim (`claimSentence`, its range not opening its consequences after
`Because p`, as a reasoned claim's never did), or the sentence form read as a move, its own lead
and reasons after the sentence's. -/
def generalClause : Clause m := fun read stx => do
  let parts := Arta.generalParts stx
  let move := parts.move
  if move.getKind == ``Arta.sufficesSentence && absent move[7] && absent move[6] then
    if let some reason := Arta.singleByReason? parts.reasons then
      match Arta.keywordOf reason with
      | some "definition" =>
        return moved { lead? := parts.lead?.bind leadOf }
          (.suffices (← statement move[5]) (.mk [.word .definition] .implied) false)
      | some "extensionality" =>
        return moved { lead? := parts.lead?.bind leadOf, reasons := [.extensionality] }
          (.suffices (← statement move[5]) (.mk [] .implied) false)
      | _ => pure ()
  let reasons ← parts.reasons.toList.foldlM (init := []) fun rs r =>
    return rs ++ (← reasonsOf read r)
  let start : Start := { lead? := parts.lead?.bind leadOf, reasons }
  if move.getKind == ``Arta.claimMove then
    let known := parts.reasons.any fun r =>
      r.getKind == ``Arta.becauseReason || r.getKind == ``Arta.operationReason
    return ← claimSentence start move[0] (rangeOpens := !known)
  match ← read move with
  | .sentence (.mk frames lead rs mv cs) =>
    -- A lead of both, `Conversely, now suppose q`, is one lead of both words (`joinLeads`).
    let lead := match start.lead?, lead with
      | some outer, some inner => some (joinLeads outer inner)
      | outer, inner => outer <|> inner
    return .sentence (.mk frames lead (start.reasons ++ rs) mv cs)
  | .frames _ => unread move "a label alone is not a move"

/-- The clauses of the other sentence forms, by syntax kind. -/
def formClauses : List (Name × Clause m) := [
  (``Arta.suppositionProduction, fun read stx => read stx[0]),
  (``Arta.reductionProduction, fun read stx => read stx[0]),
  (``Arta.inductionProduction, fun read stx => read stx[0]),
  (``Arta.caseSplitProduction, fun read stx => read stx[0]),
  (``Arta.endingProduction, fun read stx => read stx[0]),
  (``Arta.generalSentence, generalClause),
  (``Arta.letSentence, letClause),
  (``Arta.supposeSentence, supposeClause),
  (``Arta.supposeContradiction, supposeContradictionClause),
  (``Arta.wlogSentence, wlogClause),
  (``Arta.strongInductionSentence, strongInductionClause),
  (``Arta.inductionSentence, inductionClause),
  (``Arta.sizeInductionSentence, sizeInductionClause),
  (``Arta.casesSentence, casesClause),
  (``Arta.enumeratedCases, enumeratedCasesClause),
  (``Arta.inversionSentence, inversionClause),
  (``Arta.computationSentence, computationClause),
  (``Arta.simultaneousInduction, simultaneousClause),
  (``Arta.unfoldingCasesSentence, unfoldingCasesClause),
  (``Arta.caseSentence, caseClause),
  (``Arta.caseHeading, caseHeadingClause),
  (``Arta.statedMotive, statedMotiveClause),
  (``Arta.desiredFollows, desiredFollowsClause),
  (``Arta.eachCaseSentence, eachCaseClause),
  (``Arta.numberedDisplay, numberedDisplayClause),
  (``Arta.supposeCondition, supposeConditionClause),
  (``Arta.completesImplication, completesImplicationClause),
  (``Arta.implicationsShown, implicationsShownClause),
  (``Arta.firstSuppose, firstSupposeClause),
  (``Arta.converselySuppose, converselySupposeClause),
  (``Arta.takeSentence, takeClause),
  (``Arta.defineSentence, fun read stx => read (Arta.definitionMode stx)),
  (``Arta.defineTermSentence, defineClause),
  (``Arta.weShow, weShowClause),
  (``Arta.remainsSentence, remainsClause),
  (``Arta.completesSentence, completesClause),
  (``Arta.weClaim, weClaimClause),
  (``Arta.sufficesSentence, sufficesClause),
  (``Arta.substitutionSentence, substitutionClause),
  (``Arta.chooseSentence, chooseClause),
  (``Arta.choiceMove, chooseClause),
  (``Arta.existSentence, existClause),
  (``Arta.partSentence, partClause),
  (``Arta.wordPartSentence, wordPartClause),
  (`Arta.proofPartAim, proofPartClause),
  (``Arta.toSentence, toClause),
  (``Arta.remarkSentence, remarkClause),
  (``Arta.contradictsSentence, contradictsClause),
  (``Arta.isContradiction, isContradictionClause),
  (``Arta.ifSentence, ifClause),
  (``Arta.ifBinding, ifClause),
  (``Arta.similarlySentence, similarlyClause),
  (``Arta.operationSentence, operationClause),
  (``Arta.definePropertiesSentence, definePropertiesClause),
  (``Arta.definePropertiesBlock, definePropertiesBlockClause),
  (``Arta.defineBySentence, defineByClause),
  (``Arta.defineByMove, defineByClause),
  (``Arta.eachDefine, eachClause),
  (``Arta.defineApplied, eachClause),
  (``Arta.eachChoose, eachClause)
]

/-- Every clause, by syntax kind. -/
def clauses : List (Name × Clause m) := formClauses

/-- The forms the translator has a clause for. -/
def clauseKinds : List Name := (clauses (m := ExceptT Refusal Lean.CoreM)).map (·.1)

/-- A sentence's core reading, by its form's clause; `read` reads a sentence it contains. -/
def translateWith (read : Syntax → TransM m Translated) (stx : Syntax) :
    TransM m Translated := do
  -- `S, and call this h`: `S`, its fact named, as `(h) S` frames it.
  if let some (clause, stripped) := Arta.namedSentence? stx then
    return framed [.label (.fact (Arta.namingName clause))] (← read stripped)
  let kind := stx.getKind
  match clauses.find? (·.1 == kind) with
  | some (_, clause) => clause read stx
  | none =>
    if let clause :: _ := coreClauseAttribute.getValues (← Lean.getEnv) kind then
      return ← runRegisteredClause clause read stx
    if kind == choiceKind then unread stx "two forms read this sentence alike"
    else if kind == ``Arta.unreadSentence then unread stx "this sentence does not parse"
    else unread stx s!"no clause of the translator reads the form {kind}"

/-- A sentence's core reading, the sentences it contains read alike. -/
partial def translate (stx : Syntax) : TransM m Translated :=
  translateWith translate stx

/-- The sentence `stx` reads, with nothing numbered before it: one clause per form, each formula
and implicit item asked of `slots`. A label alone, which frames the next sentence, is refused. -/
def sentence (stx : Syntax) (slots : Slots m) : m Sentence := do
  match ← ((translate stx).run { slots }).run' {} with
  | .sentence s => return s
  | .frames _ => throwThe Refusal { kind := .unread, ref := stx, why := "a label alone frames the \
      sentence after it, which is read with it" }

/-- Read a proof once, retaining its resolved explicit definition citations. These names request
equation metadata; identifiers appearing only in formulas do not. -/
def textWithDefinitions (sentences : Array Syntax) (slots : Slots m) :
    m (Text × List Name) := do
  let (text, state) ← ((sentencesOf translate sentences).run { slots }).run {}
  return (text, state.definitionCitations.reverse)

/-- A whole proof's core text, from its sentences, blocks and cases' bodies included: each label
alone framing the sentence after it, each display numbered for the citations after it. -/
def text (sentences : Array Syntax) (slots : Slots m) : m Text := do
  return (← textWithDefinitions sentences slots).1

end Arta.Certify.Core
