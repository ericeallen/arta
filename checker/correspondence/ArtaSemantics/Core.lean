import ArtaSemantics.Shared

/-!
# The core language

ArtaReader's sentences, factored: most sentences
are a reason, a move, an ending, and consequences, each dimension with one meaning wherever it
occurs. the rules  and 12 are built in: `By X, φ` is the obligation φ whose
proof uses each `X`; `Thus`, `Hence`, and `So` assert the same before every move with an
obligation; every cited result must be used. The bespoke moves, inductions, cases, and
stated motives, which open several continuations, are `Split`.

A text's formulas are already elaborated: they are terms of the model (`Term`). Its names are
the names it writes, which the correspondence relation requires to denote. Parsing ArtaReader's
surface into this language is the elaborator's job, outside the proof.
-/

namespace ArtaSemantics

/-- What a claim word asserts of the proof of the step it begins
(ArtaReader's `Arta.Word`). -/
inductive Word where
  /-- Nothing: `Note`, `Then`, `Also`. -/
  | note
  /-- The proof uses a fact of the argument so far: `Thus`, `Hence`, `So`. -/
  | consequence
  /-- The proof uses the latest fact, or the latest equation if `equation`: `This implies`, `The
  equation above implies`. -/
  | latest (equation : Bool)
  /-- The step is evident: `Clearly`. -/
  | clearly
  /-- The claim is known: a hypothesis, or a cited result: `Recall`. -/
  | recall
  /-- The claim is the latest fact, definitions unfolded: `That is`. -/
  | restatement
  /-- The claim holds by unfolding definitions: `By definition`. -/
  | definition
  /-- The proof uses the induction hypothesis. -/
  | induction
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- A relation of a chain's link. A chain may continue by any relation a notation in scope writes
between two terms (`Arta.isRelationIn`), as Lean's `calc` does: those not named here are
`other`, by the symbol the text writes, `∣` or `⊇`. The link's statement is its proposition; the
relation is how the text reads. -/
inductive Relation where
  | eq | le | lt | ge | gt | ne | subset | ssubset | mem | iff
  | other (spelling : String)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Something a reason names, which must denote, and be used. -/
inductive Cited where
  /-- A result or a hypothesis, by name: `3.21`, `substU_comp`, `h`. -/
  | result (name : Lean.Name)
  /-- The definitions of values the proof introduced: `the definition of S`. -/
  | definitionOf (names : List Lean.Name)
  /-- The induction hypotheses of a case: the one for a field, or all of them, as `the induction
  hypothesis` (the only one) and `the induction hypotheses` cite them. -/
  | inductionHypotheses (field? : Option Lean.Name)
  /-- A fact written as a term, elaborated in its slot as any formula is: a known statement,
  `‹p›`, a projection, `ha.2`, or a result applied, `(null_adjoint T)`. -/
  | term (t : Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Which facts an implicit operation reference selects. The equation view used by ordinary
operations unfolds bounded definition heads; registered phrases use the native literal relation
view, and an implicit instantiation selects a fact binding its written variable. -/
inductive LatestSelection where
  | equations | equation | inequality | relation
  | about (name : Lean.Name)
  deriving BEq, ReflBEq, LawfulBEq, Repr, DecidableEq, Inhabited

/-- Why an obligation holds; each is checked of the obligation's proof, in every move. -/
inductive Reason where
  /-- A claim word's assertion. -/
  | word (w : Word)
  /-- `Because p`: `p` known or evident, and used. -/
  | fact (p : Term)
  /-- `By X and Y`, `using X, Y`, `X implies`, `follows from X`: each used. -/
  | cited (xs : List Cited)
  /-- An operation on facts, `Applying f to both sides of h, we get`: the operation; the
  variables it replaces, by the names the fact operated on binds them with, as `Taking x = t`
  and `Replacing w with u` write them, each with its value among the operands, in order; its
  operands (`f`, `t`, `u`); and the facts it operates on, each named or written as a term (`‹p›`,
  `ha.2`), or, as `none`, the equation above (`these two equations`, two of them, the latest two
  in order). The selection rule distinguishes this equation view from a registered phrase's
  literal equation/inequality view and an instantiation's latest fact about a named variable. -/
  | derived (operation : Lean.Name) (variables : List Lean.Name) (operands : List Term)
      (on : List (Option Cited)) (selection : LatestSelection := .equations)
  /-- `Unfolding f and g in h and the goal,`: the definitions, and where they are unfolded, the
  hypotheses named and, as `none`, the goal; everywhere if no place is named. -/
  | unfolding (names : List Lean.Name) (places? : Option (List (Option Lean.Name)))
  /-- The goal reduced by its actual extensionality theorem, checked by its own backward row. -/
  | extensionality
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- The domain a binding writes for its names: none; a type shared by all of them, `x, y : τ`;
a type for each, `(x : α) (y : β)`, which may name those before it, the last the bound variable 0;
or a declared noun domain with its written parameters. -/
inductive BinderTypes where
  | none
  | shared (τ : Term)
  | each (τs : List Term)
  /-- A declared noun domain, with its number and written parameters. -/
  | noun (constant : Lean.Name) (plural : Bool) (holes : List Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What a binding introduces: names, their types, a bound (`∈ S`, `> 0`), and a property. It also
says what a claim holds under: `If x ∈ S, then q` and `q for every x ∈ S` alike, and `If p, then q`
with no names, `p` its property.

The bound is the surface's; what the relation reads is its elaboration, two ways, since the
proof decides which the text means: `property?`, the bound and the property together as one
statement, as a hypothesis introduced with the names states it; and `asType?`, the bound's
set as a type (`↥S`), when the goal quantifies over the set's elements, so that `Let x ∈ S`
introduces `x : ↥S` with no hypothesis. The property is a statement of each name alone, under
one binder for it (`x ∈ S`, `x > 0 ∧ p x`, with `x` the bound variable 0), for a binding that
introduces its names one by one with a hypothesis each, `Let x, y ∈ S`; and a statement of all
the names together, under one binder for each in order, the last the bound variable 0, for
what a claim holds under, whose proof has one hypothesis after all its variables: `If x ∈ S ∧
y > x, then q`, and `If u, w ∈ U, then q`, read as `u ∈ U ∧ w ∈ U` (ArtaReader's `Binding.read`).
For one name the two are the same. A claim that lists its names in groups, or with a condition,
`q for every x ∈ S and n : ℕ such that p`, has the type of each and no bound, and its property is
all that it supposes, `x ∈ S ∧ p`.

What a claim holds under may state a further property after its bound, `q` in `If x ∈ T ∧ q`,
as the source writes it, a statement of all the names together: the claim then
holds under the bound's property and the further one, `x ∈ S ∧ q` for a set `S`, and under `q`
alone for a type `T`, over which `x` ranges, as ArtaReader supposes them (`Binding.read`). A `Let`
with a written binder and `be such that q` also records `q` here, supposing it after all its names
have been introduced; the bound's hypothesis and this supposition are separate. `Choose` has no
further property. -/
structure Binders where
  names : List Lean.Name
  types : BinderTypes := .none
  bound? : Option (Relation × Term) := none
  further? : Option Term := none
  property? : Option Term := none
  asType? : Option Term := none
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- A label, of one kind by its spelling and place. -/
inductive Label where
  | part (c : Char)
  | fact (name : Lean.Name)
  | display (number : String)
  | condition (c : Char)
  | step (k : Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What a sentence says it completed. -/
inductive Completed where
  | proof
  | part (label : Label)
  /-- The implication open from (a), at (b): `, completing the proof that (a) implies (b)`, and
  `(a) implies (b)` itself, which within the implication states (b). -/
  | implication (a b : Label)
  /-- The implication open from (a), at (b), and the whole proof with it: `(a) implies (b),
  completing the proof`, which ends the implication and asserts that nothing of the proof
  remains. -/
  | implicationAndProof (a b : Label)
  | statement (p : Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- The principle an induction uses: the type's own, along a well-founded relation (strong
induction is along `<`, `on the size of X` along `<` of the size), or one the text cites. -/
inductive Principle where
  | structural
  /-- An optional name binds the measure's value, as `m` in `on m = l.length`. -/
  | along (relation : Term) (name? : Option Lean.Name := none)
  /-- `using P`. A principle may take several targets, as a definition's functional induction
  takes each argument it recurses on: the text names them all, `on x, y and z using P`, the value
  the induction is on the first, `further` the others, in order. -/
  | named (principle : Cited) (further : List Term := [])
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Which case of a stated motive (`Split.statedMotive`) a `Case` is: its start, `Case a`, the
value the text writes; or the value after `j`, `Case j + 1`, `j` named as the text names it. -/
inductive MotiveCase where
  | start (a : Term)
  | next (j : Lean.Name)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- How a replay names the block whose argument it gives again (ArtaReader's `replayLead`):
`Similarly` and `By symmetry` the block just completed, `By symmetry` by an exchange of
variables; `As in (A)` and `By the argument for 6.3` the block a label or a number names, and
whether the text writes it in parentheses, `(6.3)` or `6.3`. -/
inductive Replay where
  | similarly
  | symmetry
  | asIn (block : Lean.Name) (parenthesized : Bool)
  | argumentFor (block : Lean.Name) (parenthesized : Bool)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What a sentence of the form `To prove …,` aims at. -/
inductive Aim where
  | goal (p : Term)
  /-- A part, `To prove (b)`, or a condition of a list of equivalent ones: the label tells which. -/
  | label (l : Label)
  | uniqueness
  | otherDirection
  | nothing
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Which cases `In each case` and `In the cases …` speak of: all of them, or, `In each remaining
case`, all those the text has not yet given; or those whose patterns it names, a disjunction's by
their disjuncts, `In the case p`, `In the cases p and q`. -/
inductive CaseSelector where
  | each (remaining : Bool := false)
  | named (patterns : List Term)
  | constructors (first : Lean.Name × List Lean.Name) (rest : List (Lean.Name × List Lean.Name))
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What `, and the desired result holds for …` says the induction hypothesis gives: the result for
`all smaller values of n`, or at a value, `for n - 1`. -/
inductive InductionClause where
  | smallerValuesOf (n : Term)
  | value (t : Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- How `We have shown that (a) ⇒ (b) ⇒ …` ends: `, completing the proof`, nothing of it
remaining; or `, which shows that S`, `S` the result its labels state, `(a), (b), and (c) are
equivalent`. -/
inductive ShownEnding where
  | completing
  | shows (result : Term)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What a simultaneous induction is on, as its head says: `by induction on h`, a variable in scope
named so; or, where its claims are the goal's parts, `by induction on the derivations of Ev n and
Od n`, the judgments its claims concern, in the claims' order, each once, every judgment the
statement abstracted over its indices, which the claims bind, `fun n => Ev n`;
or `by induction on x, y and z using P`, the values a principle the text cites is applied to, its
targets in order, a motive for each claim, as a mutual definition's functional induction has. -/
inductive Inducted where
  | named (name : Lean.Name)
  | derivations (judgments : List Term)
  | principle (on : Term) (further : List Term) (principle : Cited)
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

mutual

/-- How an obligation is discharged. -/
inductive Discharge where
  /-- A written justification, `:= j`. -/
  | term (j : Term)
  /-- An indented block of sentences, as `We claim that p` opens. -/
  | block (body : List Sentence)
  /-- Nothing written: a draft. -/
  | draft
  /-- Nothing written, nothing needed: the sentence's reason proves the obligation itself, as
  `By definition, it suffices to show p` and `We show p` do. -/
  | implied
  /-- Nothing written, the proof found by inspection: the contradiction of `, a contradiction`,
  which the source never justifies, ArtaReader finding it itself. The statement
  is evident (`Judgments.evident`), as a step `Clearly` presents is, and the discharge is
  written: nothing is left to the author. -/
  | inspection
  /-- A contradiction with the named facts or results, recomputed by the native cited
  contradiction closer. Its proof must agree structurally with the kernel proof. -/
  | citedContradiction (against : List Cited)

/-- An obligation: the reasons checked of its proof, and how it is discharged. -/
inductive Obligation where
  | mk (reasons : List Reason) (discharge : Discharge)

/-- How a claim ends. -/
inductive Ending where
  /-- `, as desired`: the claim is the goal, definitions unfolded. -/
  | desired
  /-- `, a contradiction` or `, which contradicts X`: the claim implies `False`, the proof using
  the claim and each `X`. -/
  | contradiction (against : List Cited) (ob : Obligation)
  /-- `, completing the proof (of …)`: nothing of it remains. -/
  | completing (what : Completed)

/-- A link of a chain: its relation to the previous link's right side, its statement, elaborated
whole (`b ≤ c` for the link `≤ c` after `a = b`), the witness it names, and its obligation. -/
inductive Link where
  | mk (relation? : Option Relation) (statement : Term) (witness? : Option (Lean.Name × Term))
      (ob : Obligation)

/-- A claim: what it holds under (`If x ∈ S, then …`, `… for every n`; nothing, for a plain
claim), one link or a chain of them under it, how it ends, and what follows from it. -/
inductive Chain where
  | mk (under : Binders) (links : List Link) (ending? : Option Ending)
      (consequences : List Consequence)

/-- A consequence of the claim before it, `so r`, `which implies that r`: a claim whose reasons
include the latest fact. It holds under what the claim holds under, as ArtaReader reads it, which the
source leaves implicit: a consequence of `If u ∈ U, then q`, or of `q for every u ∈ U`, claims `r`
for every `u ∈ U` too, its chain under the claim's binders; after a consequence
with a range of its own, `so q for each k`, the next holds under that range. A consequence of a
chain under `∀ xs` holds under none of them, as it follows the claim the chain proves. -/
inductive Consequence where
  | mk (reasons : List Reason) (chain : Chain)

/-- How a supposition supposes. -/
inductive Supposition where
  /-- Of the goal's hypothesis, `Suppose p`; for a goal `¬ p` too, `¬ p` being `p → False`. -/
  | plain
  /-- Of the goal's hypothesis, named in prose, `Suppose p, and call this h`: the
  hypothesis is `h`, not `this`. -/
  | named (name : Lean.Name)
  /-- A case, the other case settled by the obligation. A naming clause names its hypothesis;
  without one the hypothesis is `this`. -/
  | case (ob : Obligation) (name? : Option Lean.Name := none)
  /-- For a contradiction, `Suppose for a contradiction that p` (`Suppose not`, `p` implicit):
  the rest proves `False`, from `p` for a goal `¬ p` (`Rule.supposeContrary`), or from the goal's
  negation, `¬ q` for a goal `q`, arguing classically (`Rule.byContradiction`). The words assert
  that the rest proves `False`, which `Suppose p` does not: the core keeps the two spellings
  apart, though for a goal `¬ p` they suppose alike. -/
  | byContradiction
  /-- Without loss of generality, the reduction proved by the obligation. -/
  | withoutLoss (ob : Obligation)
  /-- A direction of an equivalence. -/
  | direction (first : Bool)
  /-- A condition of a result that the following are equivalent. -/
  | condition (label : Label)

/-- The moves that open several continuations, one block for each premise of the eliminator. -/
inductive Split where
  | induction (on : Term) (principle : Principle) (generalized : Binders)
  /-- `We consider the cases of x`: the cases of `of` by its type's eliminator, or the principle
  cited: a value's, a hypothesis of an inductive relation (inversion), a proof of a disjunction. -/
  | cases (of : Term) (principle? : Option Cited)
  /-- `We prove the following simultaneously, by induction on h: (a) φ (b) ψ`: induction on the
  value named `h`, of one of mutually inductive types or of a nested inductive type, by its type's
  recursor, the claims, each labelled, the statements of its motives for every value of their
  types. `by induction on the derivations of J₁ and J₂`: the claims are the
  parts of the goal, each by its type's recursor, the judgments those of its claims (`Inducted`). -/
  | simultaneous (on : Inducted) (claims : List (Char × Term))
  /-- `We consider how f x was computed`: the cases of the definition of `f`, applied as in `of`,
  one for each branch of its equations, by Lean's `f.fun_cases_unfolding`, each case knowing what
  the branch's patterns make the arguments it matches on, the conditions the branch tests, and
  `f x` as the branch computes it. -/
  | computed (of : Term)
  /-- `We consider the cases p, q, and r := j`: the cases the text lists, in order, each a
  disjunct of the disjunction the obligation proves, the last the rest of it, so that `We
  consider the cases p and q ∨ r` lists two. -/
  | listed (cases : List Term) (ob : Obligation)
  /-- `We consider the cases p and ¬ p`, with no reason: a proposition's cases by the excluded
  middle, both formulas as the text writes them, the second the negation of the first
  (`Matches.propositionCases`), as `n = 0 and n ≠ 0`. With a reason the text lists the cases of a
  disjunction it proves, `listed`, whatever its formulas are. -/
  | excludedMiddle (p negation : Term)
  /-- `We use induction on k, proving P for k = a, …, b`: the variable `k`, the statement `P` at
  `k`, under one binder for `k`, the start `a`, and the last value `b`. Its cases follow it, each a
  `motiveCase`. -/
  | statedMotive (k : Lean.Name) (state start last : Term)
  /-- `Case c x y`: the case of the constructor `c`, its fields named `x`, `y` (the pattern as
  the elaborator resolves it, `n + 2` the case `succ` of `succ`'s field), what it states of
  them, and its block. `Case p` of a disjunction is the case of the next disjunct, its
  constructor implied by position, `p` its stated premise. -/
  | case (constructor? : Option Lean.Name) (names : List Lean.Name) (label? : Option Label)
      (premises : List (Option Label × Term)) (body : List Sentence)
  /-- `Case a` and `Case j + 1` of a stated motive, and the case's block. -/
  | motiveCase (case : MotiveCase) (body : List Sentence)

/-- What a sentence does to the proof. -/
inductive Move where
  /-- A claim, which becomes a fact or closes the goal: `If x ∈ S, then q` and `q for every n` its
  chain's binders, and `The desired result follows` the claim of the goal itself. -/
  | claim (c : Chain)
  /-- Variables bound with what they satisfy: from the goal's "for every", `Let x ∈ S`, with no
  obligation; or chosen, `Choose x such that p`, `There exist x such that p`, with the obligation
  that they exist, the rest under them. -/
  | bind (xs : Binders) (ob? : Option Obligation)
  /-- A function chosen from the written pointwise existence, `For each k, choose x k …`.
  The property's last two binders are the function and its index, in that order. -/
  | bindEach (indices xs : Binders) (pointwise : Term) (ob : Obligation)
  /-- `It suffices to show q`: the obligation is that `q` implies the goal, which becomes `q`.
  `We show p` is it with the obligation holding by definition; `It remains to show p` also
  asserts that it is the one goal of the part (`onlyGoal`), a known conjunct its reduction. -/
  | suffices (q : Term) (ob : Obligation) (onlyGoal : Bool)
  /-- `Take t, u, …`: the witnesses of the goal's existentials, in turn; and the sentence's
  obligation, if a witness's existential bounds its variable (`∃ C > 0, P`): each bound, at its
  witness, is an obligation of its own, the sentence's one discharge, `:= j` or a draft,
  discharging each. Nothing written where a witness has a bound is a draft of
  each, as ArtaReader's `dischargeBounds` records; where none has, the sentence has no obligation. -/
  | witness (ts : List Term) (ob? : Option Obligation)
  /-- `Define x = t`, `Let x : τ = t`, or by properties, proved by the obligation. -/
  | define (x : Lean.Name) (type? : Option Term) (definiens : Term) (ob? : Option Obligation)
  /-- `Define x : τ by x v = e`: the value of type `τ` the formula determines, `spec` the formula
  as a property of `x` (under one binder for it), built as the obligation requires. -/
  | defineBy (x : Lean.Name) (type spec : Term) (ob : Obligation)
  /-- `Define x ∈ τ such that P`: the unique value of type `τ` with the property `spec` (under
  one binder for `x`), its unique existence proved by the obligation. -/
  | defineUnique (x : Lean.Name) (type spec : Term) (ob : Obligation)
  /-- `Suppose p`. -/
  | suppose (p : Term) (mode : Supposition)
  /-- `Substituting e for x`, by the equation the obligation proves, or, the text writing no
  justification (`none`), by the latest hypothesis that states it, as ArtaReader reads it: the core
  records exactly what the source writes. -/
  | substitute (pairs : List (Term × Term)) (ob? : Option Obligation)
  /-- An induction, cases, or a stated motive. -/
  | split (s : Split)
  /-- `This completes the proof`, `This contradicts X`. -/
  | close (e : Ending) (ob? : Option Obligation)
  /-- `Similarly, q` (also `By symmetry, q`, `As in (A), q`, `By the argument for 6.3, q`): the
  claim `q`, whose proof gives again the argument of the block the lead names; the substitution
  the text states, `with g, v for f, u`, each image with the name it replaces, in order; and how
  the claim ends. A replay takes no justification. -/
  | similarly (lead : Replay) (stated : List (Term × Lean.Name)) (claim : Term)
      (ending? : Option Ending)
  /-- `If p, then the desired result holds`: the claim that what the binders introduce, with
  their property, implies the goal, `∀ xs, p → G`, a fact for the rest (ArtaReader's `ifDesired`),
  as a base case "If m = 1, then the desired result holds"; its conclusion the goal, which the
  text does not write, proved under the binders by the obligation. -/
  | ifDesired (xs : Binders) (ob : Obligation)
  /-- `We have shown that (a) ⇒ (b) ⇒ …`, once the implications shown have proved a result that
  the following are equivalent: the implications it states, by their conditions' labels, in
  order, and how it ends. -/
  | shown (labels : List Label) (ending? : Option ShownEnding)
  /-- A block of sentences read as one sentence, the proof of the goal: what `In each case,`, `In
  each remaining case,`, and `In the cases p and q,` frame when an indented block follows the
  comma. -/
  | block (body : List Sentence)

/-- What a sentence is framed by: a label, an aim, the cases it is in, an aside, or the clause of a
supposition that acknowledges the induction hypothesis, `Now suppose n > 1, and the desired result
holds for all smaller values of n`, which the source writes after the supposition and the core
records as the sentence's first frame. -/
inductive Frame where
  | label (l : Label)
  | aim (a : Aim)
  | scope (s : CaseSelector)
  | aside
  | inductionHypothesis (clause : InductionClause)
  /-- The source claims `(a) implies (b)` itself, rather than ending an explicit claim with it. -/
  | conditionImplication

/-- A sentence: its frames, the lead word that asserts nothing (`Then`, `Now`), its reasons,
which are checked on every obligation of its move, its move, and its consequences. -/
inductive Sentence where
  | mk (frames : List Frame) (lead? : Option String) (reasons : List Reason) (move : Move)
      (consequences : List Consequence)

end

/-- Consume the source marker after the labelled implication has been authenticated. -/
def Frame.afterImplication : List Frame → List Frame
  | .conditionImplication :: frames => frames
  | frames => frames

/-- A text: its sentences, in order. -/
abbrev Text := List Sentence

deriving instance DecidableEq for Word
deriving instance DecidableEq for Relation
deriving instance DecidableEq for Cited
deriving instance DecidableEq for Reason
deriving instance DecidableEq for BinderTypes
deriving instance DecidableEq for Binders
deriving instance DecidableEq for Label
deriving instance DecidableEq for Inducted
deriving instance DecidableEq for Replay
deriving instance DecidableEq for ShownEnding

end ArtaSemantics
