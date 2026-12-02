import ArtaSemantics.Corr

/-!
# The certificate

What ArtaReader's validator emits for a proof, and the checker reads: finite, first-order
data, from which `ArtaSemantics.Checker` decides correspondence. It has four parts.

- **What is read**: the core text, the skeleton, and the context and goal the proof begins in.
  The checker decides correspondence of exactly these; that they are the text written and the
  proof Lean accepts is the caller's to require (`Certificate`).
- **The derivation** (`Derivation`): for each step, the row of the table (`Matches`) that relates
  it, with the witnesses the row's premises need that the checker cannot compute, an index into
  the context, the side of a conjunction, which item of the text takes which case, where a text
  divides between the parts of its proof; and, for each
  of the step's obligations, the derivation of a block that discharges it and the witnesses of its
  reasons; then a derivation for each of the step's continuations.
- **The trusted claims** (`Assertion`): each judgment of `Judgments` the checker cannot decide,
  `conv`, `evident`, an eliminator, an unfolding, a fact the context gives, an operation's
  derivation, that a binder's type is a proposition, an implication between conditions the facts
  give, a structure's fields, each in the context it is made in, which the certificate asserts,
  with how each is to be discharged.
  The checker decides everything else, and returns these rather than decides them: Lean's kernel
  discharges
  each comparison as `rfl`, and ArtaReader re-runs the inspection attempt each evident step names.
- **The configuration** (`Configuration`): the options and the module the proof was elaborated
  under.

All of it is finite and first order, so that the validator can emit it and Lean can evaluate the
checker on it, by `decide` as well as compiled. What the checker compares, terms, binders,
context entries, and trusted claims, it compares by decidable equality.
-/

namespace ArtaSemantics

/-! ## Decidable equality

The checker compares terms, binders, and context entries exactly, as the relation states them.
The core language supplies its own `DecidableEq`; the model instances needed by the checker
are derived here. The relation's own `==` remains unchanged. A term's and a reference's equality
are derived with the term's fast paths, `ArtaSemantics.Shared`. -/

deriving instance DecidableEq for SplitKind
deriving instance Repr for OpenImplication
deriving instance Repr for EntryMetadata
deriving instance Repr for Entry

/-! ## Trusted claims -/

/-- The transparency at which ArtaReader's elaborator compared two statements: recorded, and trusted as recorded,
since the kernel's `rfl` sees only that they are equal, not at which transparency. -/
inductive Transparency where
  /-- Only reducible definitions unfolded: the claim that is the goal, unmarked. -/
  | reducible
  /-- Reducible definitions and instances. -/
  | instances
  /-- The default transparency. -/
  | default
  /-- Every definition unfolded. -/
  | all
  deriving DecidableEq, Repr, Inhabited

/-- A judgment the relation takes on trust (`Judgments`), as data: what the checker returns
rather than decides. Each records the context it is made in, the one the relation reads it in: what each variable of its terms is, by its number, its
type, and whether it is a definition, whose equation unfolds it. A discharger reads the claim in
that context, and two claims alike but for it, made in different branches, are different
claims. -/
inductive TrustedClaim where
  /-- `J.conv Γ a b`: in `Γ`, `a` and `b` are definitionally equal, which the kernel checks as
  `rfl`. -/
  | conv (ctx : Context) (a b : Term)
  /-- The same `J.conv`, with an independently rechecked upper bound on presentation
  transparency. The cap is finite certificate data, not another trusted judgment. -/
  | convWithin (cap : Transparency) (ctx : Context) (a b : Term)
  /-- `J.evident Γ p`: inspection closes `p` from the facts of `Γ` within its budget. -/
  | evident (ctx : Context) (p : Term)
  /-- `eliminator = J.eliminator Γ target induction`: the eliminator ArtaReader applies to `target`
  for its cases (`induction = false`) or an induction on it (`true`) is its type's own. -/
  | eliminator (ctx : Context) (target : Term) (induction : Bool) (eliminator : Lean.Name)
  /-- `eliminator = J.recursor Γ r k`: the recursor of the block whose recursor is `r`, for its
  motive `k`, is `eliminator`. -/
  | recursor (ctx : Context) (r : Lean.Name) (k : Nat) (eliminator : Lean.Name)
  /-- `J.unfolds Γ names a b`: unfolding the definitions `names` in `a` gives `b`. -/
  | unfolds (ctx : Context) (names : List Lean.Name) (a b : Term)
  /-- `J.given Γ p`: the context gives `p` with no hypothesis stating it. -/
  | given (ctx : Context) (p : Term)
  /-- `J.derives Γ op variables operands sources fact proof`: the operation `op`, replacing the
  variables named `variables`, with its operands, applied to the facts whose proofs are
  `sources`, derives `fact` by `proof`. -/
  | derives (ctx : Context) (op : Lean.Name) (variables : List Lean.Name)
      (operands sources : List Term) (fact proof : Term)
  /-- The exact implicit-source IDs, using the native selection rule the text states. -/
  | latestEquations (ctx : Context) (ids : List Nat) (selection : LatestSelection := .equations)
  /-- `J.isProp Γ τ`: the type `τ` is a proposition, as Lean's type inference finds it. -/
  | isProp (ctx : Context) (type : Term)
  /-- `J.implication Γ p q`: the facts of `Γ` give the implication from the condition `p` to
  `q`. -/
  | implication (ctx : Context) (p q : Term)
  /-- `J.fields Γ result conjunction`: `conjunction` is the conjunction of the fields of the
  structure `result`. -/
  | fields (ctx : Context) (result conjunction : Term)
  /-- A named proof partition covers the declared introduction premises once each. -/
  | premises (ctx : Context) (result conjunction : Term)
  deriving DecidableEq, Repr, Inhabited

/-- What a trusted claim asserts under the judgments `J`. -/
def TrustedClaim.Holds (J : Judgments) : TrustedClaim → Prop
  | .conv Γ a b | .convWithin _ Γ a b => J.conv Γ a b
  | .evident Γ p => J.evident Γ p
  | .eliminator Γ target induction e => e = J.eliminator Γ target induction
  | .recursor Γ r k e => e = J.recursor Γ r k
  | .unfolds Γ names a b => J.unfolds Γ names a b
  | .given Γ p => J.given Γ p
  | .derives Γ op variables operands sources fact proof =>
    J.derives Γ op variables operands sources fact proof
  | .latestEquations Γ ids selection => J.latestEquations Γ ids selection
  | .isProp Γ type => J.isProp Γ type
  | .implication Γ p q => J.implication Γ p q
  | .fields Γ result conjunction => J.fields Γ result conjunction
  | .premises Γ result conjunction => J.premises Γ result conjunction

/-- The context a trusted claim is made in, which its discharger reads it in. -/
def TrustedClaim.ctx : TrustedClaim → Context
  | .conv Γ .. | .convWithin _ Γ .. | .evident Γ .. | .eliminator Γ .. | .recursor Γ .. | .unfolds Γ .. | .given Γ ..
  | .derives Γ .. | .latestEquations Γ ..
  | .isProp Γ .. | .implication Γ .. | .fields Γ .. | .premises Γ .. => Γ

/-- Presentation modes in increasing order of unfolding. -/
def Transparency.rank : Transparency → Nat
  | .reducible => 0
  | .instances => 1
  | .default => 2
  | .all => 3

/-- How the caller discharges a trusted claim, outside this package. -/
inductive Discharger where
  /-- By Lean's kernel, as `rfl` in the claim's context, its definitions bound with their values,
  the elaborator having compared at `transparency`: for `conv`. -/
  | kernel (transparency : Transparency)
  /-- By ArtaReader's inspection, re-running the attempt named, within its budget, in the claim's
  context: for `evident`. -/
  | inspection (attempt : String)
  /-- By computing it again from Lean's environment, in the claim's context, as the validator
  does: for an eliminator, an unfolding, a fact the context gives, an operation's derivation, and,
  by Lean's type inference, that a type is a proposition. -/
  | recompute
  deriving DecidableEq, Repr, Inhabited

/-- A trusted claim as the certificate asserts it: the claim, and how the caller discharges it. -/
structure Assertion where
  /-- The judgment asserted. -/
  claim : TrustedClaim
  /-- How it is to be discharged. -/
  discharger : Discharger
  deriving DecidableEq, Repr, Inhabited

/-- Whether an assertion's discharger is the one for its kind of claim: the kernel for a
comparison, inspection for an evident step, recomputation for the rest. -/
def Assertion.wellFormed : Assertion → Bool
  | ⟨.conv .., .kernel _⟩ => true
  | ⟨.convWithin cap .., .kernel mode⟩ => mode.rank ≤ cap.rank
  | ⟨.evident .., .inspection _⟩ => true
  | ⟨.eliminator .., .recompute⟩ | ⟨.recursor .., .recompute⟩ | ⟨.unfolds .., .recompute⟩
  | ⟨.given .., .recompute⟩
  | ⟨.latestEquations .., .recompute⟩ | ⟨.derives .., .recompute⟩ | ⟨.isProp .., .recompute⟩ | ⟨.implication .., .recompute⟩
  | ⟨.fields .., .recompute⟩ | ⟨.premises .., .recompute⟩ => true
  | _ => false

/-! ## Witnesses -/

/-- Why a claim holds by definition (`ByDefinition`), as a tree of its rules. -/
inductive ByDefinitionWitness where
  /-- A fact states it, definitions unfolded: the context's entry at `index`, latest first. -/
  | fact (index : Nat)
  /-- It is `True`, definitions unfolded. -/
  | truth
  /-- It is an equation whose sides are equal by definition. -/
  | equation
  /-- It is an equivalence whose sides are equal by definition. -/
  | equivalence
  /-- It is a conjunction, each part holding by definition. -/
  | conjunction (left right : ByDefinitionWitness)
  /-- It holds for every value of a variable, holding for one, the binder a variable. -/
  | everyValue (body : ByDefinitionWitness)
  /-- It holds under a hypothesis, holding with one, the binder a fact, its type a proposition. -/
  | underHypothesis (body : ByDefinitionWitness)
  deriving DecidableEq, Repr, Inhabited

/-- What a reason of an obligation needs, besides what the checker computes (`ReasonHolds`). -/
inductive ReasonWitness where
  /-- Nothing: the reason is decided, returned as a trusted claim, or checked by its row. -/
  | none
  /-- `Recall`, in a sentence that cites nothing: the entry of the context, at `index`, latest
  first, that states the claim. -/
  | recall (index : Nat)
  /-- `Because p`, when retained by an obligation: the used fact and the part stating `p`. -/
  | fact (index part : Nat)
  /-- A known conjunction projection, used as that exact value by the obligation's proof. -/
  | factProjection (value : Term)
  /-- `That is`: whether the latest fact restates the claim as the other side of its equation
  (`symmetric`), or as it stands. -/
  | restatement (symmetric : Bool)
  /-- `By definition`: why the claim holds by definition. -/
  | definition (why : ByDefinitionWitness)
  deriving DecidableEq, Repr, Inhabited

/-- How the reason of `Because p` is known (`ProofReason.known`). -/
inductive Known where
  /-- A part of a fact: the context's entry at `index`, latest first, and its part at `part`, in
  the order of `Term.parts`. -/
  | fact (index part : Nat)
  /-- An actual conjunction projection, with each unfolded intermediate statement checked. -/
  | projected (proof : Term)
  /-- The context gives it, with no hypothesis stating it. -/
  | given
  /-- It is evident. -/
  | evident
  deriving DecidableEq, Repr, Inhabited

/-- How a reason with a proof holds (`Matches.reasoned`, `ProofReason`): `Because p` known as
`known` says, or an operation, the latest equations it operates on, if it names none, `latest?`
(none for the context's own latest equations, `Context.equationIds`). -/
inductive ProofWhy where
  | known (known : Known)
  | operation (latest? : Option (List Nat) := none)
  deriving DecidableEq, Repr, Inhabited

deriving instance DecidableEq for CaseChangePlace
deriving instance DecidableEq for CaseGoalChange

/-- How a branch of a split is taken (`CasesAssign`), in the eliminator's order. -/
inductive CaseTaken where
  /-- By the item at `item`, a `Case`: the binder of the branch each premise it states names, in
  the order of the premises as the analysis reads them (`PremiseMode.read`: their conjuncts, or,
  for a computation, each whole), `none` for a computation's equality its branch knows with no
  binder, its sides one term (`PremisesKnown.unified`); and, for an unfolding left to each
  case, the case's context with the unfolding made (`unfolded?`). -/
  | given (item : Nat) (premises : List (Option Nat)) (unfolded? : Option Context)
  /-- By the item at `item`, `In each case` or `In each remaining case`; `unfolded?` as for
  `given`. -/
  | each (item : Nat) (unfolded? : Option Context)
  /-- By one constructor pattern of `In the cases …`; every written pattern is required. -/
  | named (item pattern : Nat) (unfolded? : Option Context)
  /-- Omitted by the proof, impossible by its hypotheses; `unfolded?` as for `given`. -/
  | omitted (unfolded? : Option Context)
  /-- The selected branch reads this body instead of the source body's justification terms.
  Only one wrapper is permitted, around `given` or `each`; the checker requires equality after
  erasing justifications before using it. -/
  | withBody (taken : CaseTaken) (body : Text)
  deriving Inhabited

/-- At most one override of a selected branch; omitted and nested overrides have no reading. -/
abbrev CaseTaken.unwrapped? : CaseTaken → Option (CaseTaken × Option Text)
  | .withBody (.given i ps ctx) body => some (.given i ps ctx, some body)
  | .withBody (.each i ctx) body => some (.each i ctx, some body)
  | .withBody (.named i j ctx) body => some (.named i j ctx, some body)
  | .withBody _ _ => none
  | taken => some (taken, none)

/-- The independently checked context and justification-filled text of one actual case. -/
structure CaseVariant where
  ctx : Context
  text : Text
  deriving Inhabited

/-- The existing three disjunction readings, with their omitted-case evidence kept distinct. -/
inductive DisjunctionKind where
  | listed
  | known
  | proposition (goalHolds : List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Which row of the table relates a step (`Matches`, by the name of its constructor), with the
witnesses its premises need that the checker cannot compute: one constructor for every row. -/
inductive Row where
  /-- Exact source transport for actual grouped-case continuations. -/
  | caseTexts (base : Row) (bodies : Option (List Text))
  /-- A type-equivalent context copy at the actual forward-cut continuation use site. -/
  | copyUse (base : Row) (choice : UseCopy)
  /-- `Matches.prepared`. -/
  | prepared
  /-- `Matches.claimNote`, a replay's body `body?` as for `similarly`. -/
  | claimNote (body? : Option Text := none)
  /-- `Matches.claimCloses`, `claimClosesSymm` and `claimClosesWith`, by the proof's closing rule. -/
  | claimCloses (body? : Option Text := none)
  /-- `Matches.claimContradiction`. -/
  | claimContradiction (body? : Option Text := none)
  /-- `Matches.reason`: the sentence's first reason, over the row of the sentence without it. -/
  | reason (base : Row)
  /-- `Matches.labeled`: the sentence's first frame, a label, over the row of the sentence
  without it. -/
  | labeled (base : Row)
  /-- `Matches.aside`: the sentence's first frame, `Remark:`, over the row of the sentence without
  it. -/
  | aside (base : Row)
  /-- `Matches.reasoned`: the sentence's first reason, one with a proof, as `why` says it holds,
  over the row of the sentence without it, which reads the move's proof under `Rule.because`. -/
  | reasoned (why : ProofWhy) (base : Row)
  /-- `Matches.ifDesired`. -/
  | ifDesired
  /-- `Matches.desiredImplicit`. -/
  | desiredImplicit
  /-- `Matches.contradicts`. -/
  | contradicts
  /-- `Matches.exist`. -/
  | exist
  /-- `Matches.existSeveral`. -/
  | existSeveral
  /-- `Matches.existEach`. -/
  | existEach
  /-- `Matches.suffices`. -/
  | suffices
  /-- `Matches.sufficesExtensionality`. -/
  | sufficesExtensionality
  /-- `Matches.sufficesByDefinition`. -/
  | sufficesByDefinition
  /-- `Matches.remainsConjunct`: the known fact, the context's entry at `index`, latest first,
  and whether the goal is `known ∧ remaining` (`knownFirst`) or `remaining ∧ known`. -/
  | remainsConjunct (index : Nat) (knownFirst : Bool)
  /-- `Matches.introduce`. -/
  | introduce
  /-- `Matches.introduceSuch`. -/
  | introduceSuch
  /-- `Matches.introduceSuchDep`. -/
  | introduceSuchDep
  /-- `Matches.define`. -/
  | define
  /-- `Matches.defineFact`. -/
  | defineFact
  /-- `Matches.defineBy`. -/
  | defineBy
  /-- `Matches.defineUnique`. -/
  | defineUnique
  /-- `Matches.witness`. -/
  | witness
  /-- One written term justification, independently instantiated for each witness bound. -/
  | witnessBounds (actual : List Term)
  /-- `Matches.witnessUnique`: the existence's text, the first `split` sentences after `Take t`;
  the uniqueness's, the rest. -/
  | witnessUnique (split : Nat)
  /-- `Matches.witnessUniqueBounded`, the texts divided as for `witnessUnique`. -/
  | witnessUniqueBounded (split : Nat)
  /-- `Matches.suppose`. -/
  | suppose
  /-- `Matches.supposeDep`. -/
  | supposeDep
  /-- `Matches.supposeCase`. -/
  | supposeCase
  /-- `Matches.withoutLoss`: the supposition, the binder at `index` of those the branch binds. -/
  | withoutLoss (index : Nat)
  /-- `Matches.supposeContrary`. -/
  | supposeContrary
  /-- `Matches.byContradiction`. -/
  | byContradiction
  /-- `Matches.iff`: the forward direction's text, the first `split` sentences after its
  supposition; then the converse's supposition and its text. -/
  | iff (split : Nat)
  /-- `Matches.iffConverse`: the forward direction's text, the first `split` sentences after its
  supposition; the converse's, the rest. -/
  | iffConverse (split : Nat)
  /-- `Matches.unmarkedCloses`. -/
  | unmarkedCloses
  /-- `Matches.completingClaim`. -/
  | completingClaim
  /-- `Matches.substitute`. -/
  | substitute
  /-- `Matches.substituteKnown`. -/
  | substituteKnown
  /-- `Matches.substituteMoreKnown`. -/
  | substituteMoreKnown
  /-- `Matches.substituteBundle`. -/
  | substituteBundle
  /-- `Matches.substituteBundleInline`. -/
  | substituteBundleInline
  /-- `Matches.parts`: for each part the proof splits off, in order, the number of its sentences
  after its first, which carries its label (`PartsAssign`). -/
  | parts (splits : List Nat)
  /-- `Matches.asConjunction`. -/
  | asConjunction
  /-- `Matches.completes`. -/
  | completes
  /-- `Matches.consequence`. -/
  | consequence
  /-- `Matches.block`. -/
  | block
  /-- `Matches.cases`: how each branch is taken, in the eliminator's order. -/
  | cases (taken : List CaseTaken) (goalChange? : Option CaseGoalChange := none)
  /-- `Matches.induction`: how each branch is taken, in the eliminator's order. -/
  | induction (taken : List CaseTaken)
  /-- `Matches.inductionAlong`. -/
  | inductionAlong
  /-- `Matches.inversion`: how each branch is taken, in the eliminator's order. -/
  | inversion (taken : List CaseTaken) (goalChange? : Option CaseGoalChange := none)
  /-- `Matches.computation`: how each branch is taken, in the eliminator's order. -/
  | computation (taken : List CaseTaken)
  /-- `Matches.simultaneous`: for each claim, in order, the motive it is, by its number among the
  recursor's motives; and how each branch is taken, in the eliminator's order. -/
  | simultaneous (claimed : List Nat) (taken : List CaseTaken)
  /-- `Matches.simultaneousParts`: for each claim, in order, the motive it is, as for
  `simultaneous`; and how each branch is taken, in the recursors' order. -/
  | simultaneousParts (claimed : List Nat) (taken : List CaseTaken)
  /-- `Matches.disjunction`: for each pattern of each `In the cases p and q` among its items, in
  the text's order, the case it takes, by its number among the disjuncts (`named`). -/
  | disjunction (named : List Nat)
  /-- `Matches.disjunctionOf`, its items' patterns' cases as for `disjunction`. -/
  | disjunctionOf (named : List Nat)
  /-- `Matches.propositionCases`, its items' patterns' cases as for `disjunction`; and for each
  branch, in order, whether, if the proof omits it, its goal is evident (`true`) rather than its
  hypotheses impossible (`false`), a missing entry read as `false`. -/
  | propositionCases (goalHolds : List Bool) (named : List Nat)
  /-- `Matches.obtainDeferred`. -/
  | obtainDeferred
  /-- `Matches.unfoldingBeforeView`: the actual unmarked, definitional context. -/
  | unfoldingBeforeView (actual : Context)
  /-- The disjunction reading with one independently checked view per actual case. -/
  | disjunctionViews (kind : DisjunctionKind) (named : List Nat) (variants : List CaseVariant)
  /-- `Matches.unfoldingCases`. -/
  | unfoldingCases
  /-- `Matches.aimPart`: the aim's text, the first `split` sentences after the aim's own; the
  rest's, the others. -/
  | aimPart (split : Nat)
  /-- The final labeled part splits a conjunction before applying its written sentence. -/
  | partTail (split : Nat)
  /-- `Matches.aimClaim`, the aim's text divided as for `aimPart`. -/
  | aimClaim (split : Nat)
  /-- `Matches.aimRestate`. -/
  | aimRestate
  /-- `Matches.aimNothing`. -/
  | aimNothing
  /-- `Matches.aimOtherDirection`: the aim's text divided as for `aimPart`; the fact that states
  one direction, the context's entry at `index`, latest first; and whether its sides are the
  goal's in order (`inOrder`), or the other way round. -/
  | aimOtherDirection (split index : Nat) (inOrder : Bool)
  /-- `Matches.inductionClause`. -/
  | inductionClause (original : Bool)
  /-- `Matches.conditionSuppose`: the implication's text, the first `split` sentences after the
  supposition; the rest's, the rest. -/
  | conditionSuppose (split : Nat)
  /-- `Matches.aimCondition`. -/
  | aimCondition
  /-- `Matches.impliedClaim`. -/
  | impliedClaim
  /-- `Matches.impliedCompleting`. -/
  | impliedCompleting
  /-- `Matches.impliedCloses`. -/
  | impliedCloses
  /-- `Matches.conditionsClosed`. -/
  | conditionsClosed
  /-- `Matches.shown`. -/
  | shown
  /-- `Matches.lead`. -/
  | lead
  /-- `Matches.obtain`. -/
  | obtain
  /-- `Matches.statedMotive`. -/
  | statedMotive
  deriving Inhabited

/-- A derivation of correspondence, as the certificate gives it: one node for each step, in the
shape of the derivation of `Corr` it certifies. -/
inductive Derivation where
  /-- A step: its row, with its witnesses; for each of its obligations, in the order the row
  lists them, the derivation of the block that discharges it, if a block does (`blocks`), and the
  witnesses of its reasons, in the order of its reasons (`reasons`), a missing entry of either
  read as `none`; and a derivation for each of its continuations, in the row's order. -/
  | step (row : Row) (blocks : List (Option Derivation)) (reasons : List (List ReasonWitness))
      (continuations : List Derivation)
  deriving Inhabited

mutual

/-- The depth of a derivation: the fuel the checker needs to walk it. -/
def Derivation.depth : Derivation → Nat
  | .step _ blocks _ continuations => max (blocksDepth blocks) (derivationsDepth continuations) + 1

/-- The greatest depth of the blocks' derivations. -/
def blocksDepth : List (Option Derivation) → Nat
  | [] => 0
  | none :: more => blocksDepth more
  | some d :: more => max d.depth (blocksDepth more)

/-- The greatest depth of the derivations. -/
def derivationsDepth : List Derivation → Nat
  | [] => 0
  | d :: more => max d.depth (derivationsDepth more)

end

/-! ## The configuration -/

/-- A value of an option, as Lean's `DataValue` holds one. -/
inductive OptionValue where
  /-- A Boolean option, `autoImplicit`. -/
  | bool (b : Bool)
  /-- A natural number, `maxHeartbeats`. -/
  | nat (n : Nat)
  /-- An integer. -/
  | int (i : Int)
  /-- A string. -/
  | string (s : String)
  /-- A name. -/
  | name (n : Lean.Name)
  deriving DecidableEq, Repr, Inhabited

/-- What the proof was elaborated under: the module, and every option set, by name, in the order Lean's
`Options` lists them. This is data, which no theorem here speaks of: the checker's caller must
require that it equals the build's, the module's name and the package's `leanOptions` as `lake
build` elaborates it, since a formula elaborated under other options (`autoImplicit` on) can mean
a more general statement than the one the build accepts. -/
structure Configuration where
  /-- The module the proof is in. -/
  module : Lean.Name
  /-- The options set, by name. -/
  options : List (Lean.Name × OptionValue)
  deriving DecidableEq, Repr, Inhabited

/-! ## The certificate -/

/-- The certificate of one proof: what the validator emits, and `Certificate.check` reads.

The checker decides correspondence of the text, the skeleton, the context, and the goal the
certificate gives, and nothing else ties them to the source and the kernel term. Its caller must
require, outside this package:
- that `context`, `goal`, and `skeleton` are the extraction of the statement and the proof term
  Lean's kernel accepted (the extraction, trusted);
- that `text` is the text written: printed back into ArtaReader's surface syntax, it equals the
  source sentence by sentence, up to layout (the round trip), and each formula's source
  elaborates, in the context of each reading of its sentence (`Certificate.readings`, which
  `Certificate.check_readings` proves are the relation's), to the term `text` records for it;
- that `configuration` equals the build's;
- that each assertion the checker returns holds, in the context it records: each comparison by
  the kernel, as `rfl`, each evident step by re-running its attempt, the rest by computing them
  again. -/
structure Certificate where
  /-- The version of this format, 1 for this one: a reader refuses a version it does not know. -/
  version : Nat := 1
  /-- What the proof was elaborated under. -/
  configuration : Configuration
  /-- The context the proof begins in: the statement's variables and hypotheses, numbered from 0,
  latest first, each `bound` or a `fact`. -/
  context : Context
  /-- The goal, the statement's conclusion. -/
  goal : Term
  /-- The core text, its formulas elaborated. -/
  text : Text
  /-- The proof, as the `Arta.Rule` applications it is built from. -/
  skeleton : Skeleton
  /-- The derivation of correspondence. -/
  derivation : Derivation
  /-- The trusted claims the derivation needs, each with how it is discharged: exactly those the
  checker needs, in any order, each once or more. -/
  assertions : List Assertion

end ArtaSemantics
