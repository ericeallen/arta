import ArtaSemantics.Core
import ArtaSemantics.Skeleton
import ArtaSemantics.Embed
import ArtaSemantics.JustificationErasure
import ArtaSemantics.PrinterInjective

/-!
# Correspondence

`Corr J sig aux Γ G text proof`: in the signature `sig`, with the auxiliary lemmas `aux`, the
context `Γ`, and the goal `G`, the text corresponds to the proof. One rule for each move, whose
premises are the move's rule and what its words assert, as ArtaReader's validator checks them
(`ArtaReader/Validate.lean`), so that a premise the validator omits is a fault of the validator's
.

What the relation does not decide, it takes as parameters (`Judgments`): definitional equality,
which Lean's kernel checks as `rfl`, and what is evident, which ArtaReader's inspection decides
within its budget. A soundness theorem is then proved for every
interpretation of them.

The goals of the parts of a proof, a body's after a binder, a part's, the restated goal after a
substitution, are the skeleton's, which the extraction reads from the kernel term and the
kernel's typing of the `Arta.Rule` applications guarantees; the relation compares them with
the text where the text states them.
-/

namespace ArtaSemantics

/-- What a context entry is. -/
inductive EntryKind where
  /-- A variable `Let x` introduced alone: it ends the argument so far. -/
  | variable
  /-- Any other variable: introduced with facts about it (`Let x ∈ S`, a chosen witness, a
  definition with its equation), a case's, or the statement's own. It does not end the
  argument. -/
  | bound
  /-- A fact: a hypothesis, a claim, a supposition. -/
  | fact
  /-- A definition's equation, `x_def : x = t`: a fact of the argument so far, citable by name,
  but never the latest fact or the latest equation, and hidden from
  automation, so that inspection does not see it; `Recall` and `Because` find it, as a known
  fact. -/
  | definition
  /-- An entry a substitution erased, which no name denotes from there on. -/
  | gone
  /-- A replay's `let`, binding a variable or a hypothesis of the replayed block to its image here:
  its name denotes the image, but it is an implementation detail, which automation does not see,
  and neither a fact of the argument nor a variable that ends it; what it binds is seen through
  the image, a variable or fact here. -/
  | replayed
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- The implication open from a condition supposed, `Suppose (a) holds`, of a result that the
following are equivalent: the conditions' list, the condition supposed, by its index from 0,
the condition the implication concludes, as the proof records it, and the number of goals of the
whole proof open outside the implication where it was supposed (`Replayable.outside`), so that its
end, wherever in the implication's proof it stands, is read over the whole proof of it, as
ArtaReader's `OpenImplication.outside` reads it. -/
structure OpenImplication where
  list : Term
  supposed : Nat
  conclusion : Term
  outside : Nat
  deriving Inhabited

/-- Optional data attached to one numbered entry. Conditions, local values, and checked hypothesis
copies belong to this exact context entry, not a global map keyed only by its reused number. -/
structure EntryMetadata where
  condition? : Option OpenImplication := none
  value? : Option Term := none
  /-- An earlier hypothesis copied by an authenticated `Rule.note`, not a local let value. -/
  aliasOf? : Option Nat := none
  /-- The original expression and current bound of this strong-induction hypothesis. -/
  strongInduction? : Option (Term × Term) := none
  /-- The exact administrative restatement authenticated by the branch embedding. -/
  restated? : Option Term := none
  deriving Inhabited

/-- Preserve existing context notation for an entry carrying only a condition marker. -/
instance : Coe (Option OpenImplication) EntryMetadata := ⟨fun condition? => { condition? }⟩
instance {α : Type} : CoeDep (Option α) none EntryMetadata := ⟨{}⟩

/-- A context entry: the name the text gives it, the variable it is, its type, its kind, whether
it is an induction hypothesis, and, for the supposition of a condition, the implication it
opens. -/
structure Entry where
  name : Lean.Name
  id : Nat
  type : Term
  kind : EntryKind
  induction : Bool := false
  metadata : EntryMetadata := {}
  deriving Inhabited

/-- A condition marker on this exact entry. -/
def Entry.condition? (entry : Entry) : Option OpenImplication := entry.metadata.condition?

/-- The actual value of a local definition, if the kernel bound this entry with `let`. -/
def Entry.value? (entry : Entry) : Option Term := entry.metadata.value?

/-- Exact dependency data: an actual local let value or a hypothesis copied by a checked row. -/
def Entry.dependencyValue? (entry : Entry) : Option Term :=
  entry.value? <|> entry.metadata.aliasOf?.map (fun id => .ref (.fvar id))

/-- The original hypothesis used by an authenticated `Rule.restated` entry. -/
def Entry.restatedSource? (entry : Entry) : Option Nat := do
  let .app (.app (.ref (.const name)) statement) proof ← entry.metadata.restated? | none
  if name != `Arta.Rule.restated || statement != entry.type then none else
    match proof with
    | .app _ (.ref (.fvar id)) | .ref (.fvar id) => some id
    | _ => none

/-- The local proof preserved by specialization or an equality transport. Only the proof
argument is followed: a hypothesis occurring merely in a type or transport equation is not
an inherited induction hypothesis. -/
def Term.transportedLocal? : Term → Option Nat
  | .ref (.fvar id) => some id
  | .app (.app (.app (.app (.ref (.const name)) _) _) _) proof =>
    if name == `Eq.mp || name == `Eq.mpr then proof.transportedLocal? else none
  | .app (.app (.ref (.const `Arta.Rule.restated)) _) proof => proof.transportedLocal?
  | .app fn _ => fn.transportedLocal?
  | _ => none

/-- A context, latest entry first. The statement's own variables are `bound`. -/
abbrev Context := List Entry

/-- The local hypothesis a proof is, if it is one: what a claim it proves copies. -/
def Skeleton.hypothesis? : Skeleton → Option Nat
  | .leaf (.ref (.fvar source)) => some source
  | _ => none

/-- The name of the induction hypothesis for a field `j`, as ArtaReader names it
(`Arta.Cases.hypothesisName`): `ihj`, `ih` before the field's last component, as Lean's
`Name.appendBefore` forms it. It is also the hypothesis of a stated motive in its case `Case j + 1`.

It is defined by structural recursion on the name, never through `Name.toString`, so that the
kernel decides every check that compares a hypothesis with it: `Name.toString` escapes through a
`partial` function, which neither the kernel nor a proof can unfold, and a `decide +kernel` replay
of a certificate citing `the induction hypothesis for j` stalled there. -/
def motiveHypothesisName : Lean.Name → Lean.Name
  | .anonymous => .str .anonymous "ih"
  | .str p s => .str p ("ih" ++ s)
  | .num p n => .num (.str p "ih") n

namespace Context

/-- The next variable's number. -/
def next (Γ : Context) : Nat := Γ.length

/-- An actual later restatement and its original hypothesis, preserving their source name. -/
def restatement? (Γ : Context) (id : Nat) : Option (Entry × Entry) := do
  let actual ← Γ.find? (fun e => e.id == id && e.kind == .fact)
  let source ← actual.restatedSource?
  let original ← Γ.find? (fun e => e.id == source && e.kind == .fact)
  if original.id < actual.id && original.name == actual.name then some (original, actual)
  else none

/-- `Γ` with a fact named `name` stating `type`. -/
def fact (Γ : Context) (name : Lean.Name) (type : Term) : Context :=
  { name, id := Γ.next, type, kind := .fact } :: Γ

/-- `Γ` with the facts `facts`, named, in order. -/
def withFacts (Γ : Context) : List (Lean.Name × Term) → Context
  | [] => Γ
  | (name, type) :: more => (Γ.fact name type).withFacts more

/-- `Γ` with a variable named `name` of type `type`, introduced alone. -/
def «variable» (Γ : Context) (name : Lean.Name) (type : Term) : Context :=
  { name, id := Γ.next, type, kind := .variable } :: Γ

/-- `Γ` with a variable named `name` of type `type`, other than one `Let` introduces alone. -/
def bound (Γ : Context) (name : Lean.Name) (type : Term) : Context :=
  { name, id := Γ.next, type, kind := .bound } :: Γ

/-- A local value definition, retaining the value the actual kernel `let` binds. -/
def boundValue (Γ : Context) (name : Lean.Name) (type value : Term) : Context :=
  { name, id := Γ.next, type, kind := .bound, metadata := { value? := some value } } :: Γ

/-- A locally defined proof, retaining its exact value rather than only the references in it. -/
def factValue (Γ : Context) (name : Lean.Name) (type value : Term) : Context :=
  { name, id := Γ.next, type, kind := .fact, metadata := { value? := some value } } :: Γ

/-- A named copy of a hypothesis, retaining the source checked by its `Rule.note` row.
It remains a hypothesis in the source context; this metadata does not invent a kernel let. -/
def factAlias (Γ : Context) (name : Lean.Name) (type : Term) (source : Nat) : Context :=
  { name, id := Γ.next, type, kind := .fact, metadata := { aliasOf? := some source } } :: Γ

/-- A claim proved by an existing local hypothesis is an exact copy of that hypothesis.
Other proofs introduce a fresh fact; equality of proposition types alone records no alias. The
entry is the same fact either way, so that what follows it reads its number and kind without
knowing the proof. -/
def factFromProof (Γ : Context) (name : Lean.Name) (type : Term) (proof : Skeleton) : Context :=
  { name, id := Γ.next, type, kind := .fact, metadata := { aliasOf? := proof.hypothesis? } } :: Γ

/-- `Γ` with the entries numbered `ids` gone. Their numbers stay taken, so that the next
variable's number is unchanged. -/
def erase (Γ : Context) (ids : List Nat) : Context :=
  Γ.map fun e => if e.id ∈ ids then { e with kind := .gone } else e

/-- Whether an entry states a fact: a fact, or a definition's equation. -/
def _root_.ArtaSemantics.Entry.isFact (e : Entry) : Bool :=
  e.kind == .fact || e.kind == .definition

/-- The facts of the argument so far: those since the latest variable `Let` introduced alone
, definitions' equations among them. -/
def recent (Γ : Context) : List Entry :=
  (Γ.takeWhile (·.kind != .variable)).filter (·.isFact)

/-- The variables defined since the latest fact, by their numbers: those a sentence that speaks
of the latest fact skips. -/
def definedSince (Γ : Context) : List Nat :=
  (Γ.takeWhile (·.kind != .fact)).filterMap fun e =>
    if e.kind == .definition then
      match e.type.eqLhs? with
      | some (.ref (.fvar id)) => some id
      | _ => none
    else none

/-- Whether `e` is the equation of a definition, `x = v`, the variable `x` numbered `id`. -/
def _root_.ArtaSemantics.Term.definesAs (e : Term) (id : Nat) (v : Term) : Bool :=
  match e with
  | .app (.app (.app (.ref (.const `Eq)) _) (.ref (.fvar i))) w => i == id && w == v
  | _ => false

/-- `Γ` with what a branch of a split binds, from the variable numbered `Γ.next`, each named as
the text names it, `names` in order, or else as the proof does; `definition?`, the variable and
value of the binder just before, if Lean bound it with `let`. A fact that states that
variable's value, `c_def : c = a`, is its definition's equation, as `Let c = a` made it, never
the latest fact. -/
def withBindsAfter (Γ : Context) (definition? : Option (Nat × Term)) :
    List Lean.Name → List Bind → Context
  | _, [] => Γ
  | names, b :: bs =>
    let name := names.headD b.sourceName
    let kind : EntryKind :=
      if b.fact then
        if definition?.any fun (id, v) => b.type.definesAs id v then .definition else .fact
      else .bound
    let entry : Entry :=
      { name, id := Γ.next, type := b.type, kind, induction := b.inductionHypothesis,
        metadata := { value? := b.value?, restated? := b.restated? } }
    withBindsAfter (entry :: Γ) (b.value?.map (Γ.next, ·)) names.tail bs

/-- The name the text gives `value`, which a strong induction's step binds again: the variable
inducted on, as the text names it; or, for an expression whose value the text does not name, the
name the proof gives it (ArtaReader's `induceStrongly`). The text calls the hypothesis `ih`. -/
def inductedName (Γ : Context) (value : Bind) : Term → Lean.Name
  | .ref (.fvar i) => (Γ.find? (·.id == i)).elim value.sourceName (·.name)
  | _ => value.sourceName

/-- `Γ` with what a branch of a split binds (`withBindsAfter`). -/
def withBinds (Γ : Context) (names : List Lean.Name) (binds : List Bind) : Context :=
  Γ.withBindsAfter none names binds

/-- A strong-induction step retains its original expression and bound on its actual hypothesis.
The metadata follows that entry through scope changes and is unavailable once it is erased. -/
def withStrongInduction (Γ : Context) (target : Term) (names : List Lean.Name)
    (value ih : Bind) (binds : List Bind) : Context :=
  (Γ.withBinds names (value :: ih :: binds)).map fun e =>
    if e.id == Γ.next + 1 then
      { e with metadata := { e.metadata with
          strongInduction? := some (target, .ref (.fvar Γ.next)) } }
    else e

/-- The innermost live strong-induction hypothesis, with the expression and bound it records. -/
def strongInduction? (Γ : Context) : Option (Term × Term) :=
  (Γ.find? fun e => e.induction && e.kind != .gone && e.metadata.strongInduction?.isSome).bind
    (·.metadata.strongInduction?)

/-- An expression analysis's internal obtained value and equation reserve their kernel
numbers, but introduce no source names or hypotheses. Its cases bind the visible data. -/
def afterObtain (Γ : Context) (value equation : Bind) : Context :=
  (Γ.withBinds [] [value, equation]).erase [Γ.next, Γ.next + 1]

/-- The latest fact, whatever variables follow it: what `This implies` speaks of. -/
def latestFact? (Γ : Context) : Option Entry :=
  Γ.find? (·.kind == .fact)

/-- What `this` names, in a citation as in a justification: the fact the latest sentence left,
whatever else it is called, but for a sentence's own reason, `reason.1`, which leaves `this`
the fact before the sentence. -/
def thisFact? (Γ : Context) : Option Entry :=
  Γ.find? fun e => e.kind == .fact && e.name != .num `reason 1

/-- The statements of the context's facts, those inspection sees: not definitions' equations,
which are hidden from automation. -/
def facts (Γ : Context) : List Term :=
  (Γ.filter (·.kind == .fact)).map (·.type)

/-- The implication open: the one from the latest condition supposed in scope (ArtaReader's
`openImplication?`). One is concluded before another is supposed, and its supposition is in
scope only within it. -/
def openImplication? (Γ : Context) : Option OpenImplication :=
  (Γ.find? (·.condition?.isSome)).bind (·.condition?)

/-- `Γ` with the supposition `this` of a condition, `Suppose (a) holds`, stating `supposed`, which
opens the implication `o`. -/
def supposeCondition (Γ : Context) (supposed : Term) (o : OpenImplication) : Context :=
  { name := `this, id := Γ.next, type := supposed, kind := .fact, metadata := { condition? := some o } } :: Γ

end Context

/-- What the relation takes on trust: the kernel's equality, inspection's verdict, and the
computations on the text the validator makes again. Each is judged in a context: the term model numbers variables by position, so that one number
names different variables in different branches, and only the context says what `#5` is, its
type, and whether it is a definition, `x = t` its equation, which unfolds it. The context is
the one the relation reads the judgment in, and binds every variable its terms mention. -/
structure Judgments where
  /-- Definitional equality in a context, as the kernel checks it. -/
  conv : Context → Term → Term → Prop
  /-- Definitional equality is reflexive, as the kernel's is: a statement compared with itself
  asks nothing of the kernel. -/
  conv_refl : ∀ Γ a, conv Γ a a
  /-- That a statement is evident in a context: some attempt of inspection closes it within its
  budget, from the context's facts it sees (`Context.facts`: not definitions' equations, hidden
  from automation). A case the proof omits is one whose `False` is evident from its hypotheses. -/
  evident : Context → Term → Prop
  /-- The eliminator ArtaReader applies to a value for its cases (`false`) or an induction on it
  (`true`) when the text cites none: its type's own, as Lean's environment declares it. -/
  eliminator : Context → Term → Bool → Lean.Name
  /-- The recursor of the block of inductive types whose recursor is `r`, for its motive `k`: of
  mutually inductive types, the `k`th type's own, `T.rec`; of a type a nested type nests, the
  auxiliary one Lean declares, `T.rec_1`, as Lean's environment declares them (ArtaReader's
  `Cases.blockRecursors`). -/
  recursor : Context → Lean.Name → Nat → Lean.Name
  /-- That the named definitions unfold `a` to exactly `b`: full `simp` before a case
  analysis, or its deferred operation, which tries `dsimp` first and then `simp`. A proved
  hypothesis restatement may be unused, so the expression judgment is recomputed even
  when that restatement leaves no trace in the proof. -/
  unfolds : Context → List Lean.Name → Term → Term → Prop
  /-- That the context gives `p` with no hypothesis stating it: an instance Lean's instance
  search finds, or a field of a known structure, from the
  context's facts. -/
  given : Context → Term → Prop
  /-- That an operation on facts, `op` with the variables it replaces, by name, and its operands
  (`Applying f to both sides`, `Adding t to both sides`, `Taking x = t in`, `Replacing w with u
  in`), applied to the facts whose proofs are `sources`, derives the fact `fact` by the proof
  `proof`, as ArtaReader's `derive` computes it, by congruence, up to the kernel's equality: a
  computation on the text the validator makes again. The reserved operation
  `Arta.Backward.extensionality`, with no variables or sources and operands `[claim, goal]`,
  instead recomputes the backward extensionality bridge `claim → goal` and compares its exact
  erased proof up to binder names (not equality of proofs by proof irrelevance).
  `Arta.Claims.contradiction`, with no variables or sources, uses its operands as the
  explicitly cited opponents of the latest fact, concludes `False`, and compares the exact
  erased proof returned by the native cited-contradiction closer in the same way. -/
  derives : Context → Lean.Name → List Lean.Name → List Term → List Term → Term → Term → Prop
  /-- The exact identities selected by an implicit operation reference, in source order.
  Ordinary operations use the native bounded equation view; registered phrases select literal
  equations or inequalities, and implicit instantiation selects a fact binding its named variable.
  The text retains that selection rule, so a different rule cannot silently replace it. -/
  latestEquations : Context → List Nat → LatestSelection → Prop
  /-- That a type is a proposition, `τ : Prop`, as Lean's type inference finds it: that what a
  binder of type `τ` binds is a hypothesis, not a value. The judgment is positive: a binder not
  judged a proposition is read as a value, which gives a reading fewer facts, never more. -/
  isProp : Context → Term → Prop
  /-- That the context's facts give the implication `p → q` between two conditions of a result
  that the following are equivalent: a fact states it, or an equivalence of the two, or that
  conditions among them are equivalent or form a chain of implications, or an instance of such a
  fact for every value, as ArtaReader's `Conditions.implications` finds them: a computation on the
  context the validator makes again (`We have shown that (a) ⇒ (b)`). -/
  implication : Context → Term → Term → Prop
  /-- That `conjunction` is the conjunction of the statements of the fields of `result`, a
  structure of propositions, as `Both p q`, as ArtaReader's `structureAsConjunction?` computes it
  from Lean's environment, a computation the validator makes again: what the labels `(a)`, `(b)`
  of its parts name. -/
  fields : Context → Term → Term → Prop
  /-- A conjunction groups each declared introduction premise exactly once. Unlike structure
  fields, named proof headings may group premises and change their order. -/
  premises : Context → Term → Term → Prop := fun _ _ _ => False

/-- The signature: the constants a text may cite. -/
abbrev Signature := List Lean.Name

/-- `X` denotes `r` in `sig` and `Γ`: the latest context entry of that name, unless a
substitution erased it, or else a constant of the signature; `this`, the latest fact, whatever
else it is called (`thisFact?`). The scoping premise a cited name must meet. -/
inductive Denotes (sig : Signature) (Γ : Context) : Lean.Name → Ref → Prop where
  | inContext {x : Lean.Name} {e : Entry} :
      x ≠ `this → Γ.find? (·.name == x) = some e → e.kind ≠ .gone → Denotes sig Γ x (.fvar e.id)
  | inSignature {x : Lean.Name} :
      x ≠ `this → Γ.find? (·.name == x) = none → x ∈ sig → Denotes sig Γ x (.const x)
  | latestFact {e : Entry} : Γ.thisFact? = some e → Denotes sig Γ `this (.fvar e.id)

/-- `x` with `suffix` after its last component, as Lean's `Name.appendAfter` forms it. -/
def appendAfter (x : Lean.Name) (suffix : String) : Lean.Name :=
  match x with
  | .str p s => .str p (s ++ suffix)
  | x => .str x suffix

/-- `x` with `prefix` before its last component, as Lean's `Name.appendBefore` forms it. -/
def appendBefore (x : Lean.Name) («prefix» : String) : Lean.Name :=
  match x with
  | .anonymous => .str .anonymous «prefix»
  | .str p s => .str p («prefix» ++ s)
  | .num p n => .num (.str p «prefix») n

/-- The equation a definition of `x` records, `x_def` (ArtaReader's `defIdent`). -/
def definitionName (x : Lean.Name) : Lean.Name := appendAfter x "_def"

/-- The name of the hypothesis a variable `x` comes with, shown `hx✝` (ArtaReader's
`Preamble.hypothesisName` and `Hygiene.generatedIdent`): one that no source can write, so that a
fact the text calls `hx` is never taken for it. -/
def hypothesisName (x : Lean.Name) : Lean.Name :=
  .num (.str (.str (.str (appendBefore x "h") "_@") "_arta_generated") "_hyg") 0

/-- The latest entry of `Γ` named `x` that a substitution has not erased, as Lean's local context
finds a name. -/
def Context.named? (Γ : Context) (x : Lean.Name) : Option Entry :=
  Γ.find? fun e => e.name == x && e.kind != .gone

/-- The equations by which a book or a library defines a notion `x`, in the order ArtaReader looks
for them (ArtaReader's `resolvedReason?`, `definitionEquationNames`): `x_def`, and `isX_def` for
`IsX`, its last component decapitalized, beside `x` in its namespace. `x` is the constant the
citation resolves to, so `Foo.IsX` gives `Foo.IsX_def` and `Foo.isX_def`, the equations the
elaborator finds for `the definition of IsX` written in namespace `Foo`.

Both are formed by structural recursion, never through `Name.toString`, whose escaping neither
the kernel nor a proof can unfold, so the kernel decides every check that resolves them. -/
def libraryDefinitionNames (x : Lean.Name) : List Lean.Name :=
  [definitionName x, match x with
    | .str p s => .str p (s.decapitalize ++ "_def")
    | x => definitionName x]

/-- What `the definition of x` cites, as ArtaReader's `resolvedReason?` resolves it: for a value the
proof defined, `Define x = t`, its equation `x_def`; failing that, for one introduced with a bound
or its defining property, as the statement's `Let x ∈ S` and `Choose x such that p` do, that
property (`hypothesisName`); failing both, the book's or the library's equation for the notion, the
first of `libraryDefinitionNames`; and failing all, the definition `x` itself, whose equations the
justification must use. -/
inductive DefinitionCited (sig : Signature) (Γ : Context) (x : Lean.Name) : Ref → Prop where
  | equation {e : Entry} :
      Γ.named? (definitionName x) = some e → e.kind = .definition →
      DefinitionCited sig Γ x (.fvar e.id)
  | property {e : Entry} :
      (Γ.named? (definitionName x)).all (·.kind != .definition) = true →
      Γ.named? (hypothesisName x) = some e →
      DefinitionCited sig Γ x (.fvar e.id)
  | library {c : Lean.Name} :
      (Γ.named? (definitionName x)).all (·.kind != .definition) = true →
      Γ.named? (hypothesisName x) = none →
      (libraryDefinitionNames x).find? (· ∈ sig) = some c →
      DefinitionCited sig Γ x (.const c)
  | definition :
      (Γ.named? (definitionName x)).all (·.kind != .definition) = true →
      Γ.named? (hypothesisName x) = none →
      (libraryDefinitionNames x).find? (· ∈ sig) = none → x ∈ sig →
      DefinitionCited sig Γ x (.const x)

/-- What `the definition of x` cites (`DefinitionCited`), in ArtaReader's order: the equation of a
value the proof defined, the defining property of one it introduced, the library's equation, or
the definition itself. -/
def definitionCited? (sig : Signature) (Γ : Context) (x : Lean.Name) : Option Ref :=
  if (Γ.named? (definitionName x)).all (·.kind != .definition) then
    match Γ.named? (hypothesisName x) with
    | some e => some (.fvar e.id)
    | none =>
      match (libraryDefinitionNames x).find? (· ∈ sig) with
      | some c => some (.const c)
      | none => if x ∈ sig then some (.const x) else none
  else
    match Γ.named? (definitionName x) with
    | some e => if e.kind = .definition then some (.fvar e.id) else none
    | none => none

/-- That a claim holds by definition, `By definition, q`, as ArtaReader's `isDefinitional` decides
it: a fact states it, definitions unfolded (not a definition's equation, hidden from it as
from automation); or it is `True`; or it relates two sides equal by definition, an equation or
an equivalence; or it is a conjunction each part of which holds by definition, or a statement
for every value of a variable, or under a hypothesis, that holds by definition for one: the
binder a variable, or, its type a proposition (`Judgments.isProp`), a fact. -/
inductive ByDefinition (J : Judgments) : Context → Term → Prop where
  | fact {Γ : Context} {claim : Term} {e : Entry} :
      e ∈ Γ → e.kind = .fact → J.conv Γ e.type claim → ByDefinition J Γ claim
  | truth {Γ : Context} {claim : Term} :
      J.conv Γ claim (.ref (.const `True)) → ByDefinition J Γ claim
  | equation {Γ : Context} {α a b : Term} : J.conv Γ a b → ByDefinition J Γ (.eq α a b)
  | equivalence {Γ : Context} {a b : Term} :
      J.conv Γ a b → ByDefinition J Γ (.app (.app (.ref (.const `Iff)) a) b)
  | conjunction {Γ : Context} {a b : Term} :
      ByDefinition J Γ a → ByDefinition J Γ b → ByDefinition J Γ (.and a b)
  | everyValue {Γ : Context} {n : Lean.Name} {τ body : Term} :
      ByDefinition J (Γ.bound .anonymous τ) (body.instantiate (.ref (.fvar Γ.next))) →
      ByDefinition J Γ (.pi n τ body)
  | underHypothesis {Γ : Context} {n : Lean.Name} {τ body : Term} :
      J.isProp Γ τ →
      ByDefinition J (Γ.fact .anonymous τ) (body.instantiate (.ref (.fvar Γ.next))) →
      ByDefinition J Γ (.pi n τ body)

/-- Whether a reason cites something, which `Recall` accepts in place of a hypothesis: a
citation of at least one name. A citation of none, `.cited []`, asserts nothing, and so does not
stand in for what `Recall` recalls. -/
def Reason.cites : Reason → Bool
  | .cited (_ :: _) => true
  | _ => false

/-- The latest equation, whatever follows it: what `The equation above implies` speaks of, an
equation or a `≠`, perhaps for every value of some variables (`Term.isEquationBody`). -/
def Context.latestEquation? (Γ : Context) : Option Entry :=
  Γ.find? fun e => e.kind == .fact && e.type.isEquationBody

/-- The references that make a written term a nonempty citation: its head reference, or the
variables of a projection. Compound citation use additionally checks the whole value below. -/
def Term.citedRefs (t : Term) : List Ref :=
  match head t with
  | .ref r => [r]
  | _ => t.fvars.map .fvar
where
  /-- The function a term applies, itself if it applies none. -/
  head : Term → Term
    | .app f _ => head f
    | e => e

/-- Expand local let values and authenticated hypothesis copies in newest-to-oldest order.
Each value or copied hypothesis precedes its own binding; older entries suffice. -/
def Context.expandValues (Γ : Context) (term : Term) : Term :=
  Γ.foldl (init := term) fun result entry => match entry.dependencyValue? with
    | some value => if entry.kind == .gone then result else (result.abstract entry.id).instantiate value
    | none => result

/-- A whole local value occurs directly or through a referenced local let or checked hypothesis
copy. The latter follows exact kernel data, never just a name or proposition type. -/
def Skeleton.usesExpandedValue (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (value : Term) : Bool :=
  let expanded := Γ.expandValues value
  proof.usesValueWith (fun term cited => ArtaSemantics.usesValue aux (Γ.expandValues term) cited)
    aux expanded || Γ.any fun entry => entry.kind != .gone &&
    entry.dependencyValue?.any (fun actual => Γ.expandValues actual == expanded &&
      proof.uses aux (.fvar entry.id))

/-- Use a named local definition or checked copy by its reference or exact value. A projection's
sibling does not count merely because both refer to the same parent hypothesis. -/
def Skeleton.usesCited (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (reference : Ref) : Bool :=
  proof.uses aux reference || match reference with
    -- A definition cited by name or number, `By 1.28`, is used through one of its authenticated
    -- equations, those Lean or ArtaReader generated for it.
    | .const owner => aux.definitionEquations.any fun (definition, equation) =>
      definition == owner && proof.uses aux (.const equation)
    | .fvar id =>
      -- A hypothesis cited is used through an authenticated copy of it (`Entry.aliasOf?`), as
      -- `This contradicts h` uses the latest fact `h` through its copy `this`.
      Γ.any (fun entry => entry.kind != .gone && entry.metadata.aliasOf? == some id &&
        proof.uses aux (.fvar entry.id)) ||
      ((Γ.find? (fun entry => entry.id == id && entry.kind != .gone)).bind Entry.dependencyValue?).any
        (fun value => proof.usesExpandedValue aux Γ value)

/-- A reference citation names its reference; a compound term cites that whole value. This
also covers projections elaborated as applications of functions such as `And.left`. -/
def Skeleton.usesCitedTerm (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (term : Term) : Bool :=
  match term with
  | .ref reference => proof.usesCited aux Γ reference
  | _ => !term.citedRefs.isEmpty && proof.usesExpandedValue aux Γ term

/-- The induction hypotheses belonging to the current written case group. Names retain
identity when a nested split rebinds a hypothesis; availability is checked across that group's
actual continuations, including a branch with no induction hypothesis of its own. -/
structure InductionGroup where
  own : List (Nat × Lean.Name)
  available : Bool
  deriving BEq, DecidableEq, Repr

/-- The group's own hypotheses still in the current context. -/
def InductionGroup.entries (group : InductionGroup) (Γ : Context) : Context :=
  Γ.filter fun e => e.kind != .gone && group.own.any (fun own => own.1 == e.id || own.2 == e.name)

/-- A plural citation uses an own hypothesis when there is one. An empty branch may cite the
same written group only if an induction hypothesis is available in that group. -/
def inductionHypothesesUsed (aux : Auxiliaries) (Γ : Context) (proof : Skeleton)
    (group? : Option InductionGroup) : Bool :=
  match group? with
  | none => Γ.any fun e => e.induction && proof.uses aux (.fvar e.id)
  | some group =>
    let own := group.entries Γ
    if own.isEmpty then group.available else own.any fun e => proof.uses aux (.fvar e.id)

/-- That `p` proves `φ` as a fact of `Γ` proves it, or a conjunct of one: what ArtaReader finds,
where the text writes no justification, as the hypothesis that states a substitution's equation
(`equationFor?`, by `conjunctsOf`): the fact itself, by its variable, a fact of the argument
(never a definition's equation, which automation does not see); or `And.left a b q` or `And.right
a b q` of such a proof `q` of `a ∧ b`; each statement up to the kernel's equality. -/
inductive KnownProof (J : Judgments) (Γ : Context) : Term → Term → Prop where
  | fact {k : Nat} {e : Entry} {φ : Term} :
      Γ.find? (·.id == k) = some e → e.kind = .fact → J.conv Γ e.type φ →
      KnownProof J Γ (.ref (.fvar k)) φ
  | left {a b q φ : Term} :
      KnownProof J Γ q (.and a b) → J.conv Γ a φ →
      KnownProof J Γ (.app (.app (.app (.ref (.const `And.left)) a) b) q) φ
  | right {a b q φ : Term} :
      KnownProof J Γ q (.and a b) → J.conv Γ b φ →
      KnownProof J Γ (.app (.app (.app (.ref (.const `And.right)) a) b) q) φ


/-- What a reason asserts of an obligation, its statement `claim` and its proof, in `Γ`.
A sentence that speaks of the
latest fact skips the definitions made after it, each of which its claim must mention. `cites` says whether the
sentence cites anything. Comparisons are the kernel's (`J.conv`), the transparency at which the
elaborator compared trusted as recorded.

`argument` is the context whose argument so far and latest fact the words `Hence`, `This
implies`, and `That is` speak of: `Γ` itself, except under a claim's binders, where they speak
of the argument the claim is part of, before its binders, as ArtaReader's validator reads them
(`walkClaim`, its `fact?` and `recent` taken before the binders are entered); every other
reason is read within the binders, where the obligation is. -/
def ReasonHolds (J : Judgments) (sig : Signature) (aux : Auxiliaries)
    (Γ argument : Context) (claim : Term) (proof : Skeleton) (cites : Bool)
    (reason : Reason) (group : Option InductionGroup := none) : Prop := match reason with
  | .word .note => True
  | .word .consequence => ∃ e ∈ argument.recent, proof.uses aux (.fvar e.id) = true
  | .word (.latest false) =>
    (∃ e, argument.latestFact? = some e ∧ proof.usesCited aux argument (.fvar e.id) = true) ∧
      ∀ x ∈ argument.definedSince, (claim.refs.contains (.fvar x)) = true
  | .word (.latest true) => ∃ e, Γ.latestEquation? = some e ∧ proof.usesCited aux Γ (.fvar e.id) = true
  | .word .clearly => J.evident Γ claim
  | .word .recall => (∃ e ∈ Γ, e.isFact = true ∧ J.conv Γ e.type claim) ∨ cites = true
  | .word .restatement =>
    (∃ e, argument.latestFact? = some e ∧
      (J.conv Γ e.type claim ∨ ∃ α a b, e.type = .eq α a b ∧ J.conv Γ (.eq α b a) claim)) ∧
      ∀ x ∈ argument.definedSince, (claim.refs.contains (.fvar x)) = true
  | .word .definition => ByDefinition J Γ claim
  | .word .induction => ∃ e ∈ Γ, e.induction = true ∧ proof.uses aux (.fvar e.id) = true
  | .cited xs => ∀ x ∈ xs, match x with
      | .result name => ∃ r, Denotes sig Γ name r ∧ proof.usesCited aux Γ r = true
      | .inductionHypotheses none => inductionHypothesesUsed aux Γ proof group = true
      | .inductionHypotheses (some field) =>
        ∃ e ∈ Γ, e.induction = true ∧ e.name = motiveHypothesisName field ∧
          proof.uses aux (.fvar e.id) = true
      | .definitionOf names =>
        ∀ x ∈ names, ∃ r, DefinitionCited sig Γ x r ∧ proof.usesDefinition aux r = true
      | .term t => proof.usesCitedTerm aux Γ t = true
  | .fact p => (∃ e ∈ Γ, e.isFact = true ∧ proof.uses aux (.fvar e.id) = true ∧
      ∃ part ∈ e.type.parts, J.conv Γ part p) ∨
      ∃ value, KnownProof J Γ value p ∧ proof.usesExpandedValue aux Γ value = true
  | _ => True  -- Operations and unfoldings: their own rows check them

/-- Every reason of `rs` holds of the obligation `claim` and its proof, the argument it speaks of
that of `argument`. -/
def ReasonsHold (J : Judgments) (sig : Signature) (aux : Auxiliaries)
    (Γ argument : Context) (claim : Term) (proof : Skeleton) (rs : List Reason)
    (group : Option InductionGroup := none) : Prop :=
  ∀ r ∈ rs, ReasonHolds J sig aux (group := group) Γ argument claim proof (rs.any Reason.cites) r

/-- Whether a branch binds an induction hypothesis. -/
def Branch.hasInductive : Branch → Bool
  | .mk _ binds _ _ => binds.any (·.inductionHypothesis)

/-- Whether a branch's proof uses one of its induction hypotheses, directly or through its
authenticated administrative argument routes. -/
def Branch.usesInductive (aux : Auxiliaries) (Γ : Context)
    (routes : List ReboundRoute := []) (branch : Nat := 0) : Branch → Bool
  | .mk _ binds _ body =>
    (List.range binds.length).any fun i =>
      (binds[i]?.any (·.inductionHypothesis)) &&
        Skeleton.usesRoutes aux (body.uses aux) routes branch (.fvar (Γ.next + i))

/-- At least one branch consumes an induction hypothesis, following only its own routes. -/
def branchesUseInductive (aux : Auxiliaries) (Γ : Context) (routes : List ReboundRoute)
    (branches : List Branch) : Bool :=
  branches.zipIdx.any fun (body, branch) => body.usesInductive aux Γ routes branch

/-- The eliminator a split applies: the principle the text cites, which must denote, or else
the value's type's own. -/
def EliminatorFor (J : Judgments) (sig : Signature) (Γ : Context) (target : Term)
    (induction : Bool) : Option Cited → Lean.Name → Prop
  | none, e => e = J.eliminator Γ target induction
  | some (.result p), e => e = p ∧ Denotes sig Γ p (.const p)
  | some _, _ => False

/-- The principle an induction the text states uses, as `EliminatorFor` reads it: none, the
type's own, for structural induction; the one it cites (`using P`); none for induction along a
relation, which is not by an eliminator of cases. -/
def Principle.cited? : Principle → Option (Option Cited)
  | .structural => some none
  | .named p _ => some (some p)
  | .along _ _ => none

/-- The values an induction is on after the first, as the text names them: those of a cited
principle that takes several targets (`on x, y and z using P`); none otherwise. -/
def Principle.further : Principle → List Term
  | .named _ further => further
  | _ => []

/-- The `k + 1` targets a split's marker records, in order: the value itself, for `k = 0`; for
several, the nested pairs of them, `⟨x, ⟨y, z⟩⟩`, as ArtaReader's elaborator records the targets of a
principle applied to several (`PProd.mk`, whose types are the pairs' own). -/
def Term.targets : Nat → Term → Option (List Term)
  | 0, t => some [t]
  | k + 1, .app (.app (.app (.app (.ref (.const `PProd.mk)) _) _) a) b =>
    (Term.targets k b).map (a :: ·)
  | _ + 1, _ => none

/-- What an induction's text says it is on, `x` and the further values `further`, against the
targets the split's marker records (`Term.targets`): each value the text writes, as the proof
records it, in order; none if the proof records another number of them. -/
def targetStatements (Γ : Context) (x : Term) (further : List Term) (target : Term) :
    Option (List (Context × Term × Term)) :=
  (target.targets further.length).bind fun ts =>
    if ts.length = further.length + 1 then
      some (((x :: further).zip ts).map fun (a, b) => (Γ, a, b))
    else none

/-- What a simultaneous induction's head says it is on, against the target its split records: a
variable named so, by its type's own recursor, the target the variable; or the values a principle
the text cites is applied to (`Inducted.principle`), as an induction's targets are read
(`targetStatements`). The value it generalizes what depends on, the statements the step makes of
them, and the principle cited, if any; none for the judgments of `simultaneousParts`. -/
def Inducted.reading? (Γ : Context) (target : Term) :
    Inducted → Option (Term × List (Context × Term × Term) × Option Cited)
  | .named on => (Γ.named? on).map fun e =>
    (.ref (.fvar e.id), [(Γ, .ref (.fvar e.id), target)], none)
  | .principle x further c => (targetStatements Γ x further target).map fun st => (x, st, some c)
  | .derivations _ => none

/-- The definition the context states of its variable `id`, `x_def : x = v` (`definitionEntry`):
its value `v`. -/
def Context.definitionOf? (Γ : Context) (id : Nat) : Option Term :=
  Γ.findSome? fun e =>
    if e.kind == .definition then
      match e.type with
      | .app (.app (.app (.ref (.const `Eq)) _) (.ref (.fvar x))) v => if x == id then some v else none
      | _ => none
    else none

/-- The value `t` with each variable of the context that a definition defines replaced by its
definition (`Context.definitionOf?`): what a split on a defined variable splits, as the kernel sees
through Lean's `let`, which `Define x = t` is. -/
def Context.unfoldDefined (Γ : Context) (t : Term) : Term :=
  t.fvars.eraseDups.foldl (fun t id =>
    match Γ.definitionOf? id with
    | some v => (t.abstract id).instantiate v
    | none => t) t

/-- What a split may generalize, as the text says (`, for every y and z`), ArtaReader's
validator's `checkGeneralized`: each variable it reverts, `erased` but the value split on,
`target`, is one the text names, one the text's value `on` mentions, a variable appearing
freely in the eliminated value's type, or one whose statement depends on the value, on what its
type is indexed by, or on another variable reverted, as Lean reverts with a variable what depends on it,
or states the value itself with the variables a definition defines unfolded, as Lean's `let`
lets a split on a defined variable take apart what is stated of its definition
(`Context.unfoldDefined`); and each name the text gives is a variable the split reverts. Otherwise the induction hypothesis would hold for more, or for less, than the
text says. What the value's type is indexed by is read from the context's statement of the value,
when it is a variable. -/
def Generalizes (Γ : Context) (on target : Term) (named : List Lean.Name) (erased : List Nat) :
    Prop :=
  let indices := (Γ.filter fun e => e.id ∈ target.fvars).flatMap (·.type.fvars)
  let sources : List Nat := target.fvars ++ indices ++ erased
  (∀ x ∈ named, ∃ e ∈ Γ, e.name = x ∧ e.id ∈ erased) ∧
    ∀ e ∈ Γ, e.id ∈ erased → e.id ∉ target.fvars →
      e.name ∈ named ∨ e.id ∈ (on.fvars ++ indices) ∨
        (∃ i ∈ e.type.fvars, i ∈ sources) ∨
        e.type.containsValue (Γ.unfoldDefined target) = true

/-- The latest `k` equations of the context, earliest first: what `the equation above` and `these
two equations` speak of (ArtaReader's `latestEquations`), never a definition's equation. -/
def Context.latestEquations (Γ : Context) (k : Nat) : List Entry :=
  ((Γ.filter fun e => e.kind == .fact && e.type.isEq).take k).reverse

/-- The selected identities, resolved only to actual facts of this context.
The judgment `latestEquations` authenticates their exact selection independently. -/
def Context.equationsAt (Γ : Context) (ids : List Nat) : List Entry :=
  ids.filterMap fun id => Γ.find? fun e => e.id == id && e.kind == .fact

/-- The supplied selection, or the syntactic candidates used by older certificates.
Both paths require independent authentication before acceptance. -/
def Context.equationIds (Γ : Context) (count : Nat) (supplied? : Option (List Nat)) : List Nat :=
  supplied?.getD ((Γ.latestEquations count).map (·.id))

/-- The facts an operation operates on, by their proofs, as the text names them: a fact or a
result it names, which must denote; a fact it writes as a term, `‹p›` or `ha.2`, that term, as
its slot elaborates it; or, as `none`, the equation above, the latest equations `latest` taken in
order. -/
inductive OperatedOn (sig : Signature) (Γ : Context) :
    List (Option Cited) → List Entry → List Term → Prop where
  | nil : OperatedOn sig Γ [] [] []
  | named {x : Lean.Name} {r : Ref} {on : List (Option Cited)} {latest : List Entry}
      {sources : List Term} :
      Denotes sig Γ x r → OperatedOn sig Γ on latest sources →
      OperatedOn sig Γ (some (.result x) :: on) latest (.ref r :: sources)
  | term {t : Term} {on : List (Option Cited)} {latest : List Entry} {sources : List Term} :
      OperatedOn sig Γ on latest sources →
      OperatedOn sig Γ (some (.term t) :: on) latest (t :: sources)
  | latest {e : Entry} {on : List (Option Cited)} {latest : List Entry} {sources : List Term} :
      OperatedOn sig Γ on latest sources →
      OperatedOn sig Γ (none :: on) (e :: latest) (.ref (.fvar e.id) :: sources)

/-- The variable a term is, if it is one. -/
def Term.variable? : Term → Option Nat
  | .ref (.fvar i) => some i
  | _ => none

/-- The facts an operation hides from its claim's justification, by number: those of the facts
it operates on that are variables of the context, a hypothesis named or the equation above, as
ArtaReader's `elabOperation` hides them; a fact written as a term, `ha.2`, hides nothing. -/
def hiddenBy (sources : List Term) : List Nat :=
  sources.filterMap Term.variable?

/-- The type a binding writes for its `i`th name, if any: the one type of `x, y : τ`, or the
name's own of `(x : α) (y : β)`. -/
def Binders.typeAt (xs : Binders) (i : Nat) : Option Term :=
  match xs.types with
  | .none | .noun .. => none
  | .shared τ => some τ
  | .each τs => τs[i]?

/-- The variables numbered `first`, `first + 1`, …, `n` of them, as terms. -/
def variablesFrom (first n : Nat) : List Term :=
  (List.range n).map fun i => .ref (.fvar (first + i))

/-- What a binding's written types state of the types `bound` its names are bound at, in order,
the names the variables numbered from `first`: the one type of `x, y : τ` is each's, and each of
`(x : α) (y : β)` its own name's, which may name those before it, as `n : ℕ and k : Fin n` does. -/
def Binders.typeStatements (xs : Binders) (first : Nat) (bound : List Term) : List (Term × Term) :=
  match xs.types with
  | .none | .noun .. => []
  | .shared τ => bound.map (τ, ·)
  | .each τs => (τs.zip bound).zipIdx.map fun ((τ, type), i) =>
      (τ.instantiateAll (variablesFrom first i), type)

/-- The written types of a binding's names after its first. -/
def BinderTypes.tail : BinderTypes → BinderTypes
  | .each τs => .each τs.tail
  | t => t

/-- What a claim's binding states of its names together, which its proof's one hypothesis states:
the property its bound implies and the further property after the bound, `x ∈ S ∧ q` for `If x ∈
S ∧ q` with `S` a set, as ArtaReader supposes it; either alone, `q` for `If x ∈ T ∧ q` with `T` a
type, over which ArtaReader ranges `x`, supposing `q`; or none. -/
def Binders.hypothesis? (xs : Binders) : Option Term :=
  match xs.property?, xs.further? with
  | some p, some q => some (.and p q)
  | some p, none => some p
  | none, q? => q?

/-- The supposition of `Let x, y be such that p`, a binding with a property but neither a bound
nor a written type: `p`, under one binder for each name, the first outermost, which the binding
supposes once its names are introduced, as `Let x, y. Suppose p.`. None for a
binding whose property its bound implies, as `Let x ∈ S`. -/
def Binders.supposition? (xs : Binders) : Option Term :=
  match xs.bound?, xs.types with
  | none, .none => xs.property?
  | _, _ => none

/-- The assertions of an induction's generalized binders, read against the variables already
in scope. Plain names add no assertions. A bound's property is stated of each name separately;
its further condition is stated of all the names together. -/
def Binders.generalizedData? (Γ : Context) (xs : Binders) :
    Option (List (Term × Term) × List Term) := do
  if xs == { names := xs.names } then return ([], [])
  if xs.names.isEmpty && xs.types != .none then none else pure ()
  if (match xs.types with | .each types => types.length != xs.names.length | _ => false) then
    none else pure ()
  if xs.bound?.isSome && xs.property?.isNone && xs.asType?.isNone then none else pure ()
  if (match xs.types with | .noun .. => true | _ => false) && xs.property?.isNone then none
    else pure ()
  let entries ← xs.names.mapM fun name => Γ.find? fun e => e.name == name && e.kind != .gone
  let types := (entries.zipIdx).flatMap fun (e, i) =>
    ((xs.typeAt i).toList ++ (if xs.property?.isNone then xs.asType?.toList else [])).map (·, e.type)
  let properties := if entries.isEmpty then xs.property?.toList else
    entries.flatMap fun e => xs.property?.toList.map (·.instantiate (.ref (.fvar e.id)))
  let values := entries.map fun e => Term.ref (.fvar e.id)
  return (types, (properties ++ xs.further?.toList.map (·.instantiateAll values)).eraseDups)

/-- Every written generalized domain agrees with its scoped variable, and every written
condition is known by inspection in that same scope. -/
def GeneralizedBinders (J : Judgments) (Γ : Context) (xs : Binders) : Prop :=
  ∃ types properties, xs.generalizedData? Γ = some (types, properties) ∧
    (∀ pair ∈ types, J.conv Γ pair.1 pair.2) ∧ ∀ p ∈ properties, J.evident Γ p

/-- What a binding states of a variable `Rule.let` introduces at `type`, with no hypothesis: a
written type is the type and states no property; a bound read as a type (`Let x ∈ S` for the
goal `∀ x : ↥S, …`) is the type; and a binding with neither states nothing, or the supposition
that follows its names (`Binders.supposition?`). -/
def BindsAlone (J : Judgments) (Γ : Context) (xs : Binders) (type : Term) : Prop :=
  match xs.typeAt 0, xs.asType? with
  | some τ, _ => J.conv Γ τ type ∧ xs.property? = none
  | none, some σ => J.conv Γ σ type
  | none, none => xs.property? = xs.supposition?

/-- What a binding states of a variable `x` that `Rule.letSuch` introduces in `Γ` at `type`, with
the hypothesis `property`: the written type, if any, is the type, and the stated property, at
the variable, is the hypothesis, compared where the variable is bound. A binding whose property is
a supposition (`Binders.supposition?`) introduces no hypothesis with its variable. -/
def BindsWith (J : Judgments) (Γ : Context) (x : Lean.Name) (xs : Binders) (type property : Term) :
    Prop :=
  xs.supposition? = none ∧ (∀ τ, xs.typeAt 0 = some τ → J.conv Γ τ type) ∧
    ∃ p, xs.property? = some p ∧
      J.conv (Γ.bound x type) (p.instantiate (.ref (.fvar Γ.next))) property

/-- A claim sentence of one link, `reasons φ`, with the obligation `ob` discharged by `d`, and
the ending `e`. -/
abbrev claimSentence (reasons : List Reason) (φ : Term) (ob : List Reason) (d : Discharge)
    (ending? : Option Ending) : Sentence :=
  .mk [] none reasons (.claim (.mk { names := [] } [.mk none φ none (.mk ob d)] ending? [])) []

/-- A sentence with nothing but its reasons and its move. -/
abbrev moveSentence (reasons : List Reason) (m : Move) : Sentence := .mk [] none reasons m []

/-- `Case c x y` and its block. -/
abbrev caseSentence (c : Lean.Name) (names : List Lean.Name) (label? : Option Label)
    (premises : List (Option Label × Term)) (body : Text) : Sentence :=
  moveSentence [] (.split (.case (some c) names label? premises body))

/-- `This completes the proof`. -/
abbrev completesSentence : Sentence := moveSentence [] (.close (.completing .proof) none)

/-- The binding of `more`, the names after the first, once the first is introduced as the variable
`v`: their written types, and their supposition or further property at `v`. -/
def Binders.afterFirst (xs : Binders) (v : Term) (more : List Lean.Name) : Binders :=
  { xs with names := more, types := xs.types.tail,
            property? := (xs.supposition?.map (Term.instantiateAt v more.length)).or xs.property?,
            further? := xs.further?.map (Term.instantiateAt v more.length) }

/-- What is left of `Let x, y, …` once `x` is introduced as the variable `v`: `Let y, …`, its
supposition, if any, at `v`; after the last name, the supposition, `Suppose p`,
or its further property after a bound or type, or nothing. A well-formed introduction has
at most one of these suppositions. -/
def introduceRest (xs : Binders) (v : Term) (more : List Lean.Name) (text : Text) : Text :=
  if more = [] then
    match xs.further?.or xs.supposition? with
    | some p => moveSentence [] (.suppose (Term.instantiateAt v 0 p) .plain) :: text
    | none => text
  else moveSentence [] (.bind (xs.afterFirst v more) none) :: text

/-- A formula stored under a claim's named variables, instantiated in their numbered context.
The hypothesis introduced after those names is not an extra abstraction in the source formula. -/
def Binders.instantiate (xs : Binders) (first : Nat) (formula : Term) : Term :=
  formula.instantiateAll (variablesFrom first xs.names.length)

/-- A term citation under a claim's named variables. Named citations keep their names. -/
def Cited.instantiate (xs : Binders) (first : Nat) : Cited → Cited
  | .term t => .term (xs.instantiate first t)
  | other => other

/-- The formulas within a reason, interpreted under the claim's named variables. -/
def Reason.instantiate (xs : Binders) (first : Nat) : Reason → Reason
  | .fact p => .fact (xs.instantiate first p)
  | .cited citations => .cited (citations.map (Cited.instantiate xs first))
  | .derived op names operands sources selection => .derived op names
      (operands.map (xs.instantiate first))
      (sources.map (Option.map (Cited.instantiate xs first))) selection
  | reason => reason

/-- Interpret a link's source formulas under the claim's variables, preserving its written
justification exactly. The checker still compares that justification with its kernel leaf. -/
def Link.instantiate (xs : Binders) (first : Nat) : Link → Link
  | .mk relation statement witness (.mk reasons discharge) =>
    .mk relation (xs.instantiate first statement)
      (witness.map fun (name, value) => (name, xs.instantiate first value))
      (.mk (reasons.map (Reason.instantiate xs first)) discharge)

/-- The body of `n` leading binders of `e`, `∀`s, or `let`s where a definition is reverted, under
them. -/
def Term.bindersBody? : Nat → Term → Option Term
  | 0, e => some e
  | n + 1, .pi _ _ body | n + 1, .letE _ _ _ body => body.bindersBody? n
  | _ + 1, _ => none

/-- The goal of `wlog`'s branch, under the `n` variables it binds again, numbered from `first`
(what Mathlib's `wlog` reverts of the context, then the supposition): the statement the
reduction's first premise generalizes, `∀ xs, p → G`, a definition reverted as a `let`, at those
variables. -/
def wlogGoal (reductionGoal : Term) (first n : Nat) : Option Term :=
  match reductionGoal with
  | .pi _ symmetry _ => (symmetry.bindersBody? n).map (·.instantiateAll (variablesFrom first n))
  | _ => none

/-- The reduction assumes the negation of the written supposition in the original context.
It may not depend on the preceding symmetry proof's bound variable. -/
def wlogReductionHypothesis? : Term → Option Term
  | .pi _ _ (.pi _ hypothesis _) => if hypothesis.closed then some hypothesis else none
  | _ => none

/-- The binders of a claim's statement `claim` for the names `names` and, if `hypothesis`, one
more: what its proof binds, read off the statement, and the statement's conclusion within
them. Each name is a variable, of the type its binder gives at the variables before it; the
hypothesis, after them, is named `this`, as `If p, then q` names it; the variables are numbered
from `first`, `vs` those bound so far. None if the statement has fewer binders. -/
def underClaimFrom (first : Nat) (hypothesis : Bool) :
    List Lean.Name → List Term → Term → Option (List Bind × Term)
  | x :: more, vs, .pi _ τ body =>
    (underClaimFrom first hypothesis more (vs ++ [.ref (.fvar (first + vs.length))]) body).map
      fun (binds, conclusion) => (⟨x, τ.instantiateAll vs, false, false, none⟩ :: binds, conclusion)
  | _ :: _, _, _ => none
  | [], vs, e =>
    if hypothesis then
      match e with
      | .pi _ h body => some ([⟨`this, h.instantiateAll vs, true, false, none⟩],
          body.instantiateAll (vs ++ [.ref (.fvar (first + vs.length))]))
      | _ => none
    else some ([], e.instantiateAll vs)

/-- What a claim `claim` under the binders `xs` binds, as its proof records them, the context's
next variable numbered `first`, and its conclusion within them (`underClaimFrom`): a claim under
several variables, `If x ∈ S ∧ y ∈ T, then q`, `If u, w ∈ V, then q`, `q for every v ∈ V`, is a
statement `∀ x₁ … xₙ, p → q`, one binder for each name and one for the hypothesis its property
states, as ArtaReader's elaborator builds it (`proveIfClaim`) and its validator reads it
(`walkClaim`, `forallBoundedTelescope` over the names and the hypothesis). -/
def underClaim (xs : Binders) (first : Nat) (claim : Term) : Option (List Bind × Term) :=
  underClaimFrom first xs.hypothesis?.isSome xs.names [] claim

/-- What a claim's binders `xs` state of what its proof binds, `binds`, the first variable
numbered `first`: each variable's type is the type the text writes, if it writes one, and the
bound's set as a type, if the bound states no property of the names, as ArtaReader's validator
compares the type of the variable; and the hypothesis is what the binding states of the names
(`Binders.hypothesis?`) at the variables (`If x ∈ S ∧ y ∈ T`, `If u, w ∈ U` for a set,
elaborated as `u ∈ U ∧ w ∈ U`, and `If k ∈ Fin n ∧ q`, `q`). -/
def underStatements (xs : Binders) (first : Nat) (binds : List Bind) : List (Term × Term) :=
  let types := (binds.filter (!·.fact)).map (·.type)
  xs.typeStatements first types ++
    (match xs.property?, xs.asType? with
      | none, some σ => types.map (σ, ·)
      | _, _ => []) ++
    match xs.hypothesis?, binds.find? (·.fact) with
    | some p, some h => [(p.instantiateAll (variablesFrom first xs.names.length), h.type)]
    | _, _ => []

/-- The witnesses after the first that `Choose x, y such that p` chooses, in turn, `Rule.choose`
once for each, as ArtaReader's validator walks them (`walkChooseWith`): each proves its existential
by the property the choice before it left, `rest.1`, the latest fact, and the last property is
named `h` (`hx`, after the first witness). What the choices leave is named `rest.1`, as a
sentence's own reason is `reason.1`, a name no source can write, so that a witness the text calls
`rest` is denoted by its own name, not by what remains (ArtaReader's `Hygiene.choiceRemainderName`).
From the context `Γ` after the choice before, and its property `property`: the context after them
all, their domains, the last property, and the proof after them. -/
def chooseRest (h : Lean.Name) : Context → Term → List Lean.Name → Skeleton →
    Option (Context × List Term × Term × Skeleton)
  | Γ, property, [], body => some (Γ, [], property, body)
  | Γ, _, y :: ys, .choose domain property _ (.leaf (.ref (.fvar r))) body =>
    if r + 1 = Γ.next then
      (chooseRest h ((Γ.bound y domain).fact (if ys.isEmpty then h else .num `rest 1) property) property
        ys body).map fun (Γ', domains, last, rest) => (Γ', domain :: domains, last, rest)
    else none
  | _, _, _ :: _, _ => none

/-- The witnesses of a choice, numbered from `first`, each followed by the property it leaves. -/
def chosenVariables (first n : Nat) : List Term :=
  (List.range n).map fun i => .ref (.fvar (first + 2 * i))

/-- A choice's written domains, compared with each actual choice. An individual type is
under the earlier witnesses; a shared type or a type-valued range is outside them all. -/
def Binders.choiceTypeStatements (xs : Binders) (first : Nat) (domains : List Term) :
    List (Term × Term) :=
  let written := match xs.types with
    | .none | .noun .. => []
    | .shared type => domains.map (type, ·)
    | .each types => (types.zip domains).zipIdx.map fun ((type, domain), i) =>
        (type.instantiateAll (chosenVariables first i), domain)
  written ++ xs.asType?.toList.flatMap fun type => domains.map (type, ·)

/-- The elements of a list literal, `[x, y, z]`, as Lean writes it, `List.cons α x (List.cons α
y …)` (ArtaReader's `listElements?`). -/
def Term.listElements? : Term → Option (List Term)
  | .app (.app (.app (.ref (.const `List.cons)) _) x) rest => rest.listElements?.map (x :: ·)
  | .app (.ref (.const `List.nil)) _ => some []
  | _ => none

/-- The name of the result that conditions are equivalent, `Arta.Equivalent`, or that they form
a chain of implications, `Arta.Implications`. -/
def conditionsName (equivalence : Bool) : Lean.Name :=
  if equivalence then `Arta.Equivalent else `Arta.Implications

/-- The result that the conditions `list` are equivalent, or form a chain of implications. -/
def Term.conditionsGoal (equivalence : Bool) (list : Term) : Term :=
  .app (.ref (.const (conditionsName equivalence))) list

/-- The conditions of a goal that they are equivalent or form a chain of implications: the list,
and its elements (ArtaReader's `conditionsOf?`). -/
def Term.conditions? : Term → Option (Term × List Term)
  | .app (.ref (.const q)) list =>
    if q == conditionsName true || q == conditionsName false then
      list.listElements?.map (list, ·)
    else none
  | _ => none

/-- The index, from 0, of the condition a label names, `(a)` the first: a condition's label is a
lowercase letter (ArtaReader's `labelIndex`). -/
def Label.conditionIndex? : Label → Option Nat
  | .condition c => if c.isLower then some (c.toNat - 'a'.toNat) else none
  | _ => none

/-- The condition, among `conditions`, that a supposition in a result that the following are
equivalent supposes, the proof supposing `supposed`: the one its label names, `Suppose (a) holds`;
or, for a supposition written as its formula, `Suppose p`, `First suppose p`, `Conversely, suppose
p` (ArtaReader's `conditionOfFormula?`), the first the proof supposes, as ArtaReader supposes the first
condition the formula states. A supposition of any other kind supposes none. -/
def Supposition.conditionIndex? (conditions : List Term) (supposed : Term) :
    Supposition → Option Nat
  | .condition l => l.conditionIndex?
  | .plain | .direction _ => conditions.findIdx? (· == supposed)
  | _ => none

/-- The conditions of the list literal `list` that the labels name, in order; none if one names
none of them. -/
def Term.conditionsNamed (list : Term) (labels : List Label) : Option (List Term) :=
  list.listElements?.bind fun conditions =>
    labels.mapM fun l => l.conditionIndex?.bind (conditions[·]?)

/-- What the ending of `We have shown that …` states: `, which shows that S`, that `S` is the
goal; `, completing the proof`, nothing it compares. -/
def ShownEnding.statements (G : Term) : Option ShownEnding → List (Term × Term)
  | some (.shows S) => [(S, G)]
  | _ => []

/-- A term as its head and its arguments, in order. -/
def Term.appSpine : Term → Term × List Term
  | .app f a => (f.appSpine.1, f.appSpine.2 ++ [a])
  | e => (e, [])

/-- Whether `e`, under the binder of an existential's variable, is a binder predicate on that
variable, the bound variable 0, as `∃ x > 0, P` writes `x > 0` (ArtaReader's `isBinderPredicate`):
an order relation or `≠` with the variable on either side, `x > 0` or `0 < x`; or `∈`, `∉`,
`⊆`, `⊂`, `⊇`, or `⊃` with the variable on the left, `x ∈ S` the collection first. The form alone, nothing unfolded. -/
def Term.isBinderPredicate (e : Term) : Bool :=
  let isVar (t? : Option Term) : Bool := t? == some (.bvar 0)
  let membership (e : Term) : Bool :=
    match e.appSpine with
    | (.ref (.const `Membership.mem), args) => args.length == 5 && isVar args.getLast?
    | _ => false
  match e.appSpine with
  | (.ref (.const c), args) =>
    if c == `GT.gt || c == `GE.ge || c == `LT.lt || c == `LE.le then
      args.length == 4 && (isVar args[2]? || isVar args[3]?)
    else if c == `Ne then args.length == 3 && (isVar args[1]? || isVar args[2]?)
    else if c == `HasSubset.Subset || c == `HasSSubset.SSubset || c == `Superset ||
        c == `SSuperset then
      args.length == 4 && isVar args[2]?
    else if c == `Membership.mem then membership e
    else if c == `Not then
      match args with
      | [a] => membership a
      | _ => false
    else false
  | _ => false

/-- The bound of a property `p`, a function of a variable: where `p`'s body is a conjunction whose
first part is a binder predicate on the variable (`isBinderPredicate`), as Lean writes `∃ C > 0,
q` as `∃ C, C > 0 ∧ q`, that part and the rest, each a body under the variable's binder; none
otherwise (ArtaReader's `existentialBound?`). Nothing is unfolded: a bound is what is written. -/
def Term.propertyBound? : Term → Option (Term × Term)
  | .lam _ _ (.app (.app (.ref (.const `And)) bound) rest) =>
    if bound.isBinderPredicate then some (bound, rest) else none
  | _ => none

/-- The bound of a goal's existential, `∃ x, R x ∧ P x` (`∃ x > 0, P x`): its property's
(`propertyBound?`); none for any other goal (ArtaReader's `takeWitness`). -/
def Term.existentialBound? : Term → Option (Term × Term)
  | .app (.app (.ref (.const `Exists)) _) p => p.propertyBound?
  | _ => none

/-- The bound of a goal that there is a unique value with a property, `∃! x, p x` (`∃! x > 0, P
x`), or the same spelled out, `∃ x, p x ∧ ∀ y, p y → y = x`, the latter's `p` read from its first
part: the property's (`propertyBound?`); none for any other goal (ArtaReader's `uniqueProperty?`,
`takeUniqueBound`). -/
def Term.uniqueBound? : Term → Option (Term × Term)
  | .app (.app (.ref (.const `ExistsUnique)) _) p => p.propertyBound?
  | .app (.app (.ref (.const `Exists)) _)
      (.lam n τ (.app (.app (.ref (.const `And)) property) _)) =>
    (Term.lam n τ property).propertyBound?
  | _ => none

/-- The witnesses of `Take t, u, …` in turn, from the goal `G` (ArtaReader's `walkTake`): each
compared with the witness the proof supplies, and each existential that bounds its variable taken
by `Rule.takeBounded`, its bound at the witness compared with the one the proof records and an
obligation, any other by `Rule.take`; then the goal and the proof after the last. -/
def takeChain : Term → List Term → Skeleton →
    Option (List (Term × Term) × List (Term × Skeleton) × Term × Skeleton)
  | G, [], body => some ([], [], G, body)
  | G, t :: ts, .take value instantiated body none =>
    if G.existentialBound?.isNone then
      (takeChain instantiated ts body).map fun (st, bs, g, b) => ((t, value) :: st, bs, g, b)
    else none
  | G, t :: ts, .takeBounded value bound instantiated boundProof body none =>
    match G.existentialBound? with
    | some (b, _) =>
      (takeChain instantiated ts body).map fun (st, bs, g, p) =>
        ((t, value) :: (b.instantiate value, bound) :: st, (bound, boundProof) :: bs, g, p)
    | none => none
  | _, _ :: _, _ => none


/-- The sentence `s` with its first consequence split off, and that consequence as the claim after
it, whose reasons include that it follows from the latest fact. A remark includes its written
consequences, so each keeps the aside frame while retaining that dependency. A fact's label
names what the whole sentence leaves, so it follows the consequences to their final claim;
a part's label stays on the first move. -/
def Sentence.splitConsequence : Sentence → Option (Sentence × Sentence)
  | .mk frames lead reasons m (.mk cReasons chain :: cs) =>
    some (.mk (frames.filter fun
        | .label (.fact _) | .label (.display _) => false
        | _ => true) lead reasons m [],
      .mk (frames.filter fun
        | .aside | .label (.fact _) | .label (.display _) => true
        | _ => false) none
        (.word (.latest false) :: cReasons) (.claim chain) cs)
  | _ => none

/-! ## What a step asserts

Every rule of the relation has premises of five kinds: the text's statements are the proof's; each obligation is discharged as the text
says and its proof meets its reasons; the proofs that must use something do; and each
continuation corresponds. So the relation is one rule, `Corr.step`, over a table, `Matches`,
whose rows say, for each move and each shape of proof it can have, what the step asserts, as a
`Step`, and what else must hold, as the row's own premises. -/

/-! ## Blocks a replay may name

`Similarly, q` gives again the argument of a block of the proof (ArtaReader's `ArtaReader/Blocks.lean`):
a claim's, `We claim that p` with its block; a case's, `Case p` with its block; a part's, from `(a)`
to the next part's label. ArtaReader finds the block by where the blocks are in the source
(`Blocks.find?`): the one whose text ends just before the sentence's line at its level, or, if the
sentence is the first of a block, the one that ends so before that block opens; or, for `As in
(A)`, the latest labeled so. The relation reads the same choice from the text's structure: what
the walk has completed so far that a replay may name, `Replayable`, is handed from each step to
the steps after it, as the rows say. -/

/-- A block of the proof, as a replay reads it: the label or number that names it, `(A)`,
`(6.3)`, or a part's letter, if any; the context its sentences began in; and its sentences. -/
structure Block where
  label? : Option Lean.Name
  ctx : Context
  text : Text

/-- What a replay may name where a text begins: the block just completed before it at its level,
if one ends just before it, which `Similarly` and `By symmetry` replay; and the labeled blocks the
walk has completed before it, at its level or an enclosing one, latest first, which `As in (A)`
and `By the argument for 6.3` name. A proof's text begins with neither.

It also says how many goals of the whole proof are open outside the text, which the sentences
after it prove: those the steps around it leave beside it, a later case, a later part, the rest
after a claim's block, one for each continuation after the text but those the implications shown
close (`Skeleton.goals`). ArtaReader's validator counts them too (`openGoals`, its walk's pending
goals and `Scope.goalsOutside`), the parts after a part as the one goal of their conjunction, so
that the counts may differ, but whether none is open, or none but those outside an implication,
each count says alike, but for one case: a later part, case, or rest that the implications shown
close, which ArtaReader counts unless it is the rest after an implication, and the relation never.
A sentence that says the proof is complete speaks of the whole proof
, so that it closes the proof only where none is open outside its text, in a case
split only in the last case; and so does the end of an implication between conditions, of the
whole proof of the implication (F22). A proof's text has none outside it. -/
structure Replayable where
  previous? : Option Block := none
  labeled : List Block := []
  outside : Nat := 0
  inductionGroup? : Option InductionGroup := none
  /-- The current part's label and the goals outside that part when it began. -/
  part? : Option (Char × Nat) := none

/-- A completion closes the whole proof, or exactly the named part with no goals left inside it. -/
def Replayable.completionAllowed (R : Replayable) : Completed → Bool
  | .proof => R.outside == 0
  | .part (.part c) => R.part? == some (c, R.outside)
  | _ => false

/-! ## Where the relation reads a sentence

The checker reports where it read each sentence, so that
the round trip elaborates each of its formulas in the context the relation read it in. A sentence
is named by its path through the text's blocks, and a block by its slot in its sentence: each
place a sentence has for a block, every obligation's discharge, in the order the printer writes
them, and a case's body (`Sentence.slots`). The relation records, for each obligation, which slot
of its step's sentence discharges it, and for each continuation, where its text is in the step's
(`Place`): what the reading of a derivation (`ArtaSemantics.Readings`) follows from sentence
to sentence. These records are read nowhere else: `CorrAt` is unchanged by them. -/

/-- The block a discharge is, if it is one. -/
def Discharge.block? : Discharge → Option Text
  | .block body => some body
  | _ => none

/-- How a link's obligation is discharged. -/
def Link.discharge : Link → Discharge
  | .mk _ _ _ (.mk _ d) => d

/-- The slots of an ending, if any: a contradiction's discharge. -/
def Ending.slots? : Option Ending → List (Option Text)
  | some (.contradiction _ (.mk _ d)) => [d.block?]
  | _ => []

mutual

/-- The slots of a chain: each link's discharge, then its ending's, then its consequences'. -/
def Chain.slots : Chain → List (Option Text)
  | .mk _ links ending? cs =>
    links.map (·.discharge.block?) ++ Ending.slots? ending? ++ Consequence.slotsAll cs

/-- The slots of consequences, in order. -/
def Consequence.slotsAll : List Consequence → List (Option Text)
  | [] => []
  | .mk _ chain :: cs => chain.slots ++ Consequence.slotsAll cs

end

/-- The slot of an obligation, if any. -/
def Obligation.slots? : Option Obligation → List (Option Text)
  | some (.mk _ d) => [d.block?]
  | none => []

/-- The slots of a move: each discharge of its obligations, and a case's body. -/
def Move.slots : Move → List (Option Text)
  | .claim c => c.slots
  | .bind _ ob? | .witness _ ob? | .define _ _ _ ob? | .substitute _ ob? => Obligation.slots? ob?
  | .bindEach _ _ _ ob | .suffices _ ob _ | .defineBy _ _ _ ob | .defineUnique _ _ _ ob
  | .ifDesired _ ob => Obligation.slots? (some ob)
  | .suppose _ (.case ob _) | .suppose _ (.withoutLoss ob) => Obligation.slots? (some ob)
  | .suppose .. => []
  | .split (.listed _ ob) => Obligation.slots? (some ob)
  | .split (.case _ _ _ _ body) | .split (.motiveCase _ body) => [some body]
  | .split _ => []
  | .close e ob? => Ending.slots? (some e) ++ Obligation.slots? ob?
  | .similarly _ _ _ ending? => Ending.slots? ending?
  | .shown .. => []
  | .block body => [some body]

/-- The slots of a sentence, each a place it has for a block, in the order the printer writes
them: its move's, then its consequences'. A block of the sentence at path `p` in slot `k` has its
sentences at `p ++ [k, j]`. -/
def Sentence.slots : Sentence → List (Option Text)
  | .mk _ _ _ m cs => m.slots ++ Consequence.slotsAll cs

/-- Where a continuation's text is in its step's (`Matches`), its sentences, in order, those of
the step's text it is read from: what the reading of a derivation follows. A position is counted
back from the end of the step's text, which is the end of the block it is in, so that a text the
step makes from its sentence keeps the sentence's place. -/
inductive Place where
  /-- The step's text from some sentence on, to its end, the first as written or as the step
  leaves it (`Then`, a frame, the rest of `Let x, y`, an ending made explicit): the continuation's
  sentences are the step's last ones. -/
  | rest
  /-- The remaining ordered substitution pairs, at the same source sentence. -/
  | substitution
  /-- The step's text from its sentence `m` before its end, as many as the continuation has: a
  part's, a direction's, a step's, or a case's sentences. -/
  | «from» (m : Nat)
  /-- The step's own sentence, split into the sentence and its first consequence, each read as a
  sentence of its own, both where the sentence is (`Sentence.splitConsequence`); then the rest of
  the step's text. -/
  | consequence
  /-- The block in slot `slot` of the step's sentence `m` before its end. -/
  | block (m slot : Nat)
  /-- No text of the source: the replayed block's, its terms renamed, which a replay reads again
  where it is, and the round trip reads where the block is. -/
  | replay
  /-- The same source place, with only justification terms supplied in this branch's scope. -/
  | rejustified (original : Place)
  /-- The same source place under an independently recomputed branch-variable renaming. -/
  | transported (mapping : List (Nat × Nat)) (original : Place)
  deriving DecidableEq, Repr, Inhabited

/-- An obligation of a step: the context its proof is in, its statement, how the text discharges
it (none where the text does not, as for a chain's reasons as a whole), its proof, the reasons
its proof must meet, and, for an obligation within a claim's binders, the context of the
argument its words speak of, outside them (`ReasonHolds`); none for the obligation's own; and the
slot of the step's sentence its discharge is in (`Sentence.slots`), where a block that discharges
it is. -/
structure Obligated where
  ctx : Context
  statement : Term
  discharge? : Option Discharge
  proof : Skeleton
  reasons : List Reason
  argument? : Option Context
  slot : Nat


/-- A part records its label and inherits the enclosing induction group. An ordinary case inherits its enclosing group; a new ordinary group clears it, and an
induction group records the actual hypotheses introduced in its branch. -/
inductive ContinuationScope where
  | part (label : Char)
  | inherit
  | ordinaryGroup
  | inductionGroup (own : List (Nat × Lean.Name))
  deriving BEq, DecidableEq, Repr

/-- What the rest of the argument corresponds with after a step: its context, goal, text, and
proof; what a replay at its beginning may name beyond what the step's own text could: the block
just completed before its text at its level, none unless the row says, and the labeled blocks
completed before it within the step, latest first; and where its text is in the step's. -/
structure Continuation where
  ctx : Context
  goal : Term
  text : Text
  proof : Skeleton
  previous? : Option Block := none
  labeled : List Block := []
  place : Place
  scope : ContinuationScope := .inherit

/-- What a step asserts: its statements, as the text gives them and as the proof records them,
to be equal up to the kernel's equality in the context each is read in, the step's own or, under a
binder the sentence states, the one within it; its obligations; the proofs that must use a
variable of the context, by number; its continuations, none for a step that closes the goal,
one for most, several for a split; and the sentences of its text, besides its first, that it reads
itself rather than a continuation, by their places counted back from the end of its text, where the
reading of a derivation reports them (`ArtaSemantics.Readings`): a case analysis's items, the
supposition of an equivalence's converse, the cases of a stated motive, `This completes the proof`. -/
structure Step where
  statements : List (Context × Term × Term) := []
  obligations : List Obligated := []
  uses : List (Skeleton × Nat) := []
  continuations : List Continuation := []
  reads : List Nat := []
  /-- The obligations the sentence's reasons are checked on, by their numbers among
  `obligations`: the move's own (`Matches.reason`). A step with none takes no reason. -/
  primary : List Nat := []
  /-- The obligations of a chain's links, by number, of which `Clearly` speaks link by link. -/
  links : List Nat := []
  /-- The uses, by their numbers among `uses`, that are the continuation's dependence on the fact
  the move leaves, which `Remark:` drops (`Matches.aside`). -/
  restUses : List Nat := []

/-- Two steps' assertions together, the second's numbers of obligations and uses counted after
the first's. -/
def Step.append (s t : Step) : Step :=
  { statements := s.statements ++ t.statements, obligations := s.obligations ++ t.obligations,
    uses := s.uses ++ t.uses, continuations := s.continuations ++ t.continuations,
    reads := s.reads ++ t.reads,
    primary := s.primary ++ t.primary.map (· + s.obligations.length),
    links := s.links ++ t.links.map (· + s.obligations.length),
    restUses := s.restUses ++ t.restUses.map (· + s.uses.length) }

/-- Where a continuation's text is among its step's continuations', in the text's order, the
latest the least: the rest, the step's last sentences, after every other; a replay's text, which
the source gives at the sentence, and a consequence's; and the text from the sentence `m` before
the end, or a block in that sentence, the later the smaller `m`. Continuations at one place, the
cases `In each case, S` takes, are none after another. -/
def Place.order : Place → Nat
  | .rest | .substitution => 0
  | .replay | .consequence => 1
  | .from m | .block m _ => m + 1
  | .rejustified original | .transported _ original => original.order

/-- The goals a continuation's proof leaves the text, as ArtaReader's walk counts the goals open: one;
none for the result that the conditions are equivalent, or form a chain of implications, closed by
the implications shown (`Rule.equivalent`, `Rule.implications`), which no text need prove, and
which ArtaReader does not count beside an implication (`walkCondition`, its `proves`). -/
def Skeleton.goals : Skeleton → Nat
  | .conditions .. => 0
  | _ => 1

/-- The goals the step `s` leaves open beside its continuation `c`, which the text after `c`'s
proves: those of its continuations after `c` in the text's order (`Place.order`; ArtaReader's
`laterItems`, the `pending + 1` of a part, a claim, or a direction, and the `pending + 2` and
`pending + 1` of a stated motive's cases). -/
def Step.besideOf (s : Step) (c : Continuation) : Nat :=
  ((s.continuations.filter fun c' => decide (c'.place.order < c.place.order)).map
    (·.proof.goals)).sum

/-- The goals the step `s` leaves open beside a block that discharges one of its obligations,
which its sentence holds: one for each continuation of the step, as ArtaReader's `besideBlock
(pending + 1)` counts the rest after a claim's block, whatever proves it. -/
def Step.pending (s : Step) : Nat :=
  s.continuations.length

/-- What a replay may name at the beginning of a continuation `c` of a step `s` at which it may
name `R`: the block `c` says is just before it, and the labeled blocks `c` adds to `R`'s; and the
goals open outside `c`'s text, those outside the step's and those the step leaves beside `c`. -/
def Replayable.into (R : Replayable) (s : Step) (c : Continuation) : Replayable :=
  { previous? := c.previous?, labeled := c.labeled ++ R.labeled,
    outside := R.outside + s.besideOf c,
    part? := match c.scope with
      | .part label => some (label, R.outside + s.besideOf c)
      | _ => R.part?,
    inductionGroup? := match c.scope with
      | .inherit | .part _ => R.inductionGroup?
      | .ordinaryGroup => none
      | .inductionGroup own => some ⟨own, s.continuations.any fun other =>
          other.place.order == c.place.order &&
          (match other.scope with | .inductionGroup _ => true | _ => false) &&
          other.ctx.any (fun e => e.kind != .gone && e.induction)⟩ }

/-- What a replay may name at the beginning of a block that discharges an obligation of a step
`s` at which it may name `R`: what it names at the step, and the goals open outside the block,
those outside the step's text and those the step leaves beside the block. -/
def Replayable.block (R : Replayable) (s : Step) : Replayable :=
  { R with outside := R.outside + s.pending }

/-- The places of a text's sentences, counted back from its end: what a step reads of the items
after its sentence. -/
def Text.places (items : Text) : List Nat :=
  (List.range items.length).map (items.length - ·)

/-- The equation a definition of `x : type` as `value` records, `x_def : x = value`, the entry
after `x`'s own. -/
def definitionEntry (Γ : Context) (x : Lean.Name) (type value : Term) : Entry :=
  { name := definitionName x, id := Γ.next + 1, type := .eq type (.ref (.fvar Γ.next)) value,
    kind := .definition }

/-- The proof of an existential that supplies its witness, `Exists.intro α (fun x => p) t j`:
the motive's body `p`, under one binder, the witness `t`, and `j`, which proves `p` at `t`. -/
def Term.existsIntro? : Term → Option (Term × Term × Term)
  | .app (.app (.app (.app (.ref (.const `Exists.intro)) _) (.lam _ _ body)) t) j =>
    some (body, t, j)
  | _ => none

/-- The selected witness and its actual justification, the latter read in the context of the
statement's leading universals. The value itself retains their lambda prefix. -/
structure NamedWitness where
  context : Context
  value : Term
  goal : Term
  proof : Term

/-- Select exactly the existential named by a claim, following its actual proof. Leading
universal binders enter the obligation's context; earlier existentials are instantiated with
their actual witnesses. Recursion follows proper subterms of the proof, without unfolding or
inventing a justification. The independently read source value must agree with `value`. -/
def namedWitnessIn (name : Lean.Name) (Γ : Context) (values : List Term)
    (statement : Term) (leading : Bool) : Term → Option NamedWitness
  | .lam binder type body =>
    if !leading then none else
    match statement with
    | .pi written domain rest =>
      let x := Term.ref (.fvar Γ.next)
      (namedWitnessIn name (Γ.bound written domain) (values ++ [x])
        (rest.instantiate x) true body).map fun selected =>
          { selected with value := .lam binder type selected.value }
    | _ => none
  | .app (.app (.app (.app (.ref (.const `Exists.intro)) _) _) witness) proof =>
    match statement with
    | .app (.app (.ref (.const `Exists)) _) (.lam binder _ body) =>
      let actual := witness.instantiateAll values
      let goal := body.instantiate actual
      if binder.eraseMacroScopes == name.eraseMacroScopes then
        some { context := Γ, value := witness, goal, proof := proof.instantiateAll values }
      else namedWitnessIn name Γ values goal false proof
    | _ => none
  | _ => none

/-- What a link asserts, its statement as the rule records it `recorded` and its proof `proof`:
the text's full statement is the recorded one, and the link is an obligation, its proof the
link's, meeting the link's reasons and `extra`, the sentence's where the link is the whole claim.

For `taking x = t`, select the exact named existential in the actual leaf (`namedWitnessIn`),
including leading universals and earlier existential witnesses. Compare the selected value
with the independently read source value, and check the actual remaining justification in its
binder context. The discharge is still the sentence's slot `slot`. -/
def linkStep (Γ : Context) (extra : List Reason) (slot : Nat) :
    Link → Term → Skeleton → Option Step
  | .mk _ statement none (.mk ob d), recorded, proof =>
    some ({ statements := [(Γ, statement, recorded)]
            obligations := [⟨Γ, recorded, some d, proof, extra ++ ob, none, slot⟩] } : Step)
  | .mk _ statement (some (name, t)) (.mk ob d), recorded, .leaf j =>
    (namedWitnessIn name Γ [] recorded true j).map fun selected =>
      ({ statements := [(Γ, statement, recorded), (Γ, t, selected.value)]
         obligations := [⟨selected.context, selected.goal, some d, .leaf selected.proof,
           extra ++ ob, none, slot⟩] } : Step)
  | _, _, _ => none

/-- Read one link after its written range binders. Its named witness and residual leaf are
checked by the ordinary link rule; reasons still refer to the argument before those binders. -/
def underLinkStep (Γ : Context) (xs : Binders) (binds : List Bind) (reasons : List Reason)
    (link : Link) (conclusion : Term) (proof : Skeleton) : Option Step :=
  (linkStep (Γ.withBinds [] binds) reasons 0 (link.instantiate xs Γ.next) conclusion proof).map
    fun step => { step with obligations := step.obligations.map fun o =>
      { o with argument? := some Γ } }

/-- What a chain's links assert, one by one (`linkStep`), the first's discharge the sentence's
slot `slot`. None if the links and the proofs do not pair up. -/
def linksStep (Γ : Context) (slot : Nat) : List Link → List (Term × Skeleton) → Option Step
  | [], [] => some {}
  | link :: links, (recorded, proof) :: leaves =>
    match linkStep Γ [] slot link recorded proof, linksStep Γ (slot + 1) links leaves with
    | some s, some t => some (s.append t)
    | _, _ => none
  | _, _ => none

/-- The names a case's label gives its supposition: `Case (h) p` names it `h`; with no label it
keeps the proof's name, `this`. No other label names a supposition. -/
def suppositionNames : Option Label → Option (List Lean.Name)
  | none => some []
  | some (.fact h) => some [h]
  | some _ => none

/-- The premises a case states, `, where p and q`, each conjunct of a premise its own, as
ArtaReader's `Cases.premiseNames` reads them: a label stays with a premise that is one conjunct. -/
def premiseConjuncts (premises : List (Option Label × Term)) : List (Option Label × Term) :=
  premises.flatMap fun (label?, p) =>
    let cs := p.conjuncts
    cs.map ((if cs.length = 1 then label? else none), ·)

/-- What the premises a case states may be, by the kind of its analysis (ArtaReader's
`Cases.premiseNames`): of a case of an expression, only its equation, `this : e = c x`, each
conjunct of a premise its own (`equation`); of an induction, any propositional hypothesis, each
conjunct its own (`conjuncts`); of an inversion, any binder, including a derivation in `Type`,
each conjunct its own (`inversion`); of a computation, `We consider how f x was computed`, any
hypothesis the case binds, each premise whole, as a
definition's branch tests a condition, `xs = [] ∧ G' = G` one of them (`whole`). -/
inductive PremiseMode where
  | equation
  | conjuncts
  | inversion
  | whole
  deriving DecidableEq, Repr, Inhabited

/-- Whether a premise may be any hypothesis the case binds. -/
def PremiseMode.anyFact : PremiseMode → Bool
  | .equation => false
  | _ => true

/-- Inversion may state a derivation in `Type` as a premise. The other modes require a
propositional hypothesis, as the native induction and equation readers do. -/
def PremiseMode.accepts (mode : PremiseMode) (b : Bind) : Bool :=
  mode == .inversion || b.fact

/-- The premises a case states, as its mode reads them: each conjunct its own
(`premiseConjuncts`), or whole. -/
def PremiseMode.read : PremiseMode → List (Option Label × Term) → List (Option Label × Term)
  | .whole, premises => premises
  | _, premises => premiseConjuncts premises

/-- The scope of an `In each case` or named constructor group, derived from the actual
branch context and the first index its binders can introduce. -/
def caseInductionGroup (mode : PremiseMode) (bound : Nat) (ctx : Context) : ContinuationScope :=
  match mode with
  | .conjuncts => .inductionGroup ((ctx.filter fun e => bound ≤ e.id && e.induction).map fun e => (e.id, e.name))
  | _ => .ordinaryGroup

/-- What a case states its branch gives, `Case c x, where (h) p and q` (ArtaReader's
`Cases.premiseNames`): each premise is one of the branch's hypotheses, up to the kernel's
equality, each at most once (`used`); of an inversion or a computation, any hypothesis it binds,
and of a case of an expression only its equation, `this : e = c x` (`PremiseMode`). A labeled
premise names the hypothesis it is: gives each label, by the place among the binders of the
hypothesis it names. Of a computation, a premise may also be an equality whose two sides are one
term of the branch (`unified`). -/
inductive PremisesKnown (J : Judgments) (Γ : Context) (mode : PremiseMode) (binds : List Bind) :
    List Nat → List (Option Label × Term) → List (Nat × Lean.Name) → Prop where
  | nil {used : List Nat} : PremisesKnown J Γ mode binds used [] []
  | cons {used : List Nat} {k : Nat} {b : Bind} {label? : Option Label} {p : Term}
      {ps : List (Option Label × Term)} {names : List Lean.Name} {labels : List (Nat × Lean.Name)} :
      binds[k]? = some b → mode.accepts b = true → k ∉ used →
      (mode.anyFact = true ∨ (b.name = `this ∧ b.type.isEq = true)) →
      J.conv (Γ.withBinds [] binds) p b.type →
      suppositionNames label? = some names →
      PremisesKnown J Γ mode binds (k :: used) ps labels →
      PremisesKnown J Γ mode binds used ((label?, p) :: ps) (names.map (k, ·) ++ labels)
  /-- Of a computation, an equality its branch tests that Lean's functional cases principle has
  substituted away, as `written = stored` in the branch of `if written = stored` (ArtaReader's
  `Cases.premiseNames`): once the case has named the branch's values, its two sides are one term,
  so the branch knows it with no hypothesis stating it, and it names none. The source states the
  test; the text may state it as written. -/
  | unified {used : List Nat} {p : Term} {ps : List (Option Label × Term)}
      {labels : List (Nat × Lean.Name)} :
      mode = .whole → p.isReflexiveEq = true →
      PremisesKnown J Γ mode binds used ps labels →
      PremisesKnown J Γ mode binds used ((none, p) :: ps) labels

/-- The names a case gives what its branch binds, from the `k`th binder on: a premise's label
for the hypothesis it names, else the pattern's name for its field, else the proof's own, as a
field the pattern passes over with `_` (an anonymous name) keeps it. -/
def caseNames (names : List Lean.Name) (labels : List (Nat × Lean.Name)) :
    Nat → List Bind → List Lean.Name
  | _, [] => []
  | k, b :: bs =>
    let name := match labels.lookup k, names[k]? with
      | some label, _ => label
      | none, some x => if x == .anonymous then b.sourceName else x
      | none, none => b.sourceName
    name :: caseNames names labels (k + 1) bs

/-- The written case items already read, and the individual patterns read inside a named
structural group. An item may cover several branches; each named pattern covers exactly one. -/
structure CaseUses where
  items : List Nat := []
  patterns : List (Nat × Nat) := []
  deriving BEq, Repr, Inhabited

instance : Membership Nat CaseUses := ⟨fun used i => i ∈ used.items⟩
instance (i : Nat) (used : CaseUses) : Decidable (i ∈ used) :=
  inferInstanceAs (Decidable (i ∈ used.items))
instance : Coe (List Nat) CaseUses := ⟨fun items => ⟨items, []⟩⟩
instance {α : Type} : CoeDep (List α) ([] : List α) CaseUses := ⟨{}⟩

def CaseUses.addItem (used : CaseUses) (i : Nat) : CaseUses :=
  { used with items := i :: used.items }

def CaseUses.addPattern (used : CaseUses) (i j : Nat) : CaseUses :=
  { items := i :: used.items, patterns := (i, j) :: used.patterns }

/-- Every pattern explicitly named by a structural group has been read. -/
def CaseUses.patternsCovered (used : CaseUses) (items : Text) : Bool :=
  items.zipIdx.all fun (item, i) => match item with
    | .mk (.scope (.constructors first rest) :: _) _ _ _ _ =>
      (List.range (first :: rest).length).all fun j => used.patterns.contains (i, j)
    | _ => true

/-- How a split's cases take its branches, as continuations: each branch, in the eliminator's
order, taken by an item of the text, its block proving the branch's goal with what the branch
binds named as the case names it, or omitted by the proof and impossible by its hypotheses. A
`Case` takes one branch, and states what it gives, if anything (`PremisesKnown`, as `mode`
reads its premises: any hypothesis for an inversion or a computation, else its equation); it
names no supposition, which only a disjunction's case
has. `In each case, S` (or `In each remaining case`) takes any number, `S` proving each, `In each
case` the first item and `In each remaining case` a later one (ArtaReader's `checkCaseItems`).
`used` records the items taken so far, and at the end every item has been. Each case's context
is read as `view` says: as the branch gives it, or with an unfolding left to each case made in it
(`CaseUnfolding`). -/
inductive CasesAssign (J : Judgments) (mode : PremiseMode) (view : Context → Context → Prop) :
    Context → Text → CaseUses → List Branch → List Continuation → List (Context × Context) → Prop where
  | nil {Γ : Context} {items : Text} {used : CaseUses} :
      ((∀ i < items.length, i ∈ used) ∧ used.patternsCovered items = true) → CasesAssign J mode view Γ items used [] [] []
  | given {Γ : Context} {items : Text} {used : CaseUses} {i : Nat} {c : Lean.Name}
      {names : List Lean.Name} {premises : List (Option Label × Term)}
      {labels : List (Nat × Lean.Name)} {body : Text} {binds : List Bind} {goal : Term}
      {proof : Skeleton} {ctx : Context} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (caseSentence c names none premises body) → i ∉ used →
      names.length ≤ binds.length →
      PremisesKnown J Γ mode binds [] (mode.read premises) labels →
      view (Γ.withBinds (caseNames names labels 0 binds) binds) ctx →
      CasesAssign J mode view Γ items (used.addItem i) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, body, proof, none, [], .block (items.length - i) 0, .inherit⟩ :: conts)
        ((Γ.withBinds (caseNames names labels 0 binds) binds, ctx) :: views)
  /-- The same written case, with its justification terms supplied in this branch's scope. -/
  | givenBody {Γ : Context} {items : Text} {used : CaseUses} {i : Nat} {c : Lean.Name}
      {names : List Lean.Name} {premises : List (Option Label × Term)}
      {labels : List (Nat × Lean.Name)} {body actual : Text} {binds : List Bind} {goal : Term}
      {proof : Skeleton} {ctx : Context} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (caseSentence c names none premises body) → i ∉ used →
      names.length ≤ binds.length →
      PremisesKnown J Γ mode binds [] (mode.read premises) labels →
      actual.eraseJustifications = body.eraseJustifications →
      view (Γ.withBinds (caseNames names labels 0 binds) binds) ctx →
      CasesAssign J mode view Γ items (used.addItem i) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, actual, proof, none, [], .rejustified (.block (items.length - i) 0), .inherit⟩ :: conts)
        ((Γ.withBinds (caseNames names labels 0 binds) binds, ctx) :: views)
  | each {Γ : Context} {items : Text} {used : CaseUses} {i : Nat} {remaining : Bool}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {c : Lean.Name} {binds : List Bind} {goal : Term} {proof : Skeleton}
      {ctx : Context} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (.mk (.scope (.each remaining) :: frames) lead reasons m cs) →
      remaining = (i != 0) →
      view (Γ.withBinds [] binds) ctx →
      CasesAssign J mode view Γ items (used.addItem i) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, [.mk frames lead reasons m cs], proof, none, [], .from (items.length - i), caseInductionGroup mode Γ.next ctx⟩ ::
          conts)
        ((Γ.withBinds [] binds, ctx) :: views)
  /-- One `In each case` sentence, read with this actual branch's justification terms. -/
  | eachBody {Γ : Context} {items : Text} {used : CaseUses} {i : Nat} {remaining : Bool}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {c : Lean.Name} {binds : List Bind} {goal : Term} {actual : Text}
      {proof : Skeleton} {ctx : Context} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (.mk (.scope (.each remaining) :: frames) lead reasons m cs) →
      remaining = (i != 0) →
      actual.eraseJustifications = Text.eraseJustifications [.mk frames lead reasons m cs] →
      view (Γ.withBinds [] binds) ctx →
      CasesAssign J mode view Γ items (used.addItem i) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, actual, proof, none, [], .rejustified (.from (items.length - i)), caseInductionGroup mode Γ.next ctx⟩ :: conts)
        ((Γ.withBinds [] binds, ctx) :: views)
  /-- A constructor pattern selected from one written group. -/
  | named {Γ : Context} {items : Text} {used : CaseUses} {i j : Nat}
      {first : Lean.Name × List Lean.Name} {patterns : List (Lean.Name × List Lean.Name)}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {c : Lean.Name} {names : List Lean.Name} {binds : List Bind}
      {goal : Term} {proof : Skeleton} {ctx : Context} {branches : List Branch}
      {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (.mk (.scope (.constructors first patterns) :: frames) lead reasons m cs) →
      (first :: patterns)[j]? = some (c, names) → (i, j) ∉ used.patterns →
      names.length ≤ binds.length → view (Γ.withBinds names binds) ctx →
      CasesAssign J mode view Γ items (used.addPattern i j) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, [.mk frames lead reasons m cs], proof, none, [], .from (items.length - i), caseInductionGroup mode Γ.next ctx⟩ :: conts)
        ((Γ.withBinds names binds, ctx) :: views)
  /-- The same named pattern with this branch's justification terms. -/
  | namedBody {Γ : Context} {items : Text} {used : CaseUses} {i j : Nat}
      {first : Lean.Name × List Lean.Name} {patterns : List (Lean.Name × List Lean.Name)}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {c : Lean.Name} {names : List Lean.Name} {binds : List Bind}
      {goal : Term} {actual : Text} {proof : Skeleton} {ctx : Context} {branches : List Branch}
      {conts : List Continuation} {views : List (Context × Context)} :
      items[i]? = some (.mk (.scope (.constructors first patterns) :: frames) lead reasons m cs) →
      (first :: patterns)[j]? = some (c, names) → (i, j) ∉ used.patterns →
      names.length ≤ binds.length →
      actual.eraseJustifications = Text.eraseJustifications [.mk frames lead reasons m cs] →
      view (Γ.withBinds names binds) ctx →
      CasesAssign J mode view Γ items (used.addPattern i j) branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches)
        (⟨ctx, goal, actual, proof, none, [], .rejustified (.from (items.length - i)), caseInductionGroup mode Γ.next ctx⟩ :: conts)
        ((Γ.withBinds names binds, ctx) :: views)
  | omitted {Γ : Context} {items : Text} {used : CaseUses} {c : Lean.Name} {binds : List Bind}
      {goal : Term} {proof : Skeleton} {ctx : Context} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      proof.isOmitted = true →
      view (Γ.withBinds [] binds) ctx → J.evident ctx .falsity →
      CasesAssign J mode view Γ items used branches conts views →
      CasesAssign J mode view Γ items used (.mk c binds goal proof :: branches) conts
        ((Γ.withBinds [] binds, ctx) :: views)

/-- The last matching administrative `let` that makes an `In each case` target stand for
its branch value. Other branch fields and genuinely written definitions are not this binding. -/
def caseValue? (Γ : Context) (on : Term) : Branch → Option (Context × Term)
  | .mk _ binds _ _ => do
    let name ← match on with
      | .ref (.fvar id) => (Γ.find? (·.id == id)).map (·.name)
      | .ref (.const name) => some name
      | _ => none
    let bound ← binds.reverse.find? (fun b => b.name == name && !b.fact && b.value?.isSome)
    let value ← bound.value?
    return (Γ.withBinds [] binds, value)

/-- A resolved global does not retain its written alias. Until that association is anchored,
refuse its administrative value lets rather than infer an alias from a qualified name. Ordinary
global cases without such lets remain supported. -/
def unassociatedCaseLet (on : Term) : Branch → Bool
  | .mk _ binds _ _ => match on with
    | .ref (.const _) => binds.any (fun b => !b.fact && b.value?.isSome)
    | _ => false

/-- A branch's implicit target binding has its independently authenticated constructor value. -/
def CaseValue (J : Judgments) (Γ : Context) (on : Term) (expected? : Option Term)
    (branch : Branch) : Prop :=
  if unassociatedCaseLet on branch then False else
  match caseValue? Γ on branch, expected? with
  | none, _ => True
  | some (ctx, actual), some expected => J.conv ctx actual expected
  | some _, none => False

/-- All actual implicit target bindings agree with their constructor anchors, in branch order. -/
def CaseValues (J : Judgments) (Γ : Context) (on : Term) (branches : List Branch)
    (values : List (Option Term)) : Prop :=
  ∀ item ∈ branches.zipIdx, CaseValue J Γ on (values[item.2]?.join) item.1

/-- The exact place changed by an unfolding: the goal, a live hypothesis whose unused
restatement need not survive, a marked restatement, or a hypothesis carried into a new
branch binder through its authenticated transport route. -/
inductive CaseChangePlace where
  | goal
  | hypothesis (original : Nat)
  | restatement (binder : Nat)
  | transported (original binder : Nat)
  deriving BEq, Repr, Inhabited

/-- One actual branch where the deferred unfolding changes a goal or a hypothesis. -/
structure CaseGoalChange where
  branch : Nat
  unfolded : Term
  place : CaseChangePlace := .goal
  deriving BEq, Repr, Inhabited

/-- An unfolding step on the proof-argument chain of `Eq.mp`. Types and equality proofs
are never searched: the step must transport this exact original hypothesis directly. -/
def Term.transportsUnfolding (original : Nat) (before after : Term) : Term → Bool
  | .app (.app (.app (.app (.ref (.const name)) source) target) _) proof =>
    name == `Eq.mp &&
      ((source == before && target == after && proof == .ref (.fvar original)) ||
        Term.transportsUnfolding original before after proof)
  | _ => false

/-- An actual branch route from the original fact to its later same-named specialization.
The embedding authenticates the route and binder; the independent unfolding judgment below
checks the intermediate statement. Neither source-context entry is changed. -/
def transportedUnfolding? (bound : Nat) (routes : List ReboundRoute) (branch : Nat)
    (Γ : Context) (original binder : Nat) (unfolded : Term) : Option Entry := do
  let before ← Γ.find? (fun e => e.id == original && e.kind == .fact)
  let after ← Γ.find? (fun e => e.id == binder && e.kind == .fact)
  if original < bound && bound ≤ binder && before.name == after.name &&
      (Γ.find? fun e => e.id < bound && e.kind != .gone && e.name == before.name).any
        (·.id == original) &&
      routes.any (fun r => r.branch == branch && r.binder == binder &&
        Term.transportsUnfolding original before.type unfolded r.source) then some before else none

/-- Whether `e` refers to one of the definitions `names`, each read in `Γ` as a reader reads it
(ArtaReader's `unfoldedDefinition`): the value the proof defined that the name names in `Γ`, its
latest entry, or else a constant. -/
def Term.mentionsAny (e : Term) (Γ : Context) (names : List Lean.Name) : Bool :=
  e.refs.any fun
    | .const c => names.contains c
    | .fvar i => names.any fun n => (Γ.named? n).any (·.id == i)

/-- `mentionsAny`, over the references of `e` each once. -/
def Term.mentionsAnyShared (e : Term) (Γ : Context) (names : List Lean.Name) : Bool :=
  e.refsDistinct.any fun
    | .const c => names.contains c
    | .fvar i => names.any fun n => (Γ.named? n).any (·.id == i)

@[csimp] theorem Term.mentionsAny_eq_shared : @Term.mentionsAny = @Term.mentionsAnyShared := by
  funext e Γ names
  apply Bool.eq_iff_iff.2
  simp only [Term.mentionsAny, Term.mentionsAnyShared, List.any_eq_true, Term.mem_refsDistinct]

/-- Whether an unfolding is to be made in the hypothesis named `name`: the text names it, or
names no place. -/
def AtPlace (places? : Option (List (Option Lean.Name))) (name : Lean.Name) : Prop :=
  ∀ ps, places? = some ps → some name ∈ ps

/-- Whether an unfolding is to be made in the goal: the text names it (`none`), or no place. -/
def GoalAt (places? : Option (List (Option Lean.Name))) : Prop :=
  ∀ ps, places? = some ps → none ∈ ps

/-- An unfolding left to the cases changes a context, an anchored branch goal, or a named
hypothesis. A proved but unused restatement may disappear; its original live fact and the
independently checked unfolding still anchor the change without modifying either scope. -/
def CaseChange (J : Judgments) (bound : Nat) (reasons : List Reason) (views : List (Context × Context))
    (goals : List (Option Term)) (routes : List ReboundRoute) : Option CaseGoalChange → Prop
  | none => reasons = [] ∨ ∃ pair ∈ views, pair.1 ≠ pair.2
  | some change => match change.place with
    | .goal => ∃ names places? original scopes,
        reasons = [.unfolding names places?] ∧
        goals[change.branch]? = some (some original) ∧ views[change.branch]? = some scopes ∧
        GoalAt places? ∧ original ≠ change.unfolded ∧
        J.unfolds scopes.1 names original change.unfolded
    | .hypothesis id => ∃ names places? scopes original,
        reasons = [.unfolding names places?] ∧ views[change.branch]? = some scopes ∧
        scopes.1.find? (·.id == id) = some original ∧ original.kind = .fact ∧
        scopes.1.named? original.name = some original ∧
        AtPlace places? original.name ∧ original.type ≠ change.unfolded ∧
        J.unfolds scopes.1 names original.type change.unfolded
    | .restatement id => ∃ names places? scopes original actual,
        reasons = [.unfolding names places?] ∧ views[change.branch]? = some scopes ∧
        scopes.1.restatement? id = some (original, actual) ∧ bound ≤ id ∧
        AtPlace places? original.name ∧ original.type ≠ actual.type ∧
        change.unfolded = actual.type ∧ J.unfolds scopes.1 names original.type actual.type
    | .transported source binder => ∃ names places? scopes original,
        reasons = [.unfolding names places?] ∧ views[change.branch]? = some scopes ∧
        transportedUnfolding? bound routes change.branch scopes.1 source binder change.unfolded =
          some original ∧ AtPlace places? original.name ∧ original.type ≠ change.unfolded ∧
        J.unfolds scopes.1 names original.type change.unfolded

/-- That `Γ'` is `Γ` with the definitions `names` unfolded where `places?` says, by definition,
as Lean unfolds them (`J.unfolds`): a hypothesis there restated, under its name, or left as it
is, every other entry the same. -/
def UnfoldsIn (J : Judgments) (names : List Lean.Name) (places? : Option (List (Option Lean.Name)))
    (Γ Γ' : Context) : Prop :=
  Γ'.length = Γ.length ∧
    ∀ p ∈ Γ.zip Γ', p.2 = p.1 ∨
      (p.2 = { p.1 with type := p.2.type } ∧ AtPlace places? p.1.name ∧
        J.unfolds Γ names p.1.type p.2.type)

/-- That the definitions `names` are where `Unfolding … in places?` says, though they unfold
nowhere yet, as ArtaReader's `unfoldDefinitions` requires of an unfolding it leaves to each case:
each hypothesis named, and the goal if named, mentions one of them; with no place named, some
hypothesis or the goal does. -/
def MentionsAt (Γ : Context) (G : Term) (names : List Lean.Name) :
    Option (List (Option Lean.Name)) → Prop
  | none => (∃ e ∈ Γ, e.kind ≠ .gone ∧ e.kind ≠ .definition ∧ e.type.mentionsAny Γ names = true) ∨
      G.mentionsAny Γ names = true
  | some ps => ∀ p ∈ ps, match p with
    | some h => ∃ e, Γ.find? (·.name == h) = some e ∧ e.kind ≠ .gone ∧
        e.type.mentionsAny Γ names = true
    | none => G.mentionsAny Γ names = true

/-- How a case analysis's sentence unfolds definitions, `split` its proof's split: with no
reason, it does not, and each case is read as the branch gives it; `Unfolding f in h, we
consider the cases of x`, where the definitions unfold nowhere before the cases, as a structural
recursion on the value split does (`Tw.beq t t'` before the cases of `t'`), leaves the unfolding
to each case (ArtaReader's `unfoldDefinitions`, a `CaseUnfolding`). The proof marks it and changes
nothing before the cases (`Rule.unfolding`, then `Rule.unfolded`), at the goal `G'` it records,
which is the goal in force up to the kernel's equality, as a case's goal is once its
constructor's matches and projections are reduced (`reduceMatches`); the definitions are where
the text says (`MentionsAt`); and each case is read with them unfolded there, by definition
(`UnfoldsIn`), as the validator makes the unfolding again in each (`withUnfolded?`). Where the
definitions' equations are not `rfl`, the case's proof restates by proof, from `Rule.reduced`,
where the branch's proof is read. -/
inductive CaseUnfolding (J : Judgments) (Γ : Context) (G : Term) (split : Skeleton) :
    List Reason → Skeleton → (Context → Context → Prop) → Prop where
  | none : CaseUnfolding J Γ G split [] split (· = ·)
  | eachCase {G' : Term} {names : List Lean.Name} {places? : Option (List (Option Lean.Name))} :
      J.conv Γ G' G → MentionsAt Γ G' names places? →
      CaseUnfolding J Γ G split [.unfolding names places?] (.unfolding G' G' [] [] split)
        (UnfoldsIn J names places?)

/-- The source places occupied by actual case bodies, never a replay or another view. -/
def Place.isCaseBody : Place → Bool
  | .from _ | .block _ _ => true
  | _ => false

/-- One view of every actual case continuation, in the same order. Contexts satisfy the chosen
view; body overrides preserve the complete non-justification text. All other fields are fixed. -/
inductive CaseContinuations (view : Context → Context → Prop) :
    List Continuation → List Continuation → Prop where
  | nil : CaseContinuations view [] []
  | cons {original : Continuation} {actual : Context} {body : Text}
      {originals actuals : List Continuation} :
      original.place.isCaseBody = true →
      original.text.eraseJustifications = body.eraseJustifications →
      view original.ctx actual → CaseContinuations view originals actuals →
      CaseContinuations view (original :: originals)
        ({ original with ctx := actual, text := body, place := .rejustified original.place } :: actuals)

/-- That an unfolding before a case analysis, `Unfolding f in h, …`, is what the proof records
(ArtaReader's `unfoldDefinitions`, by `simp only [f]`): each hypothesis restated, `restated` under
its name, replacing the entry numbered as in `erased`, is at a place the text names, its
statement unfolded, as Lean unfolds it; the goal is unfolded if it is a place, and kept
otherwise; each place the text names changes; and with none named some place does. -/
def UnfoldsBefore (J : Judgments) (Γ : Context) (G : Term) (names : List Lean.Name)
    (places? : Option (List (Option Lean.Name))) (erased : List Nat)
    (restated : List (Lean.Name × Term)) (unfolded : Term) : Prop :=
  erased.length = restated.length ∧
    (∀ p ∈ erased.zip restated, ∃ e, Γ.find? (·.name == p.2.1) = some e ∧ e.id = p.1 ∧
      e.kind ≠ .gone ∧ e.kind ≠ .definition ∧ AtPlace places? e.name ∧
      J.unfolds Γ names e.type p.2.2) ∧
    (GoalAt places? → J.unfolds Γ names G unfolded) ∧ (¬ GoalAt places? → unfolded = G) ∧
    (∀ ps, places? = some ps →
      (∀ h, some h ∈ ps → ∃ t, (h, t) ∈ restated) ∧ (none ∈ ps → unfolded ≠ G)) ∧
    (restated ≠ [] ∨ unfolded ≠ G)

/-- Every explicitly named place changes, and some place changes overall. Context entries
retain their identifiers and names; `UnfoldsIn` checks every changed type separately. -/
def contextPlacesChange (Γ actual : Context) (G unfolded : Term)
    (places? : Option (List (Option Lean.Name))) : Bool :=
  (match places? with
    | none => true
    | some places => places.all fun
      | none => unfolded != G
      | some name =>
        match Γ.find? (·.name == name), actual.find? (·.name == name) with
        | some before, some after => before.type != after.type
        | _, _ => false) && ((Γ.zip actual).any (fun p => p.1.type != p.2.type) || unfolded != G)

/-- A definitional unfolding before a split need not introduce fresh proof binders. The
actual context is checked entry by entry; a named goal unfolds independently. -/
def UnfoldsBeforeView (J : Judgments) (Γ : Context) (G : Term) (names : List Lean.Name)
    (places? : Option (List (Option Lean.Name))) (actual : Context) (unfolded : Term) : Prop :=
  MentionsAt Γ G names places? ∧ UnfoldsIn J names places? Γ actual ∧
    (GoalAt places? → J.unfolds Γ names G unfolded) ∧
    (¬ GoalAt places? → unfolded = G) ∧ contextPlacesChange Γ actual G unfolded places? = true

/-- Whether a branch is one the proof omits (`Rule.omitted`). -/
def Branch.isOmitted : Branch → Bool
  | .mk _ _ _ proof => proof.isOmitted

/-- The branches a proof gives, by number, in order: those it does not omit. -/
def givenBranches (branches : List Branch) : List Nat :=
  (List.range branches.length).filter fun k => !(branches[k]?.any Branch.isOmitted)

/-- That an omitted case of a proposition needs no text: its hypotheses make it impossible, or its
goal, its `if`s reduced by its supposition, holds, each evident, as ArtaReader's validator finds it
again (`walkDisjunction`, `refuteByHypothesis?` and `rewriteIfsBy`). -/
def OmittedCase (J : Judgments) (Γ : Context) : Branch → Prop
  | .mk _ binds goal _ =>
    J.evident (Γ.withBinds [] binds) .falsity ∨ J.evident (Γ.withBinds [] binds) goal

/-- The index of a disjunction's actual supposition, the last nonadministrative binder, all
binders facts. Earlier hypotheses include the rest of a nested disjunction; later ones can
only be exact marked hypothesis copies authenticated by the branch embedding. -/
def caseSuppositionIndex? (binds : List Bind) : Option Nat :=
  if binds.all (·.fact) then
    ((binds.zipIdx.filter fun p => p.1.restated?.isNone).getLast?).map (·.2)
  else none

/-- Administrative copies after the case do not replace its actual supposition. -/
def caseSupposition? (binds : List Bind) : Option Bind := do
  let index ← caseSuppositionIndex? binds
  binds[index]?

/-- The context of a disjunction's case: retain every actual binding, naming its supposition
from `names` and retaining the proof's names for the other hypotheses and administrative copies. -/
def Context.caseContext (Γ : Context) (names : List Lean.Name) (binds : List Bind) : Context :=
  if binds.all (·.restated?.isNone) then
    Γ.withBinds (binds.dropLast.map (·.name) ++ names) binds
  else
    let index := (caseSuppositionIndex? binds).getD binds.length
    Γ.withBinds (binds.mapIdx fun i b => if i == index then names.headD b.name else b.name) binds

/-- A disjunction's case, the branch binding `binds`, its actual supposition as a
continuation: the text `text` proves the branch's goal with the supposition, named `names`,
which the proof must use; `previous?` the block just completed before the text, which a replay
at its beginning names. -/
def disjunctCase (Γ : Context) (names : List Lean.Name) (binds : List Bind) (goal : Term)
    (text : Text) (proof : Skeleton) (place : Place) (previous? : Option Block := none) : Step :=
  { uses := [(proof, Γ.next + (caseSuppositionIndex? binds).getD binds.length)],
    continuations := [⟨Γ.caseContext names binds, goal, text, proof, previous?, [], place, .inherit⟩] }

/-- The cases `In the cases p and q, S` (or `In the case p, S`) takes of a disjunction, its
patterns in order: each a case still to be given whose disjunct, of `disjuncts`, the pattern
states, `S` its proof, after the block `previous?`. `taken` the cases taken before, and after.
What the item asserts is only that the case each pattern takes is the pattern: that it is the first such case is how ArtaReader's validator searches
(`walkDisjunction`), which the text does not say, so the relation does not require it, and trusts
no judgment that a pattern is not convertible to an earlier disjunct. -/
inductive NamedCases (J : Judgments) (Γ : Context) (disjuncts : List Term)
    (branches : List Branch) («given» : List Nat) (sentence : Sentence) (place : Place)
    (previous? : Option Block) : List Nat → List Term → List Nat → Step → Prop where
  | nil {taken : List Nat} :
      NamedCases J Γ disjuncts branches «given» sentence place previous? taken [] taken {}
  | cons {taken taken' : List Nat} {k : Nat} {p d goal : Term} {ps : List Term} {c : Lean.Name}
      {binds : List Bind} {b : Bind} {proof : Skeleton} {s : Step} :
      k ∈ «given» → k ∉ taken → disjuncts[k]? = some d → J.conv Γ p d →
      branches[k]? = some (.mk c binds goal proof) → caseSupposition? binds = some b →
      NamedCases J Γ disjuncts branches «given» sentence place previous? (k :: taken) ps taken' s →
      NamedCases J Γ disjuncts branches «given» sentence place previous? taken (p :: ps) taken'
        ((disjunctCase Γ [] binds goal [sentence] proof place previous?).append s)

/-- The cases `In each case, S` (or `In each remaining case`) takes of a disjunction, by number:
`S` the proof of each, after the block `previous?`. -/
inductive EachCase (Γ : Context) (branches : List Branch) (sentence : Sentence) (place : Place)
    (previous? : Option Block) : List Nat → Step → Prop where
  | nil : EachCase Γ branches sentence place previous? [] {}
  | cons {k : Nat} {ks : List Nat} {c : Lean.Name} {binds : List Bind} {b : Bind} {goal : Term}
      {proof : Skeleton} {s : Step} :
      branches[k]? = some (.mk c binds goal proof) → caseSupposition? binds = some b →
      EachCase Γ branches sentence place previous? ks s →
      EachCase Γ branches sentence place previous? (k :: ks)
        ((disjunctCase Γ [] binds goal [sentence] proof place previous?).append s)

/-- How the items of a disjunction's case analysis take its cases, as ArtaReader's validator
assigns them (`walkDisjunction`): in the text's order, among the cases the proof gives, `given`,
`taken` those taken by the items before, `first` whether there are none. `Case p` takes the
first case still to be given, states its disjunct, and may name its supposition, `Case (h) p`;
`In the cases p and q, S` takes, for each pattern, a case still to be given whose disjunct the
pattern states (`NamedCases`); `In each case, S`, the first item, and `In each remaining case,
S`, a later one, take all the cases still to be given, of which there must be one: an item that
speaks of no case asserts nothing, and its `S` would be read nowhere; so must `In the cases p and q` name one. Each case's proof must use its supposition, and at
the end every case given has been taken. `previous?` is the block just
completed before the items, the case's block of a `Case` just before them, which a replay
beginning an item names, as "Case y ≤ x. Similarly, …" replays the case x ≤ y. -/
inductive DisjunctItems (J : Judgments) (Γ : Context) (disjuncts : List Term)
    (branches : List Branch) («given» : List Nat) :
    List Nat → Bool → Option Block → Text → Step → Prop where
  | nil {taken : List Nat} {first : Bool} {previous? : Option Block} :
      (∀ k ∈ «given», k ∈ taken) →
      DisjunctItems J Γ disjuncts branches «given» taken first previous? [] {}
  | case {taken : List Nat} {first : Bool} {previous? : Option Block} {k : Nat} {c : Lean.Name}
      {binds : List Bind} {b : Bind} {goal q : Term} {proof : Skeleton} {label? : Option Label}
      {names : List Lean.Name} {body items : Text} {s : Step} :
      k ∈ «given» → k ∉ taken → (∀ k' ∈ «given», k' ∉ taken → k ≤ k') →
      branches[k]? = some (.mk c binds goal proof) → caseSupposition? binds = some b →
      suppositionNames label? = some names →
      DisjunctItems J Γ disjuncts branches «given» (k :: taken) false
        (some ⟨none, Γ.caseContext names binds, body⟩) items s →
      DisjunctItems J Γ disjuncts branches «given» taken first previous?
        (moveSentence [] (.split (.case none [] label? [(none, q)] body)) :: items)
        (Step.append (Step.append { statements := [(Γ.caseContext names binds, q, b.type)] }
          (disjunctCase Γ names binds goal body proof (.block (items.length + 1) 0) previous?)) s)
  | named {taken taken' : List Nat} {first : Bool} {previous? : Option Block} {frames : List Frame}
      {lead : Option String} {reasons : List Reason} {m : Move} {cs : List Consequence}
      {patterns : List Term} {items : Text} {s t : Step} :
      patterns ≠ [] →
      NamedCases J Γ disjuncts branches «given» (.mk frames lead reasons m cs)
        (.from (items.length + 1)) previous? taken patterns taken' t →
      DisjunctItems J Γ disjuncts branches «given» taken' false none items s →
      DisjunctItems J Γ disjuncts branches «given» taken first previous?
        (.mk (.scope (.named patterns) :: frames) lead reasons m cs :: items) (t.append s)
  | each {taken : List Nat} {first remaining : Bool} {previous? : Option Block}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {items : Text} {s t : Step} :
      remaining = !first → «given».filter (· ∉ taken) ≠ [] →
      EachCase Γ branches (.mk frames lead reasons m cs) (.from (items.length + 1)) previous?
        («given».filter (· ∉ taken)) t →
      DisjunctItems J Γ disjuncts branches «given» (taken ++ «given».filter (· ∉ taken)) false none
        items s →
      DisjunctItems J Γ disjuncts branches «given» taken first previous?
        (.mk (.scope (.each remaining) :: frames) lead reasons m cs :: items) (t.append s)

/-- The proposition `p` of `Classical.em p`, the proof of `p ∨ ¬ p` that the cases of a
proposition are by. -/
def Term.emOf? : Term → Option Term
  | .app (.ref (.const `Classical.em)) p => some p
  | _ => none

/-- `¬ p`. -/
def Term.not (p : Term) : Term := .app (.ref (.const `Not)) p

/-- The proposition a split is on by the excluded middle, and its negation, each as the text
states it. -/
def Split.proposition? : Split → Option (Term × Term)
  | .excludedMiddle p q => some (p, q)
  | _ => none

/-- Whether an unfolding may go on with a split: the cases of a value or of a proposition. -/
def Split.followsUnfolding : Split → Bool
  | .cases .. | .excludedMiddle .. => true
  | _ => false

/-- The name the rest of a result after part `c` has for it, `part_c`. -/
def partName (c : Char) : Lean.Name := .mkSimple s!"part_{c}"

/-- The name a part's label gives its block, `a` for `(a)`, as `As in (a)` names it. -/
def partLabelName (c : Char) : Lean.Name := .mkSimple (String.singleton c)

/-- The part after part `c`: `(b)` after `(a)`. -/
def nextPart (c : Char) : Char := Char.ofNat (c.toNat + 1)

/-- That a sentence's first frame labels it part `c`: `(c) S`, or `To prove (c), S`, which begins
the part as its label does (ArtaReader's `beginPart`, through `elabTo`). -/
def PartLabel (c : Char) (f : Frame) : Prop :=
  f = .label (.part c) ∨ f = .aim (.label (.part c))

/-- Whether a proof splits its goal into parts (`Rule.parts`). -/
def Skeleton.isParts : Skeleton → Bool
  | .parts .. => true
  | _ => false

/-- How a result's parts take the text from part `c` on, its first sentence `first` and the text
after it `more` (∧-introduction, §7): the part's sentences, until its proof closes, then the rest
of the result from part `c + 1`, which must begin with its label, the part a fact `part_c` there
(`Rule.parts`); or the last part, which the proof does not split, its label, then the text. Each
part's label is the part it proves, `(a)` the first, as ArtaReader's elaborator requires (`beginPart`:
"this is part (a) of the result, but the text labels it (b)"). Each part is a block, named by its
label, which a replay after it may name: a part begins just after the part before it, or, the
first, after `previous?`; and the labeled blocks completed before it are `labeled`, then the parts
before it. -/
inductive PartsAssign : Option Block → List Block → Context → Term → Char → Sentence → Text →
    Skeleton → List Continuation → Prop where
  | split {previous? : Option Block} {labeled : List Block} {Γ : Context} {G first second : Term}
      {c : Char} {f : Frame} {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {m : Move} {cs : List Consequence} {more partText rest : Text} {next : Sentence}
      {firstProof restProof : Skeleton} {conts : List Continuation} :
      PartLabel c f →
      more = partText ++ next :: rest →
      PartsAssign (some ⟨some (partLabelName c), Γ, .mk frames lead reasons m cs :: partText⟩)
        (⟨some (partLabelName c), Γ, .mk frames lead reasons m cs :: partText⟩ :: labeled)
        (Γ.fact (partName c) first) second (nextPart c) next rest restProof conts →
      PartsAssign previous? labeled Γ G c (.mk (f :: frames) lead reasons m cs) more
        (.parts first second firstProof restProof)
        (⟨Γ, first, .mk frames lead reasons m cs :: partText, firstProof, previous?, labeled,
            .from (more.length + 1), .part c⟩ :: conts)
  | last {previous? : Option Block} {labeled : List Block} {Γ : Context} {G : Term} {c : Char}
      {f : Frame} {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {text : Text} {proof : Skeleton} :
      PartLabel c f →
      PartsAssign previous? labeled Γ G c (.mk (f :: frames) lead reasons m cs) text proof
        [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, previous?, labeled, .rest, .part c⟩]

/-- The sides of an inclusion or an inequality, `x ⊆ y`, `x ≤ y`: what a direction of an
equation states (ArtaReader's `oneDirection?`). -/
def Term.sides? : Term → Option (Term × Term)
  | .app (.app (.app (.app (.ref (.const `HasSubset.Subset)) _) _) x) y => some (x, y)
  | .app (.app (.app (.app (.ref (.const `LE.le)) _) _) x) y => some (x, y)
  | _ => none

/-- The other direction of an inclusion or an inequality, `y ⊆ x` for `x ⊆ y`. -/
def Term.reversed? : Term → Option Term
  | .app (.app (.app (.app r@(.ref (.const `HasSubset.Subset)) α) i) x) y =>
    some (.app (.app (.app (.app r α) i) y) x)
  | .app (.app (.app (.app r@(.ref (.const `LE.le)) α) i) x) y =>
    some (.app (.app (.app (.app r α) i) y) x)
  | _ => none

/-- The uniqueness text of `Take t` for a unique existential, `To prove uniqueness, S`, whose
aim the uniqueness goal answers: the text with the aim taken off its first sentence. -/
def Text.withoutUniquenessAim : Text → Text
  | .mk (.aim .uniqueness :: frames) lead reasons m cs :: rest =>
    .mk frames lead reasons m cs :: rest
  | text => text

/-- The name a label gives the fact its sentence leaves: a fact's label, `(hlen)`, its name;
a display's number, `(2.29)`, the number, which later sentences cite as a result's. -/
def Label.factName? : Label → Option Lean.Name
  | .fact h => some h
  | .display n => some (.mkSimple n)
  | _ => none

/-! ## A replay

`Similarly, q` asserts that the argument of the block it names, given again where the variables
the substitution changes are bound to their images, proves `q`. The replayed text is the block's text under the substitution: its terms
with each variable of the block's context that a `let` binds renamed to the `let`'s variable, the
others kept, and the variables the block's own sentences introduce renumbered from where the
replay introduces them. -/

/-- `e` with each variable of the context it refers to, `i`, renamed `f i`. -/
def Term.rename (f : Nat → Nat) : Term → Term
  | .ref (.fvar i) => .ref (.fvar (f i))
  | .ref (.const c) => .ref (.const c)
  | .bvar i => .bvar i
  | .app a b => .app (a.rename f) (b.rename f)
  | .lam n t b => .lam n (t.rename f) (b.rename f)
  | .pi n t b => .pi n (t.rename f) (b.rename f)
  | .letE n t v b => .letE n (t.rename f) (v.rename f) (b.rename f)
  | .proj s k e => .proj s k (e.rename f)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .sort => .sort

/-- How `We have shown that …` ends, its terms renamed. -/
def ShownEnding.rename (f : Nat → Nat) : ShownEnding → ShownEnding
  | .completing => .completing
  | .shows S => .shows (S.rename f)

/-- A binding's written types, renamed. -/
def BinderTypes.rename (f : Nat → Nat) : BinderTypes → BinderTypes
  | .none => .none
  | .shared τ => .shared (τ.rename f)
  | .each τs => .each (τs.map (·.rename f))
  | .noun c plural holes => .noun c plural (holes.map (·.rename f))

/-- A binding with its terms renamed. -/
def Binders.rename (f : Nat → Nat) (xs : Binders) : Binders :=
  { names := xs.names, types := xs.types.rename f,
    bound? := xs.bound?.map fun (r, t) => (r, t.rename f),
    further? := xs.further?.map (·.rename f),
    property? := xs.property?.map (·.rename f), asType? := xs.asType?.map (·.rename f) }

/-- A label with its terms renamed. -/
def Label.rename (f : Nat → Nat) : Label → Label
  | .step k => .step (k.rename f)
  | l => l

/-- What a sentence completed, its terms renamed. -/
def Completed.rename (f : Nat → Nat) : Completed → Completed
  | .part l => .part (l.rename f)
  | .statement p => .statement (p.rename f)
  | c => c

/-- An aim with its terms renamed. -/
def Aim.rename (f : Nat → Nat) : Aim → Aim
  | .goal p => .goal (p.rename f)
  | .label l => .label (l.rename f)
  | a => a

/-- What a reason cites, its terms renamed: a fact written as a term. -/
def Cited.rename (f : Nat → Nat) : Cited → Cited
  | .term t => .term (t.rename f)
  | c => c

/-- A reason with its terms renamed. -/
def Reason.rename (f : Nat → Nat) : Reason → Reason
  | .fact p => .fact (p.rename f)
  | .cited xs => .cited (xs.map (Cited.rename f))
  | .derived op variables operands on selection =>
    .derived op variables (operands.map (·.rename f)) (on.map (Option.map (Cited.rename f))) selection
  | r => r

/-- A frame with its terms renamed. -/
def Frame.rename (f : Nat → Nat) : Frame → Frame
  | .label l => .label (l.rename f)
  | .aim a => .aim (a.rename f)
  | .scope (.named patterns) => .scope (.named (patterns.map (·.rename f)))
  | .scope (.constructors first rest) => .scope (.constructors first rest)
  | .inductionHypothesis (.smallerValuesOf n) =>
    .inductionHypothesis (.smallerValuesOf (n.rename f))
  | .inductionHypothesis (.value t) => .inductionHypothesis (.value (t.rename f))
  | fr => fr

/-- A principle with its terms renamed. -/
def Principle.rename (f : Nat → Nat) : Principle → Principle
  | .along r name? => .along (r.rename f) name?
  | .named c further => .named (c.rename f) (further.map (·.rename f))
  | p => p

/-- A stated motive's case with its terms renamed. -/
def MotiveCase.rename (f : Nat → Nat) : MotiveCase → MotiveCase
  | .start a => .start (a.rename f)
  | .next j => .next j

mutual

/-- A discharge with its terms renamed. -/
def Discharge.rename (f : Nat → Nat) : Discharge → Discharge
  | .term j => .term (j.rename f)
  | .block body => .block (Text.rename f body)
  | .draft => .draft
  | .implied => .implied
  | .inspection => .inspection
  | .citedContradiction against => .citedContradiction (against.map (Cited.rename f))

/-- An obligation with its terms renamed. -/
def Obligation.rename (f : Nat → Nat) : Obligation → Obligation
  | .mk reasons d => .mk (reasons.map (Reason.rename f)) (d.rename f)

/-- An obligation, if any, with its terms renamed. -/
def Obligation.rename? (f : Nat → Nat) : Option Obligation → Option Obligation
  | some ob => some (ob.rename f)
  | none => none

/-- An ending with its terms renamed. -/
def Ending.rename (f : Nat → Nat) : Ending → Ending
  | .desired => .desired
  | .contradiction against ob => .contradiction (against.map (Cited.rename f)) (ob.rename f)
  | .completing what => .completing (what.rename f)

/-- An ending, if any, with its terms renamed. -/
def Ending.rename? (f : Nat → Nat) : Option Ending → Option Ending
  | some e => some (e.rename f)
  | none => none

/-- A link with its terms renamed. -/
def Link.rename (f : Nat → Nat) : Link → Link
  | .mk relation? statement witness? ob =>
    .mk relation? (statement.rename f) (witness?.map fun (x, t) => (x, t.rename f)) (ob.rename f)

/-- Links with their terms renamed. -/
def Link.renameAll (f : Nat → Nat) : List Link → List Link
  | [] => []
  | l :: ls => l.rename f :: Link.renameAll f ls

/-- A claim with its terms renamed. -/
def Chain.rename (f : Nat → Nat) : Chain → Chain
  | .mk under links ending? cs =>
    .mk (under.rename f) (Link.renameAll f links) (Ending.rename? f ending?)
      (Consequence.renameAll f cs)

/-- A consequence with its terms renamed. -/
def Consequence.rename (f : Nat → Nat) : Consequence → Consequence
  | .mk reasons chain => .mk (reasons.map (Reason.rename f)) (chain.rename f)

/-- Consequences with their terms renamed. -/
def Consequence.renameAll (f : Nat → Nat) : List Consequence → List Consequence
  | [] => []
  | c :: cs => c.rename f :: Consequence.renameAll f cs

/-- A supposition with its terms renamed. -/
def Supposition.rename (f : Nat → Nat) : Supposition → Supposition
  | .plain => .plain
  | .named n => .named n
  | .case ob name? => .case (ob.rename f) name?
  | .byContradiction => .byContradiction
  | .withoutLoss ob => .withoutLoss (ob.rename f)
  | .direction first => .direction first
  | .condition l => .condition (l.rename f)

/-- What a simultaneous induction is on, its judgments renamed. -/
def Inducted.rename (f : Nat → Nat) : Inducted → Inducted
  | .named name => .named name
  | .derivations judgments => .derivations (judgments.map (·.rename f))
  | .principle on further c => .principle (on.rename f) (further.map (·.rename f)) (c.rename f)

/-- A split with its terms renamed. -/
def Split.rename (f : Nat → Nat) : Split → Split
  | .induction on principle generalized =>
    .induction (on.rename f) (principle.rename f) (generalized.rename f)
  | .cases of principle? => .cases (of.rename f) (principle?.map (Cited.rename f))
  | .computed e => .computed (e.rename f)
  | .simultaneous on claims => .simultaneous (on.rename f) (claims.map fun (c, p) => (c, p.rename f))
  | .listed cases ob => .listed (cases.map (·.rename f)) (ob.rename f)
  | .excludedMiddle p q => .excludedMiddle (p.rename f) (q.rename f)
  | .statedMotive k state start last =>
    .statedMotive k (state.rename f) (start.rename f) (last.rename f)
  | .case c names label? premises body =>
    .case c names (label?.map (·.rename f))
      (premises.map fun (l, p) => (l.map (·.rename f), p.rename f)) (Text.rename f body)
  | .motiveCase c body => .motiveCase (c.rename f) (Text.rename f body)

/-- A move with its terms renamed. -/
def Move.rename (f : Nat → Nat) : Move → Move
  | .claim c => .claim (c.rename f)
  | .bind xs ob? => .bind (xs.rename f) (Obligation.rename? f ob?)
  | .bindEach indices xs pointwise ob =>
    .bindEach (indices.rename f) (xs.rename f) (pointwise.rename f) (ob.rename f)
  | .suffices q ob onlyGoal => .suffices (q.rename f) (ob.rename f) onlyGoal
  | .witness ts ob? => .witness (ts.map (·.rename f)) (Obligation.rename? f ob?)
  | .define x type? t ob? =>
    .define x (type?.map (·.rename f)) (t.rename f) (Obligation.rename? f ob?)
  | .defineBy x type spec ob => .defineBy x (type.rename f) (spec.rename f) (ob.rename f)
  | .defineUnique x type spec ob =>
    .defineUnique x (type.rename f) (spec.rename f) (ob.rename f)
  | .suppose p mode => .suppose (p.rename f) (mode.rename f)
  | .substitute pairs ob? =>
    .substitute (pairs.map fun (e, x) => (e.rename f, x.rename f)) (Obligation.rename? f ob?)
  | .split s => .split (s.rename f)
  | .close e ob? => .close (e.rename f) (Obligation.rename? f ob?)
  | .similarly lead stated claim ending? =>
    .similarly lead (stated.map fun (t, x) => (t.rename f, x)) (claim.rename f)
      (Ending.rename? f ending?)
  | .ifDesired xs ob => .ifDesired (xs.rename f) (ob.rename f)
  | .shown labels ending? => .shown labels (ending?.map (ShownEnding.rename f))
  | .block body => .block (Text.rename f body)

/-- A sentence with its terms renamed. -/
def Sentence.rename (f : Nat → Nat) : Sentence → Sentence
  | .mk frames lead? reasons m cs =>
    .mk (frames.map (Frame.rename f)) lead? (reasons.map (Reason.rename f)) (m.rename f)
      (Consequence.renameAll f cs)

/-- A text with its terms renamed. -/
def Text.rename (f : Nat → Nat) : Text → Text
  | [] => []
  | s :: ss => s.rename f :: Text.rename f ss

end

/-- `Γ` with a replay's `let`s, each named as the variable of the replayed block it binds, of the
type it records, as the context's next variables. -/
def Context.withLets (Γ : Context) : List (Lean.Name × Term × Term) → Context
  | [] => Γ
  | (name, type, value) :: more =>
    let entry : Entry :=
      { name, id := Γ.next, type, kind := .replayed, metadata := { value? := some value } }
    Context.withLets (entry :: Γ) more

/-- A wlog branch retains the induction metadata of variables it actually rebinds.
The embedding authenticates each argument route; the renaming follows exact original
variables, so the rebound induction's expression and bound use its new context too. -/
def Context.withWlogBinds (Γ : Context) (binds : List Bind) (routes : List ReboundRoute) : Context :=
  let rename := fun old =>
    ((routes.find? fun route => route.branch == 0 && route.source == .ref (.fvar old)).map
      (·.binder)).getD old
  (Γ.withBinds [] binds).map fun entry =>
    match routes.find? (fun route => route.branch == 0 && route.binder == entry.id) with
    | some { source := .ref (.fvar old), .. } =>
      match Γ.find? (fun original => original.id == old && original.kind != .gone) with
      | some original =>
        { entry with
          induction := entry.induction || original.induction
          metadata := { entry.metadata with strongInduction? :=
            original.metadata.strongInduction?.map fun (target, bound) =>
              (target.rename rename, bound.rename rename) } }
      | none => entry
    | _ => entry

/-- Preserve an induction hypothesis across a split's actual argument routes. An outer
hypothesis keeps its source name; inside a branch, index specialization may rename its actual
proof. Earlier entries are processed first, so a chain inherits only from authenticated IH
entries. Proposition equality or a matching name alone supplies no inheritance. -/
def Context.inheritInduction (original : Context) (routes : List ReboundRoute)
    (branch : Nat) (ctx : Context) : Context :=
  let rename := fun old =>
    ((routes.find? fun route => route.branch == branch && route.source == .ref (.fvar old)).map
      (·.binder)).getD old
  ctx.reverse.foldl (init := []) fun earlier entry =>
    let inherited := match routes.find? (fun route => route.branch == branch && route.binder == entry.id &&
        original.next ≤ route.binder) with
    | some route =>
      match route.source.transportedLocal?.bind (fun id =>
          (if id < original.next then original else earlier).find? fun source =>
          source.id == id && id < entry.id && source.kind != .gone && source.induction &&
          (original.next ≤ id || source.name == entry.name)) with
      | some source =>
        { entry with
          induction := true
          metadata := { entry.metadata with
            strongInduction? := source.metadata.strongInduction?.map fun (target, bound) =>
              (target.rename rename, bound.rename rename) } }
      | none => entry
    | none => entry
    inherited :: earlier

/-- Preserve a checked copy across a substitution's or a split's actual argument routes: a
restated hypothesis whose original was an authenticated copy (`aliasOf?`) of another is a copy of
that one's restatement, or of the other itself where the routes left it as it was. `That is, p,
and call this h` after `Suppose p` makes `h` a copy of the supposition; `Substituting` restates
both, and a justification that uses the restated supposition still uses `h` (SE4,
`checkWith_step`). So in a case: `Note p, and call this h' := h`, then the cases of a value `h`
mentions, restate both in each case, and a justification of the case that uses the restated `h`
still uses `h'`. The routes are the embedding's own, each binder the transport of its original; a
matching name or proposition supplies nothing. -/
def Context.inheritAliases (original : Context) (routes : List ReboundRoute) (branch : Nat)
    (ctx : Context) : Context :=
  let sourceOf := fun (binder : Nat) =>
    (routes.find? fun route => route.branch == branch && route.binder == binder &&
      original.next ≤ binder).bind (·.source.transportedLocal?)
  let restatementOf := fun (old : Nat) =>
    (routes.find? fun route => route.branch == branch && original.next ≤ route.binder &&
      route.source.transportedLocal? == some old).map (·.binder)
  let current := fun (old : Nat) =>
    restatementOf old <|>
      if ctx.any (fun entry => entry.id == old && entry.kind != .gone) then some old else none
  ctx.map fun entry =>
    if entry.metadata.aliasOf?.isSome then entry else
    match (sourceOf entry.id).bind (fun id => original.find? (·.id == id)) with
    | some source =>
      match source.metadata.aliasOf?.bind current with
      | some copied =>
        if copied < entry.id then { entry with metadata := { entry.metadata with aliasOf? := some copied } }
        else entry
      | none => entry
    | none => entry

/-- Case assignment omits impossible branches; retain their positions when applying the
actual argument routes to the remaining continuations: each case's context inherits the induction
hypotheses (`Context.inheritInduction`) and the checked copies (`Context.inheritAliases`) its
routes transport. -/
def inheritCaseInduction (Γ : Context) (routes : List ReboundRoute) :
    Nat → List Branch → List Continuation → List Continuation
  | _, [], conts => conts
  | index, .mk _ _ _ body :: branches, conts =>
    if body.isOmitted then inheritCaseInduction Γ routes (index + 1) branches conts
    else match conts with
      | [] => []
      | first :: rest =>
        { first with
          ctx := Γ.inheritAliases routes index (Γ.inheritInduction routes index first.ctx) } ::
          inheritCaseInduction Γ routes (index + 1) branches rest

/-- Inheriting induction metadata changes only a continuation's context. -/
theorem inheritCaseInduction_all (Γ : Context) (routes : List ReboundRoute)
    (property : Continuation → Prop)
    (invariant : ∀ c ctx, property { c with ctx := ctx } ↔ property c)
    (index : Nat) (branches : List Branch) (conts : List Continuation) :
    (∀ c ∈ inheritCaseInduction Γ routes index branches conts, property c) ↔
      ∀ c ∈ conts, property c := by
  induction branches generalizing index conts with
  | nil => rfl
  | cons branch branches ih =>
    cases branch with
    | mk constructor binds goal body =>
      simp only [inheritCaseInduction]
      split
      · exact ih _ _
      · cases conts with
        | nil => rfl
        | cons first rest => simp only [List.forall_mem_cons, invariant, ih]

/-- The block a replay's lead names, as ArtaReader's `Blocks.find?` finds it, from what the walk has
completed (`Replayable`): for `Similarly` and `By symmetry`, the block just completed at the
sentence's level; for `As in (A)` and `By the argument for 6.3`, the latest labeled so. -/
def Replayable.named? (R : Replayable) : Replay → Option Block
  | .similarly | .symmetry => R.previous?
  | .asIn l _ | .argumentFor l _ => R.labeled.find? (·.label? == some l)

/-- The variable of a block's context that a name denotes there, as ArtaReader finds the variable a
replay's `let` binds (`findFromUserName?`): the latest so named, by its number. -/
def Block.variable? (b : Block) (n : Lean.Name) : Option Nat :=
  (b.ctx.named? n).map (·.id)

/-- The renaming that reads the replayed block `b`'s text where a replay's `let`s, `lets`, extend
`Γ`: a variable of the block's context that a `let` binds, to the last `let` binding it; any
other variable of it, kept; and a variable the block's own sentences introduce, from the block's
context's next variable on, to where the replay's sentences introduce it, after the `let`s. -/
def replayRenaming (b : Block) (Γ : Context) (lets : List (Lean.Name × Term × Term)) (i : Nat) :
    Nat :=
  if b.ctx.next ≤ i then i - b.ctx.next + (Γ.next + lets.length)
  else
    match (lets.zipIdx.filter fun (l, _) => b.variable? l.1 == some i).getLast? with
    | some (_, k) => Γ.next + k
    | none => i

/-- Whether a replay's `let`s exchange variables, as `By symmetry` says (ArtaReader's
`unexchanged?`): each `let` that binds a variable of the block, rather than a hypothesis, binds it
to a variable here, and a `let` named as that variable is binds it back to what the first `let`'s
name denotes here, as `m` to `n` and `n` to `m`. -/
def exchanges (b : Block) (Γ : Context) (lets : List (Lean.Name × Term × Term)) : Bool :=
  lets.all fun (n, _, value) =>
    match b.ctx.named? n with
    | some e =>
      e.isFact ||
        match value with
        | .ref (.fvar v) =>
          match Γ.find? (·.id == v), Γ.named? n with
          | some other, some here =>
            match lets.find? (·.1 == other.name) with
            | some (_, _, back) => back == .ref (.fvar here.id)
            | none => false
          | _, _ => false
        | _ => false
    | none => false

/-- The substitution a replay states, `with g, v for f, u`, as comparisons: each image with the
value of the last `let` named as the name it replaces; none if a name it replaces has no `let`. -/
def statedPairs (lets : List (Lean.Name × Term × Term)) :
    List (Term × Lean.Name) → Option (List (Term × Term))
  | [] => some []
  | (t, n) :: more =>
    match (lets.filter (·.1 == n)).getLast?, statedPairs lets more with
    | some (_, _, v), some pairs => some ((t, v) :: pairs)
    | _, _ => none

local instance : DecidableEq Text := Text.decEq

/-- What a replay asserts, its lead `lead`, the substitution it states `stated`, and its proof the
`let`s `lets`, then `Rule.similarly target replay` (ArtaReader's `walkReplay`): the block the lead
names is one the walk has completed (`Replayable.named?`); there is a `let`, or the replay would
change nothing; each `let` binds a variable of the block's context, by its name; under `By
symmetry`, the `let`s exchange variables; the images the text states are the `let`s' values; and
the block's text, under the substitution (`replayRenaming`), in the context the `let`s extend,
proves `target` by `replay`, its proof given again. Its continuation is the replay, whose first
sentence follows no block. An optional body may hold the independently re-elaborated
justifications, but must agree with the renamed text after erasing only those terms. -/
def replayStep? (R : Replayable) (Γ : Context) (lead : Replay) (stated : List (Term × Lean.Name))
    (lets : List (Lean.Name × Term × Term)) (target : Term) (replay : Skeleton)
    (body? : Option Text := none) : Option Step :=
  match R.named? lead, statedPairs lets stated with
  | some b, some pairs =>
    if !lets.isEmpty && lets.all (fun l => (b.variable? l.1).isSome) &&
        (lead != .symmetry || exchanges b Γ lets) then
      let original := Text.rename (replayRenaming b Γ lets) b.text
      let actual := body?.getD original
      if actual.eraseJustifications = original.eraseJustifications then
        some { statements := pairs.map (Γ, ·),
               continuations := [⟨Γ.withLets lets, target, actual, replay, none, [], .replay, .inherit⟩] }
      else none
    else none
  | _, _ => none

/-- The obligations of a `Take`'s bounds, one for each, the sentence's one discharge discharging
each, its own reasons each's. -/
def boundObligations (Γ : Context) (bounds : List (Term × Skeleton)) :
    Option Obligation → List Obligated
  | none => []
  | some (.mk rs d) => bounds.map fun (b, p) => ⟨Γ, b, some d, p, rs, none, 0⟩

/-- A written witness justification is elaborated independently for each bound. The ordered
actual terms occupy the same written term slot, so their justification erasures agree; no reason
or statement changes. Length equality is required by the row before these lists are zipped. -/
def boundObligationsAt (Γ : Context) (bounds : List (Term × Skeleton)) (reasons : List Reason)
    (actual : List Term) : List Obligated :=
  (bounds.zip actual).map fun ((bound, proof), term) =>
    ⟨Γ, bound, some (.term term), proof, reasons, none, 0⟩

/-- An IFF's second implication may begin with an ordinary or explicit converse supposition. -/
def Supposition.isConverse : Supposition → Bool
  | .plain | .direction false => true
  | _ => false

/-- The block a claim's link opens, `We claim that p` with its block, labeled `label?`, its
sentences beginning in `Γ`: none for a link the text discharges otherwise. -/
def Link.block? (Γ : Context) (label? : Option Lean.Name) : Link → Option Block
  | .mk _ _ none (.mk _ (.block body)) => some ⟨label?, Γ, body⟩
  | _ => none

/-- Whether a supposition may acknowledge the induction hypothesis, as ArtaReader's `Suppose p` and
`Now suppose p` check the clause: plain, or a case. -/
def Supposition.admitsInductionClause : Supposition → Bool
  | .plain | .named _ | .case .. => true
  | _ => false

/-- The context after the actual supposition, where its induction clause is read. -/
def Supposition.clauseContext? (Γ : Context) (mode : Supposition) (proof : Skeleton) :
    Option Context :=
  match mode, proof with
  | .plain, .suppose p _ _ | .plain, .supposeDep p _ _ | .plain, .supposeContrary p _ =>
    some (Γ.fact `this p)
  | .named name, .suppose p _ _ | .named name, .supposeDep p _ _ => some (Γ.fact name p)
  | .case _ name?, .casesOf p _ _ _ => some (Γ.fact (name?.getD `this) p)
  | _, _ => none

/-- A clause either names the expression inducted on or its current bound by conversion, or
names a value visibly smaller than that bound after the supposition has been made. -/
def InductionClause.correct (J : Judgments) (Γ : Context) (target bound : Term)
    (original : Bool) : InductionClause → Prop
  | .smallerValuesOf n => J.conv Γ n (if original then target else bound)
  | .value n => J.evident Γ (.app (.app .natLt n) bound)

/-- The name a supposition of the goal's hypothesis gives it: `this`, or the name `, and call this h`
gives; none for a supposition of another kind. -/
def Supposition.hypothesisName? : Supposition → Option Lean.Name
  | .plain | .direction _ => some `this
  | .named n => some n
  | _ => none


/-- That `j`, a substitution's proof of its equation `x = e` (of type `type`), is a known fact's
proof of it (`KnownProof`), or a known equation turned round. The actual arguments of `Eq.symm`
are retained; its conclusion must convert to the substitution's equation, as ArtaReader finds
the latest hypothesis that states it either way round, up to definitional equality. -/
def KnownEquation (J : Judgments) (Γ : Context) (type x e j : Term) : Prop :=
  KnownProof J Γ j (.eq type x e) ∨
    ∃ type' x' e' q, j = .app (.app (.app (.app (.ref (.const `Eq.symm)) type') e') x') q ∧
      KnownProof J Γ q (.eq type' e' x') ∧ J.conv Γ (.eq type' x' e') (.eq type x e)

/-- The function a term applies, itself if it applies none. -/
def Term.headOf : Term → Term
  | .app f _ => f.headOf
  | e => e

/-- The functional cases principle Lean derives for the definition `f`, its cases those of how `f`
computes its value: `f.fun_cases_unfolding`, a name Lean reserves, which no declaration of the
text's can take. -/
def funCasesName (f : Lean.Name) : Lean.Name := .str f "fun_cases_unfolding"

/-- A motive, `fun xs => p`, as the statement it is for every value of its binders, `∀ xs, p`. -/
def Term.lambdasAsPis : Term → Term
  | .lam n t b => .pi n t b.lambdasAsPis
  | e => e

/-- A motive's body, under its binders. -/
def Term.lambdasBody : Term → Term
  | .lam _ _ b => b.lambdasBody
  | e => e

/-- The `n` parts of `p₁ ∧ (p₂ ∧ … )`, nested to the right, the last the rest. -/
def Term.conjunctsUpTo : Nat → Term → List Term
  | n + 2, .app (.app (.ref (.const `And)) a) b => a :: conjunctsUpTo (n + 1) b
  | _, t => [t]

/-- A motive with its body replaced. -/
def Term.withLambdasBody (f : Term → Term) : Term → Term
  | .lam n t b => .lam n t (b.withLambdasBody f)
  | e => f e

/-- Part `p` of a motive whose body is the conjunction of `n` claims' (`fun xs => b₁ ∧ b₂` has the
parts `fun xs => b₁` and `fun xs => b₂`): the motive itself where `n` is at most one. -/
def Term.conjunctMotive (p n : Nat) (m : Term) : Term :=
  if n ≤ 1 then m else m.withLambdasBody fun b => (b.conjunctsUpTo n)[p]?.getD b

/-- What a motive is of: its type's judgment, the type of the value it binds last abstracted over
the binders before it, its indices, `fun is => T is` for `fun is (x : T is) => p`. -/
def Term.motiveSubject : Term → Term
  | .lam n t b =>
    match b with
    | .lam .. => .lam n t b.motiveSubject
    | _ => t
  | e => e

/-- That a simultaneous induction's head names the judgments of the motives `ks`, in order, as
its claims concern them: each judgment, abstracted over its indices, the subject of its motive
(`Term.motiveSubject`), up to the kernel's equality. -/
inductive JudgmentsAre (J : Judgments) (Γ : Context) (motives : List Term) :
    List Term → List Nat → Prop where
  | nil : JudgmentsAre J Γ motives [] []
  | cons {j m : Term} {judgments : List Term} {k : Nat} {ks : List Nat} :
      motives[k]? = some m → J.conv Γ j m.motiveSubject → JudgmentsAre J Γ motives judgments ks →
      JudgmentsAre J Γ motives (j :: judgments) (k :: ks)

/-- The conjunction of the claims, in order, `φ₁ ∧ (φ₂ ∧ …)`, as ArtaReader's parts nest it; `True`
for none. -/
def claimsConjunction : List (Char × Term) → Term
  | [] => .ref (.const `True)
  | [(_, φ)] => φ
  | (_, φ) :: claims => Term.and φ (claimsConjunction claims)

/-- That claims of a simultaneous induction are motives of its recursor, or their parts, `all` the
witness's numbers of every claim and `seen` those of the claims before these: each claim,
labelled, the statement, for every value of its binders, `∀ is x, p` for `fun is x => p`, up to
the kernel's equality, of the motive its number names, or of the conjunct of its body in the
claim's place among the claims of that motive, where several claims concern one type. -/
inductive ClaimsAmong (J : Judgments) (Γ : Context) (motives : List Term) (all : List Nat) :
    List Nat → List (Char × Term) → List Nat → Prop where
  | nil {seen : List Nat} : ClaimsAmong J Γ motives all seen [] []
  | cons {seen : List Nat} {c : Char} {φ m : Term} {claims : List (Char × Term)} {k : Nat}
      {ks : List Nat} :
      motives[k]? = some m →
      J.conv Γ φ (m.conjunctMotive (seen.count k) (all.count k)).lambdasAsPis →
      ClaimsAmong J Γ motives all (seen ++ [k]) claims ks →
      ClaimsAmong J Γ motives all seen ((c, φ) :: claims) (k :: ks)

/-- That the claims of a simultaneous induction are motives of its recursor, or their parts: claim
`i` the conjunct, among those of the motive the witness's `i`th entry numbers, in its place among
the claims of that motive (`ClaimsAmong`); the whole motive where it is the only one. -/
abbrev ClaimsAre (J : Judgments) (Γ : Context) (motives : List Term) (claims : List (Char × Term))
    (ks : List Nat) : Prop :=
  ClaimsAmong J Γ motives ks [] claims ks

/-- Whether every motive no claim is, by the witness's numbers, states `True` of every value, so
that its cases prove nothing and no text gives them. -/
def unclaimedTrivial (motives : List Term) (claimed : List Nat) : Bool :=
  (List.range motives.length).all fun j =>
    decide (j ∈ claimed) || motives[j]?.all fun m => m.lambdasBody == .ref (.const `True)

/-- The actual proof from which an equation is projected. The statement follows each
kernel projection back to its source conjunction, including an outer symmetry. -/
def substitutionSource (statement : Term) : Term → Term × Term
  | .app (.app (.app (.ref (.const `And.left)) a) b) j
  | .app (.app (.app (.ref (.const `And.right)) a) b) j =>
    substitutionSource (.and a b) j
  | .app (.app (.app (.app (.ref (.const `Eq.symm)) type) x) e) j =>
    substitutionSource (.eq type x e) j
  | j => (statement, j)

/-- The context a substitution leaves: `Γ` without what it erases, with the hypotheses it states
again, each an induction hypothesis where the one it restates is, along the substitution's
actual routes (`Context.inheritInduction`), as a split's cases inherit theirs: a hypothesis
restated by `Substituting e for x` is still the induction hypothesis the text cites, and still
a copy of what it copied (`Context.inheritAliases`). -/
def Context.substituted (Γ : Context) (erased : List Nat) (restated : List Bind)
    (routes : List ReboundRoute) : Context :=
  Context.inheritAliases Γ routes 0
    (Context.inheritInduction Γ routes 0 ((Γ.erase erased).withBinds [] restated))

/-- The consecutive kernel substitutions using projections of the same inline conjunction.
Earlier pairs retain their variables; the final pair may eliminate one. The equations' proofs
must recover exactly the supplied proof, and every context transition is the actual node's. -/
def inlineSubstitutions (source : Term) (Γ : Context) :
    List (Term × Term) → Skeleton →
      Option (List (Context × Term × Term) × Context × Term × Skeleton)
  | [(e, x)], .substitution type x' e' (.leaf j) erased restated goal rest routes =>
    if (substitutionSource (.eq type x' e') j).2 = source then
      some ([(Γ, x, x'), (Γ, e, e')], Γ.substituted erased restated routes, goal, rest)
    else none
  | (e, x) :: next :: more, .substitution type x' e' (.leaf j) [] restated _ rest routes =>
    if (substitutionSource (.eq type x' e') j).2 = source then
      (inlineSubstitutions source (Γ.substituted [] restated routes) (next :: more) rest).map
        fun (statements, after, goal, proof) =>
          ((Γ, x, x') :: (Γ, e, e') :: statements, after, goal, proof)
    else none
  | _, _ => none

/-- Which binder to check for the use of a labelled claim: its named copy when used,
otherwise its original fact. If neither is used, the ordinary step-use check still fails.
The row separately authenticates the copy's exact source before selecting this index.  An optional source is the actual cut proof; only a leaf
that is exactly an earlier hypothesis authenticates that original reference. -/
def Skeleton.aliasUse (proof : Skeleton) (aux : Auxiliaries) (original copied : Nat)
    (source? : Option Skeleton := none) : Nat :=
  if proof.uses aux (.fvar copied) then copied else
    match source? with
    | some (.leaf (.ref (.fvar source))) =>
      if proof.uses aux (.fvar source) then source else original
    | _ => original

/-- The checked continuation after a displayed fact has been given its names. -/
structure FactAliases where
  ctx : Context
  goal : Term
  proof : Skeleton
  statements : List (Context × Term × Term)
  copies : List Nat

/-- Read a display's names from the innermost label outward, exactly as `nameFact` emits
its `Rule.note` copies. Each copy names the preceding fact, rather than merely proving the
same proposition. Goal annotations are retained for independent conversion checks. -/
def factAliases (Γ : Context) (claim G : Term) (source : Nat) :
    List Frame → Skeleton → Option FactAliases
  | [], proof => some ⟨Γ, G, proof, [], [source]⟩
  | .label label :: frames, .note copied goal (.leaf value) rest => do
    let name ← label.factName?
    if value ≠ .ref (.fvar source) then none else do
      let after ← factAliases (Γ.factAlias name copied source) copied goal Γ.next frames rest
      pure { after with
        statements := (Γ, copied, claim) :: (Γ, goal, G) :: after.statements
        copies := source :: after.copies }
  | _, _ => none

/-- A displayed fact is consumed through its original proof or any authenticated copy.
If none is used, the ordinary step-use check refuses the step. -/
def FactAliases.used (after : FactAliases) (aux : Auxiliaries) (original : Nat) : Nat :=
  (after.copies.find? fun i => after.proof.uses aux (.fvar i)).getD original

/-- The hypothesis from which a reason is projected, retaining only actual conjunction
projections. The complete projection is checked separately before its source may count. -/
def Term.projectedFact? : Term → Option Nat
  | .ref (.fvar i) => some i
  | .app (.app (.app (.ref (.const `And.left)) _) _) source
  | .app (.app (.app (.ref (.const `And.right)) _) _) source => source.projectedFact?
  | _ => none

/-- A reasoned claim uses its fresh reason, its exact original proof, or an authenticated
context copy of that proof. A different fact of the same proposition or another projection
from the same conjunction cannot replace the anchored reason proof. -/
def Skeleton.reasonUse (proof : Skeleton) (aux : Auxiliaries) (Γ : Context) (introduced : Nat)
    (reasonProof : Term) : Nat :=
  if proof.uses aux (.fvar introduced) then introduced else
    match reasonProof.projectedFact? with
    | some original =>
      if proof.usesValue aux reasonProof then original else
        let expanded := Γ.expandValues reasonProof
        ((Γ.find? fun entry => entry.kind != .gone && proof.uses aux (.fvar entry.id) &&
          entry.dependencyValue?.any (fun value => Γ.expandValues value == expanded)).map
            (·.id)).getD introduced
    | none => introduced

deriving instance DecidableEq for OpenImplication
deriving instance DecidableEq for EntryMetadata
deriving instance DecidableEq for Entry

/-- A finite renaming whose omitted entries are unchanged. -/
abbrev VariableRenaming := List (Nat × Nat)

def VariableRenaming.apply (mapping : VariableRenaming) (id : Nat) : Nat :=
  (mapping.lookup id).getD id

/-- Fold only an exact value of an actual local definition. No conversion or rewrite is used. -/
def Term.foldValues (values : List (Nat × Term)) (term : Term) : Term :=
  let recur := match term with
    | .app f a => .app (f.foldValues values) (a.foldValues values)
    | .lam n t b => .lam n (t.foldValues values) (b.foldValues values)
    | .pi n t b => .pi n (t.foldValues values) (b.foldValues values)
    | .letE n t v b => .letE n (t.foldValues values) (v.foldValues values) (b.foldValues values)
    | .proj n i e => .proj n i (e.foldValues values)
    | other => other
  match values.find? (·.2 == term) with
  | some (id, _) => .ref (.fvar id)
  | none => recur

theorem Term.foldValues_nil (term : Term) : term.foldValues [] = term := by
  induction term <;> simp_all [Term.foldValues]

/-- `foldValues`, with immutable results shared for this traversal, and a value found before the
subterms it replaces are folded. -/
def Term.foldValuesWalk (values : List (Nat × Term)) : (term : Term) →
    Squash (Term.Memo.Table (fun _ t => t.foldValues values)) →
    Term.Memo.Result (fun _ t => t.foldValues values) 0 term
  | term, table => Term.Memo.compute (fun _ t => t.foldValues values) 0 term table fun seen =>
    match found : values.find? (·.2 == term) with
    | some (id, _) => (⟨.ref (.fvar id), by unfold Term.foldValues; simp only [found]⟩, seen)
    | none =>
      match term with
      | .app f a =>
        let wf := foldValuesWalk values f seen
        let wa := foldValuesWalk values a wf.2
        (⟨.app wf.1.1 wa.1.1, by
          conv => rhs; unfold Term.foldValues
          simp only [found, wf.1.2, wa.1.2]⟩, wa.2)
      | .lam n type body =>
        let wt := foldValuesWalk values type seen
        let wb := foldValuesWalk values body wt.2
        (⟨.lam n wt.1.1 wb.1.1, by
          conv => rhs; unfold Term.foldValues
          simp only [found, wt.1.2, wb.1.2]⟩, wb.2)
      | .pi n type body =>
        let wt := foldValuesWalk values type seen
        let wb := foldValuesWalk values body wt.2
        (⟨.pi n wt.1.1 wb.1.1, by
          conv => rhs; unfold Term.foldValues
          simp only [found, wt.1.2, wb.1.2]⟩, wb.2)
      | .letE n type value body =>
        let wt := foldValuesWalk values type seen
        let wv := foldValuesWalk values value wt.2
        let wb := foldValuesWalk values body wv.2
        (⟨.letE n wt.1.1 wv.1.1 wb.1.1, by
          conv => rhs; unfold Term.foldValues
          simp only [found, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
      | .proj n index value =>
        let wv := foldValuesWalk values value seen
        (⟨.proj n index wv.1.1, by
          conv => rhs; unfold Term.foldValues
          simp only [found, wv.1.2]⟩, wv.2)
      | .ref reference => (⟨.ref reference, by unfold Term.foldValues; simp only [found]⟩, seen)
      | .bvar index => (⟨.bvar index, by unfold Term.foldValues; simp only [found]⟩, seen)
      | .natLit n => (⟨.natLit n, by unfold Term.foldValues; simp only [found]⟩, seen)
      | .strLit text => (⟨.strLit text, by unfold Term.foldValues; simp only [found]⟩, seen)
      | .sort => (⟨.sort, by unfold Term.foldValues; simp only [found]⟩, seen)

/-- With no value to fold, the term itself; otherwise each subterm it shares folded once. -/
def Term.foldValuesShared (values : List (Nat × Term)) (term : Term) : Term :=
  if values.isEmpty then term else
    (foldValuesWalk values term (Squash.mk (Term.Memo.Table.empty _))).1.1

/-- Compiled folding computes the reference function exactly, and its result shares as its
argument does. -/
@[csimp] theorem Term.foldValues_eq_shared : @Term.foldValues = @Term.foldValuesShared := by
  funext values term
  unfold Term.foldValuesShared
  split
  · rename_i empty
    rw [List.isEmpty_iff.1 empty, Term.foldValues_nil]
  · exact (foldValuesWalk values term (Squash.mk (Term.Memo.Table.empty _))).1.2.symm

/-- Source formulas, excluding the branch-specific proof terms. -/
def Text.formulaRefs (text : Text) : List Nat :=
  (text.eraseJustifications.print.flatMap fun
    | .formula term => term.refsDistinct.filterMap fun
      | .fvar id => some id
      | _ => none
    | _ => []).eraseDups

/-- An exact branch transport fixes the outer context, uses unambiguous source names for
branch locals, and shifts later locals by the difference in branch-context sizes. -/
def branchRenaming? (outer : Nat) (source target : Context) (refs : List Nat) :
    Option VariableRenaming := do
  if !(outer ≤ source.next && outer ≤ target.next) then none else pure ()
  if source.filter (·.id < outer) != target.filter (·.id < outer) then none else pure ()
  refs.mapM fun id => do
    if id < outer then return (id, id)
    if source.next ≤ id then return (id, target.next + (id - source.next))
    let entry ← source.find? (·.id == id)
    match target.filter fun e => outer ≤ e.id &&
        e.name.eraseMacroScopes == entry.name.eraseMacroScopes with
    | [image] => some (id, image.id)
    | _ => none

/-- A branch view changes formulas by the checked renaming, recursively through its block
slots. Only justification terms may otherwise differ. -/
def Text.Renamed (mapping : VariableRenaming) (source actual : Text) : Prop :=
  (source.rename mapping.apply).eraseJustifications = actual.eraseJustifications

instance (mapping : VariableRenaming) (source actual : Text) :
    Decidable (Text.Renamed mapping source actual) := inferInstanceAs (Decidable (_ = _))

def Continuation.isGroup (c : Continuation) : Bool :=
  match c.scope with
  | .ordinaryGroup | .inductionGroup _ => true
  | _ => false

/-- The first actual continuation at a shared source place is its template. The certificate
cannot supply an unrelated context or map, and an ambiguous source name refuses transport. -/
def caseTextRenaming? (outer : Nat) (originals : List Continuation) (c : Continuation) :
    Option VariableRenaming := do
  if !c.isGroup then return []
  let source ← originals.find? fun original => original.isGroup && original.place == c.place
  if source.text.eraseJustifications != c.text.eraseJustifications then none else pure ()
  branchRenaming? outer source.ctx c.ctx c.text.formulaRefs

/-- The recomputed source transport for one actual branch. -/
def caseTextView? (outer : Nat) (originals : List Continuation) (c : Continuation)
    (body? : Option Text) : Option Continuation :=
  if c.place.isCaseBody then
    match caseTextRenaming? outer originals c with
    | none => none
    | some mapping =>
      let actual := body?.getD (c.text.rename mapping.apply)
      if Text.Renamed mapping c.text actual then
        some { c with text := actual, place := .transported mapping c.place }
      else none
  else none

/-- The exact source relationship recorded for a transported continuation. -/
def CaseTextView (original actual : Continuation) : Prop :=
  ∃ mapping, actual = { original with text := actual.text, place := .transported mapping original.place } ∧
    Text.Renamed mapping original.text actual.text ∧ original.place.isCaseBody = true

theorem caseTextView?_sound {outer : Nat} {originals : List Continuation}
    {original actual : Continuation} {body? : Option Text}
    (found : caseTextView? outer originals original body? = some actual) :
    CaseTextView original actual := by
  unfold caseTextView? at found
  split at found <;> try contradiction
  rename_i place
  split at found <;> try contradiction
  rename_i mapping mapped
  dsimp only at found
  split at found <;> try contradiction
  rename_i same
  cases found
  exact ⟨mapping, rfl, same, place⟩

inductive CaseTextViews : List Continuation → List Continuation → Prop where
  | nil : CaseTextViews [] []
  | cons {original actual : Continuation} {originals actuals : List Continuation} :
      CaseTextView original actual → CaseTextViews originals actuals →
      CaseTextViews (original :: originals) (actual :: actuals)

/-- One optional filled body for every actual branch, in the original order. -/
def caseTextViews? (outer : Nat) (originals : List Continuation) :
    List Continuation → Option (List Text) → Option (List Continuation)
  | [], none | [], some [] => some []
  | [], some (_ :: _) | _ :: _, some [] => none
  | c :: cs, bodies =>
    (caseTextView? outer originals c (bodies.bind List.head?)).bind fun actual =>
      (caseTextViews? outer originals cs (bodies.map List.tail)).bind fun rest =>
        some (actual :: rest)

theorem caseTextViews?_sound (outer : Nat) (originals : List Continuation) :
    ∀ (source : List Continuation) (bodies : Option (List Text)) (actual : List Continuation),
      caseTextViews? outer originals source bodies = some actual →
      CaseTextViews source actual
  | [], none, _, found | [], some [], _, found => by cases found; exact .nil
  | [], some (_ :: _), _, found | _ :: _, some [], _, found => by cases found
  | c :: cs, none, actual, found => by
    simp only [caseTextViews?, Option.bind_none, Option.map_none, Option.bind_eq_some_iff,
      Option.some.injEq] at found
    obtain ⟨head, chosen, tail, more, rfl⟩ := found
    exact .cons (caseTextView?_sound chosen) (caseTextViews?_sound outer originals cs none tail more)
  | c :: cs, some (body :: bodies), actual, found => by
    simp only [caseTextViews?, Option.bind_some, List.head?_cons, Option.map_some,
      List.tail_cons, Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨head, chosen, tail, more, rfl⟩ := found
    exact .cons (caseTextView?_sound chosen)
      (caseTextViews?_sound outer originals cs (some bodies) tail more)

/-- A checked case step with exact branch-local readings of shared source text. -/
def Step.caseTexts? (outer : Nat) (step : Step) (bodies : Option (List Text)) : Option Step :=
  if step.continuations.any Continuation.isGroup then
    (caseTextViews? outer step.continuations step.continuations bodies).map fun actual =>
      { step with continuations := actual }
  else none

theorem Step.caseTexts?_shape {outer : Nat} {step actual : Step} {bodies : Option (List Text)}
    (found : Step.caseTexts? outer step bodies = some actual) :
    actual.statements = step.statements ∧ actual.obligations = step.obligations ∧
      actual.uses = step.uses ∧ actual.reads = step.reads ∧
      CaseTextViews step.continuations actual.continuations := by
  unfold Step.caseTexts? at found
  split at found <;> try contradiction
  obtain ⟨continuations, viewed, same⟩ := Option.map_eq_some_iff.1 found
  cases same
  exact ⟨rfl, rfl, rfl, rfl, caseTextViews?_sound outer step.continuations _ bodies _ viewed⟩

/-- A context statement and its conjuncts, with the exact proof of each selected component.
These positions follow `Term.parts`; no parent reference substitutes for a projection. -/
def Term.copyParts : Term → Term → List (Term × Term)
  | statement@(.app (.app (.ref (.const `And)) a) b), proof =>
    (statement, proof) ::
      (a.copyParts (.app (.app (.app (.ref (.const `And.left)) a) b) proof) ++
        b.copyParts (.app (.app (.app (.ref (.const `And.right)) a) b) proof))
  | statement, proof => [(statement, proof)]

structure UseCopy where
  useIndex : Nat
  entryIndex : Nat
  partIndex : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Only a claim cut's actual continuation-use pair can select a copy, including its contradiction. The context and
introduced type come from that kernel skeleton, never a caller-supplied type or context.
Selecting a conjunct additionally requires use of its exact projection, with the same
authenticated auxiliary and argument-route environment as every other dependency check. -/
def Step.copyUse (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (step : Step) (choice : UseCopy) :
    Option (Step × Term × Term) :=
  match proof, step.uses[choice.useIndex]?, Γ[choice.entryIndex]? with
  | .note claim _ _ rest, some use, some entry
  | .contradiction claim _ _ rest, some use, some entry =>
    if ((proof matches .contradiction ..) && choice.partIndex != 0) ||
        use != (rest, Γ.next) || entry.kind == .gone || entry.kind == .definition ||
        entry.kind == .replayed then none else
      match (entry.type.copyParts (.ref (.fvar entry.id)))[choice.partIndex]? with
      | none => none
      | some (part, projected) =>
        if choice.partIndex == 0 || rest.usesValue aux projected then
          some ({ step with uses := step.uses.set choice.useIndex (rest, entry.id) }, part, claim)
        else none
  | _, _, _ => none

theorem Step.copyUse_shape {aux : Auxiliaries} {Γ : Context} {proof : Skeleton} {step copied : Step} {choice : UseCopy}
    {part claim : Term} (found : Step.copyUse aux Γ proof step choice = some (copied, part, claim)) :
    copied.statements = step.statements ∧ copied.obligations = step.obligations ∧
      copied.continuations = step.continuations ∧ copied.reads = step.reads := by
  cases proof <;> simp only [Step.copyUse] at found <;> try contradiction
  all_goals
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    cases found
    exact ⟨rfl, rfl, rfl, rfl⟩

deriving instance DecidableEq for BindMetadata
deriving instance DecidableEq for Bind

/-! ## Layers: what a sentence's dimensions add to its move

A sentence's frames, reasons and move are orthogonal:
the move rows read a bare sentence, and a layer row peels one dimension off the sentence's head and
delegates to the row underneath, transforming the step it yields by a pure function. The layers
peel in a fixed order: frames (a label, an aside), then reasons, left to right, then the move. -/

/-- Whether `ReasonHolds` alone checks a reason of an obligation's proof, so that it may stand
before any move with an obligation (`Matches.reason`): a word or a citation. `Because p` and an
operation have a proof, which the proof term records (`Matches.reasoned`), so that `Because p`
has one check before every move; an unfolding and extensionality assert what only
their own rows check. -/
def Reason.checked : Reason → Bool
  | .word _ | .cited _ => true
  | _ => false

/-- Whether a continuation's place reads nothing of its step's first sentence but its slots, the
step's text having `n` sentences after its first: the rest of the text, or a part of it, or a
replay's. A layer changes only the first sentence's frames and reasons, so its step's
continuations stay where they were (`Placed`). -/
def Continuation.withinTail (n : Nat) (c : Continuation) : Bool :=
  match c.place with
  | .rest => decide (c.text.length ≤ n)
  | .from m => decide (m ≤ n)
  | .replay => true
  | _ => false

/-- Whether a reason is the word `Clearly`. -/
def Reason.isClearly : Reason → Bool
  | .word .clearly => true
  | _ => false

/-- The obligations `os`, numbered from `i`, with the reason `r` added to those numbered in
`targets`. -/
def Obligated.addReasonAt (r : Reason) (targets : List Nat) : Nat → List Obligated → List Obligated
  | _, [] => []
  | i, o :: os => (if targets.contains i then { o with reasons := r :: o.reasons } else o) ::
      Obligated.addReasonAt r targets (i + 1) os

/-- The step `s` with the reason `r` added to the obligations it is checked on: the move's own
(`primary`), except `Clearly` of a chain, which speaks of each link (`links`), as the evidence of
each link's statement, not of the chain's. `ReasonsHold` then checks it of each. -/
def Step.addReason (r : Reason) (s : Step) : Step :=
  let targets := if r.isClearly && !s.links.isEmpty then s.links else s.primary
  { s with obligations := Obligated.addReasonAt r targets 0 s.obligations }

/-- What adding a reason leaves of each obligation, all but its reasons, is as it was. -/
theorem Obligated.addReasonAt_map {β : Type} (g : Obligated → β)
    (hg : ∀ (o : Obligated) (rs : List Reason), g { o with reasons := rs } = g o)
    (r : Reason) (targets : List Nat) :
    ∀ (i : Nat) (os : List Obligated), (Obligated.addReasonAt r targets i os).map g = os.map g
  | _, [] => rfl
  | i, o :: os => by
    simp only [Obligated.addReasonAt, List.map_cons,
      Obligated.addReasonAt_map g hg r targets (i + 1) os]
    split <;> simp [hg]

/-- Each obligation of a step with a reason added is one of the step's, its discharge and slot
the same, and conversely. -/
theorem Step.addReason_discharges (r : Reason) (s : Step) :
    (s.addReason r).obligations.map (fun o => (o.discharge?, o.slot)) =
      s.obligations.map (fun o => (o.discharge?, o.slot)) := by
  unfold Step.addReason
  exact Obligated.addReasonAt_map _ (fun _ _ => rfl) r _ 0 s.obligations

theorem Step.addReason_obligation {r : Reason} {s : Step} {o : Obligated}
    (mem : o ∈ (s.addReason r).obligations) :
    ∃ o' ∈ s.obligations, o.discharge? = o'.discharge? ∧ o.slot = o'.slot := by
  have := List.mem_map_of_mem (f := fun o : Obligated => (o.discharge?, o.slot)) mem
  rw [Step.addReason_discharges] at this
  obtain ⟨o', mem', same⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at same
  exact ⟨o', mem', same.1.symm, same.2.symm⟩

theorem Step.addReason_obligation' {r : Reason} {s : Step} {o' : Obligated}
    (mem : o' ∈ s.obligations) :
    ∃ o ∈ (s.addReason r).obligations, o.discharge? = o'.discharge? := by
  have := List.mem_map_of_mem (f := fun o : Obligated => (o.discharge?, o.slot)) mem
  rw [← Step.addReason_discharges r] at this
  obtain ⟨o, mem, same⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at same
  exact ⟨o, mem, same.1⟩

/-- The step `s` with the continuation's dependence on what its move leaves dropped: `Remark:`,
weakening, whose claim the rest need not use. -/
def Step.dropRestUses (s : Step) : Step :=
  { s with
    uses := (s.uses.zipIdx.filter fun (_, i) => !s.restUses.contains i).map (·.1)
    restUses := [] }

/-- The step `s`, whose move leaves a fact, with that fact named `name`, as `nameFact` names it
(`(h) S`, `(2.29) S`, `S, and call this h`): the one continuation's proof begins with the copy
`Rule.note alias H` of the fact, its context's latest entry; the copy's statement is compared
with the fact's, and its goal with the continuation's; the continuation then has the copy, its
dependence on the fact (`restUses`) is on the fact or on the copy (`Skeleton.aliasUse`, the
fact's own source if it is itself a copy), and a block it may replay is the labeled one. None
for a step that leaves no fact. -/
def Step.labelFact (aux : Auxiliaries) (name : Lean.Name) (s : Step) : Option Step :=
  match s.continuations with
  | [c] =>
    match c.place, c.proof, c.ctx with
    | .rest, .note alias H (.leaf (.ref (.fvar k))) rest, e :: _ =>
      if e.id = k ∧ e.kind = .fact then
        let block? := c.previous?.map fun b => { b with label? := some name }
        let source? := e.metadata.aliasOf?.map fun source => Skeleton.leaf (.ref (.fvar source))
        some { s with
          statements := s.statements ++ [(c.ctx, alias, e.type), (c.ctx, H, c.goal)]
          uses := s.uses.zipIdx.map fun (u, i) =>
            if s.restUses.contains i then (rest, rest.aliasUse aux k c.ctx.next source?) else u
          continuations := [{ c with
            ctx := c.ctx.factAlias name alias k, goal := H, proof := rest, previous? := block?
            labeled := block?.toList ++ c.labeled }] }
      else none
    | _, _, _ => none
  | _ => none

/-- What naming a fact keeps of the step: its obligations, and its one continuation's text and
place, the block it may replay relabeled. -/
theorem Step.labelFact_shape {aux : Auxiliaries} {name : Lean.Name} {s s' : Step}
    (h : s.labelFact aux name = some s') :
    s'.obligations = s.obligations ∧ ∃ c, s.continuations = [c] ∧ c.place = .rest ∧
      ∃ c', s'.continuations = [c'] ∧ c'.text = c.text ∧ c'.place = c.place ∧
        c'.previous? = c.previous?.map (fun b => { b with label? := some name }) ∧
        c'.labeled = (c.previous?.map (fun b => { b with label? := some name })).toList ++
          c.labeled := by
  unfold Step.labelFact at h
  split at h
  · rename_i c conts
    split at h
    · split at h
      · cases h
        exact ⟨rfl, c, conts, ‹c.place = .rest›, _, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-! ## The reasoned layer: a reason with a proof

`Because p, S` and an operation before `S` are `Rule.because p G rp (fun reason => S)`
(`Skeleton.because`): the reason, proved by `rp`, is the next fact of the move `S`'s obligations,
and gone from its continuations, which the text after the sentence reads.
-/

/-- A reason whose proof the proof term records (`Rule.because`): `Because p`, `p` known; or an operation on facts, `Applying f
to both sides of h`, whose derived fact `J.derives` gives from the facts it operates on, as the
validator's `walkOperation` compares them. What it relates: the reason, the statement the proof
records, its proof, the name the move's obligations know it by (`reason.1`, which the
elaborator binds it under and no text can write; an operation's fact, the latest, `this`), and the
facts an operation hides from them (`hiddenBy`, ArtaReader's `elabOperation`), which they may not
use. -/
inductive ProofReason (J : Judgments) (sig : Signature) (Γ : Context) :
    Reason → Term → Term → Lean.Name → List Nat → Prop where
  | known {p reason reasonProof : Term} :
      ((∃ e ∈ Γ, e.isFact = true ∧ ∃ part ∈ e.type.parts, J.conv Γ part p) ∨ J.given Γ p ∨
        J.evident Γ p ∨ (∃ proof, KnownProof J Γ proof p)) →
      ProofReason J sig Γ (.fact p) reason reasonProof (.num `reason 1) []
  | operation {op : Lean.Name} {variables : List Lean.Name} {operands : List Term}
      {on : List (Option Cited)} {selection : LatestSelection} {sources : List Term}
      {latest : List Nat} {reason reasonProof : Term} :
      OperatedOn sig Γ on (Γ.equationsAt latest) sources →
      J.latestEquations Γ latest selection →
      J.derives Γ op variables operands sources reason reasonProof →
      ProofReason J sig Γ (.derived op variables operands on selection) reason reasonProof `this
        (hiddenBy sources)

/-- The variables a move binds again from the variable `source`, the copies Mathlib's `wlog`
and a substitution make of a hypothesis they revert, by their authenticated argument routes:
a reason's copies, which the text after its sentence cannot cite either. -/
def Skeleton.reboundFrom (source : Nat) : Skeleton → List Nat
  | .wlog _ _ _ _ _ routes | .substitution _ _ _ _ _ _ _ _ routes =>
    routes.filterMap fun route =>
      if route.branch == 0 && route.source == .ref (.fvar source) then some route.binder else none
  | _ => []

/-- What a proof-shaped reason asks an obligation's proof `proof` to use, the reason being the
context's next variable: `Because p`'s reason, or the original fact its proof projects
(`Skeleton.reasonUse`); an operation's derived fact itself. -/
def Reason.proofUse (aux : Auxiliaries) (Γ : Context) (reasonProof : Term) (proof : Skeleton) :
    Reason → Nat
  | .fact _ => proof.reasonUse aux Γ Γ.next reasonProof
  | _ => Γ.next

/-- The statement a proof-shaped reason writes, which the one the proof records must be: `p` of
`Because p`; none for an operation, whose fact the derivation gives. -/
def Reason.written? : Reason → Option Term
  | .fact p => some p
  | _ => none

/-- The obligations a reason before the move is the next fact of, by number: the move's own
(`primary`), and a chain's links. -/
def Step.reasonedObligations (s : Step) : List Nat := s.primary ++ s.links

/-- Whether no obligation of `s` the reason serves uses one of the facts `hidden`. -/
def Step.avoids (aux : Auxiliaries) (hidden : List Nat) (s : Step) : Bool :=
  s.reasonedObligations.all fun i =>
    match s.obligations[i]? with
    | some o => hidden.all fun h => !o.proof.uses aux (.fvar h)
    | none => true

/-- The obligations `os`, numbered from `i`, with the facts `hidden` gone from the contexts of
those numbered in `targets`. -/
def Obligated.hideAt (hidden targets : List Nat) : Nat → List Obligated → List Obligated
  | _, [] => []
  | i, o :: os => (if targets.contains i then { o with ctx := o.ctx.erase hidden } else o) ::
      Obligated.hideAt hidden targets (i + 1) os

/-- The step of the move `s` after the reason `r`, stating `reason` and proved by `reasonProof`,
the context `Γ`'s next variable: the written reason compared with the proof's, the facts `hidden`
gone from the obligations the reason serves, each of the move's own obligations using it
(`Reason.proofUse`), and the reason, with the copies the move `body` binds again of it, gone from
every continuation's context: the text after the sentence cannot cite it, and `Thus` and the
latest fact do not see it, though the kernel keeps it in scope. -/
def Step.reasonedBy (aux : Auxiliaries) (Γ : Context) (r : Reason) (reason reasonProof : Term)
    (hidden : List Nat) (body : Skeleton) (s : Step) : Step :=
  let gone := Γ.next :: body.reboundFrom Γ.next
  { s with
    statements := s.statements ++ (r.written?.map fun p => (Γ, p, reason)).toList
    obligations := Obligated.hideAt hidden s.reasonedObligations 0 s.obligations
    uses := s.uses ++ s.primary.filterMap fun i =>
      (s.obligations[i]?).map fun o => (o.proof, r.proofUse aux Γ reasonProof o.proof)
    continuations := s.continuations.map fun c => { c with ctx := c.ctx.erase gone } }

/-- What hiding facts leaves of each obligation, all but its context, is as it was. -/
theorem Obligated.hideAt_map {β : Type} (g : Obligated → β)
    (hg : ∀ (o : Obligated) (Γ : Context), g { o with ctx := Γ } = g o)
    (hidden targets : List Nat) :
    ∀ (i : Nat) (os : List Obligated), (Obligated.hideAt hidden targets i os).map g = os.map g
  | _, [] => rfl
  | i, o :: os => by
    simp only [Obligated.hideAt, List.map_cons,
      Obligated.hideAt_map g hg hidden targets (i + 1) os]
    split <;> simp [hg]

/-- Each obligation of a reasoned step is one of the move's, its discharge and slot the same, and
conversely. -/
theorem Step.reasonedBy_discharges (aux : Auxiliaries) (Γ : Context) (r : Reason)
    (reason reasonProof : Term) (hidden : List Nat) (body : Skeleton) (s : Step) :
    (s.reasonedBy aux Γ r reason reasonProof hidden body).obligations.map
        (fun o => (o.discharge?, o.slot)) = s.obligations.map (fun o => (o.discharge?, o.slot)) :=
  Obligated.hideAt_map _ (fun _ _ => rfl) hidden _ 0 s.obligations

theorem Step.reasonedBy_obligation {aux : Auxiliaries} {Γ : Context} {r : Reason}
    {reason reasonProof : Term} {hidden : List Nat} {body : Skeleton} {s : Step} {o : Obligated}
    (mem : o ∈ (s.reasonedBy aux Γ r reason reasonProof hidden body).obligations) :
    ∃ o' ∈ s.obligations, o.discharge? = o'.discharge? ∧ o.slot = o'.slot := by
  have := List.mem_map_of_mem (f := fun o : Obligated => (o.discharge?, o.slot)) mem
  rw [Step.reasonedBy_discharges] at this
  obtain ⟨o', mem', same⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at same
  exact ⟨o', mem', same.1.symm, same.2.symm⟩

theorem Step.reasonedBy_obligation' {aux : Auxiliaries} {Γ : Context} {r : Reason}
    {reason reasonProof : Term} {hidden : List Nat} {body : Skeleton} {s : Step} {o' : Obligated}
    (mem : o' ∈ s.obligations) :
    ∃ o ∈ (s.reasonedBy aux Γ r reason reasonProof hidden body).obligations,
      o.discharge? = o'.discharge? := by
  have := List.mem_map_of_mem (f := fun o : Obligated => (o.discharge?, o.slot)) mem
  rw [← Step.reasonedBy_discharges aux Γ r reason reasonProof hidden body] at this
  obtain ⟨o, mem, same⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at same
  exact ⟨o, mem, same.1⟩

/-- What a claim's body asserts before its ending (`claimBody?`). -/
structure ClaimBody where
  /-- Its statements, obligations and uses: the move's own obligation its `primary`, a chain's
  links its `links`. -/
  step : Step
  /-- The context after the claim, the claim its next fact. -/
  fact : Context
  /-- The block a replay just after the claim may name, `We claim that p` with its block. -/
  block? : Option Block := none
  /-- How many of the sentence's slots the body's discharges take, before its ending's. -/
  slots : Nat
  /-- The ending left to the ending row; none if there is none or the body consumed it. -/
  ending? : Option Ending
  /-- Whether the body closes the goal with no ending written, as a replay's does. -/
  closesUnmarked : Bool := false

/-- Whether a claim's body closes the goal: its ending `, as desired`, or none for a body that
closes unmarked. -/
def ClaimBody.closes (b : ClaimBody) : Bool :=
  match b.ending? with
  | some .desired => true
  | none => b.closesUnmarked
  | _ => false

/-- What a claim's body asserts, the claim `claim` and its proof `proof`, before its ending, in
`Γ`: one link (`linkStep`); a chain, each link with its obligation and the whole an obligation
the links prove (`linksStep`); one link under binders (`underClaim`, `underLinkStep`), with a
contradiction under them when its ending is one (∀-, →- and ¬-introduction within the claim); a
chain under binders; or a replay (`replayStep?`), its body `body?` re-elaborated. The cells of a
claim's body, which every ending row reads alike. -/
def claimBody? (R : Replayable) (Γ : Context) (body? : Option Text) :
    Move → Term → Skeleton → Option ClaimBody
  | .claim (.mk xs [link] ending []), claim, proof =>
    if xs = { names := [] } then
      (linkStep Γ [] 0 link claim proof).map fun s =>
        { step := { s with primary := [0] }, fact := Γ.factFromProof `this claim proof,
          block? := link.block? Γ none, slots := 1, ending? := ending }
    else
      match proof, underClaim xs Γ.next claim with
      | .under binds' p, some (binds, conclusion) =>
        if binds' = binds then
          let under := (underStatements xs Γ.next binds).map (Γ.withBinds [] binds, ·)
          match ending, p with
          | some (.contradiction against (.mk absurdReasons absurdD)),
              .contradiction stated f inner absurd =>
            if f = .falsity ∧ conclusion = .falsity then
              (underLinkStep Γ xs binds [] link stated inner).map fun s =>
                { step := { s with
                    statements := s.statements ++ under,
                    obligations := s.obligations ++
                      [⟨(Γ.withBinds [] binds).fact `this stated, .falsity, some absurdD, absurd,
                        .cited (against.map (Cited.instantiate xs Γ.next)) ::
                          absurdReasons.map (Reason.instantiate xs Γ.next), none, 1⟩],
                    uses := s.uses ++ [(absurd, Γ.next + binds.length)],
                    primary := [0] },
                  fact := Γ.fact `this claim, slots := 1, ending? := none }
            else none
          | _, _ =>
            (underLinkStep Γ xs binds [] link conclusion p).map fun s =>
              { step := { s with statements := s.statements ++ under, primary := [0] },
                fact := Γ.fact `this claim, slots := 1, ending? := ending }
        else none
      | _, _ => none
  | .claim (.mk xs (first :: second :: more) ending []), claim, proof =>
    if xs = { names := [] } then
      match proof with
      | .chain leaves =>
        (linksStep Γ 0 (first :: second :: more) leaves).map fun ls =>
          { step := { ls.append
                { obligations := [⟨Γ, claim, none, .chain leaves, [], none, 0⟩], primary := [0] }
                with links := List.range ls.obligations.length },
            fact := Γ.fact `this claim, slots := more.length + 2, ending? := ending }
      | _ => none
    else
      match proof, underClaim xs Γ.next claim with
      | .under binds' (.chain leaves), some (binds, conclusion) =>
        if binds' = binds then
          (linksStep (Γ.withBinds [] binds) 0
              ((first :: second :: more).map (Link.instantiate xs Γ.next)) leaves).map fun ls =>
            { step := { ls.append
                  { statements := (underStatements xs Γ.next binds).map (Γ.withBinds [] binds, ·),
                    obligations := [⟨Γ.withBinds [] binds, conclusion, none, .chain leaves, [],
                      some Γ, 0⟩],
                    primary := [0] }
                  with links := List.range ls.obligations.length },
              fact := Γ.fact `this claim, slots := more.length + 2, ending? := ending }
        else none
      | _, _ => none
  | .similarly lead stated ψ ending, claim, .similarly lets target replay =>
    (replayStep? R Γ lead stated lets target replay body?).map fun s =>
      { step := s.append { statements := [(Γ, ψ, claim)] }, fact := Γ.fact `this claim,
        slots := 0, ending? := ending, closesUnmarked := true }
  | _, _, _ => none

/-- The table: for each move and each shape of proof it can have, what the step asserts, and,
as the row's premises, what else must hold. Each row says which cell of natural deduction it is.
`R` is what a replay at the text's beginning may name; a row
whose continuation's text begins with the step's own sentence, unframed, hands it on, and one that
completes a block says so to the continuation after it (`Continuation.previous?`, `labeled`). -/
inductive Matches (J : Judgments) (sig : Signature) (aux : Auxiliaries) (R : Replayable) :
    Context → Term → Text → Skeleton → Step → Prop where
  /-- Shared case text is interpreted by its actual branches' checked source transport. -/
  | caseTexts {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {step actual : Step}
      {bodies : Option (List Text)} :
      Matches J sig aux R Γ G text proof step →
      Step.caseTexts? Γ.next step bodies = some actual →
      Matches J sig aux R Γ G text proof actual
  /-- A forward cut may reuse an actually referenced context hypothesis stating its claim,
  or a conjunct of that hypothesis. The scoped type comparison is the existing kernel
  conversion judgment; the checker independently caps its presentation at default transparency. -/
  | copyUse {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {step copied : Step}
      {choice : UseCopy} {part claim : Term} :
      Matches J sig aux R Γ G text proof step →
      Step.copyUse aux Γ proof step choice = some (copied, part, claim) →
      J.conv Γ part claim → Matches J sig aux R Γ G text proof copied
  /-- A case's actual equality transports precede its visible text. The embedding admits
  this wrapper only at that branch and checks every recorded proof. -/
  | prepared {Γ : Context} {G : Term} {text : Text} {proofs : List Term} {body : Skeleton} :
      Matches J sig aux R Γ G text (.prepared proofs body)
        { continuations := [⟨Γ, G, text, body, R.previous?, [], .from text.length, .inherit⟩] }

  /-- The forward cut over any claim body (`claimBody?`): a claim that becomes a fact,
  `φ := j`, its body's obligations, and the rest with the claim the next fact, which it must use
  (dependence, the step's `restUses`). The claim may name its existential's witness, `∃ a, p a,
  taking a = t := j`; a claim with its block, `We claim that p`, completes the block, which the
  rest's first sentence may replay. Its reasons are the `reason` layer's. -/
  | claimNote {Γ : Context} {G G' claim : Term} {m : Move} {b : ClaimBody} {proof rest : Skeleton}
      {text : Text} {body? : Option Text} :
      claimBody? R Γ body? m claim proof = some b → b.ending? = none →
      Matches J sig aux R Γ G (.mk [] none [] m [] :: text) (.note claim G' proof rest)
        (b.step.append
          { statements := [(Γ, G', G)], uses := [(rest, Γ.next)],
            continuations := [⟨b.fact, G', text, rest, b.block?, [], .rest, .inherit⟩],
            restUses := [0] })
  /-- Identity over any claim body, `φ, as desired := j`: the claim is the goal. The claim with
  its goal `G'`, and `G'` with the goal in force, by separate statements. -/
  | claimCloses {Γ : Context} {G G' claim : Term} {m : Move} {b : ClaimBody} {proof : Skeleton}
      {body? : Option Text} :
      claimBody? R Γ body? m claim proof = some b → b.closes = true →
      Matches J sig aux R Γ G [.mk [] none [] m []] (.closes claim G' proof)
        (b.step.append { statements := [(Γ, claim, G'), (Γ, G', G)] })
  /-- Identity up to symmetry, `a = b, as desired` for the goal `b = a`, `Rule.closesSymm`. -/
  | claimClosesSymm {Γ : Context} {G G' claim : Term} {m : Move} {b : ClaimBody}
      {proof : Skeleton} {body? : Option Text} :
      claimBody? R Γ body? m claim proof = some b → b.closes = true →
      Matches J sig aux R Γ G [.mk [] none [] m []] (.closesSymm claim G' proof)
        (b.step.append { statements := [(Γ, G', G)] })
  /-- Identity through the reserved closing bridge, which supplies the goal's existential
  witnesses or combines the claim with facts already known; the bridge is reconstructed
  independently and its exact kernel proof compared. -/
  | claimClosesWith {Γ : Context} {G G' claim bridge : Term} {m : Move} {b : ClaimBody}
      {proof : Skeleton} {body? : Option Text} :
      claimBody? R Γ body? m claim proof = some b → b.closes = true →
      J.derives Γ `Arta.Claims.closing [] [claim, G'] [] (.arrow claim G') bridge →
      Matches J sig aux R Γ G [.mk [] none [] m []] (.closesWith claim G' bridge proof)
        (b.step.append { statements := [(Γ, G', G)] })
  /-- ¬-elimination over any claim body, `φ, which contradicts X := j`: the claim, and a proof of
  `False` from it that uses it and each `X`, in the ending's slot, which closes any goal. The goal
  the proof records is compared with the goal in force by the kernel, as a closing claim's is: a
  case reads its goal reduced where the goal in force is not (SE4's `caseValueCheck_complete`). -/
  | claimContradiction {Γ : Context} {G G' claim : Term} {m : Move} {b : ClaimBody}
      {against : List Cited} {absurdReasons : List Reason} {absurdD : Discharge}
      {proof absurd : Skeleton} {body? : Option Text} :
      claimBody? R Γ body? m claim proof = some b →
      b.ending? = some (.contradiction against (.mk absurdReasons absurdD)) →
      Matches J sig aux R Γ G [.mk [] none [] m []] (.contradiction claim G' proof absurd)
        (b.step.append
          { statements := [(Γ, G', G)],
            obligations := [⟨Γ.fact `this claim, .falsity, some absurdD, absurd,
              .cited against :: absurdReasons, none, b.slots⟩],
            uses := [(absurd, Γ.next)] })
  /-- A checked reason before any move with an obligation (G6): the row underneath reads the
  sentence without it, and the reason is added to the move's own obligations (`Step.addReason`),
  where `ReasonsHold` checks it. A move with no obligation takes no reason: `Thus, let x` and
  `By X, suppose p` have no derivation. -/
  | reason {Γ : Context} {G : Term} {r : Reason} {rs : List Reason} {m : Move} {text : Text}
      {proof : Skeleton} {s : Step} :
      r.checked = true →
      Matches J sig aux R Γ G (.mk [] none rs m [] :: text) proof s →
      s.primary ≠ [] →
      s.continuations.all (·.withinTail text.length) = true →
      Matches J sig aux R Γ G (.mk [] none (r :: rs) m [] :: text) proof (s.addReason r)
  /-- A label naming the fact the move leaves, `(h) S`, `(2.29) S`, `S, and call this h`
  (`Step.labelFact`). A move that leaves no fact takes no label. -/
  | labeled {Γ : Context} {G : Term} {l : Label} {name : Lean.Name} {frames : List Frame}
      {lead : Option String} {rs : List Reason} {m : Move} {cs : List Consequence} {text : Text}
      {proof : Skeleton} {s s' : Step} :
      l.factName? = some name →
      Matches J sig aux R Γ G (.mk frames lead rs m cs :: text) proof s →
      s.labelFact aux name = some s' →
      s.continuations.all (·.withinTail text.length) = true →
      Matches J sig aux R Γ G (.mk (.label l :: frames) lead rs m cs :: text) proof s'
  /-- Weakening, `Remark: S`: the rest need not use what `S` leaves (`Step.dropRestUses`). A
  move whose continuation depends on nothing it leaves takes no remark. -/
  | aside {Γ : Context} {G : Term} {frames : List Frame} {lead : Option String}
      {rs : List Reason} {m : Move} {cs : List Consequence} {text : Text} {proof : Skeleton}
      {s : Step} :
      Matches J sig aux R Γ G (.mk frames lead rs m cs :: text) proof s →
      s.restUses ≠ [] →
      s.continuations.all (·.withinTail text.length) = true →
      Matches J sig aux R Γ G (.mk (.aside :: frames) lead rs m cs :: text) proof s.dropRestUses
  /-- A reason with a proof before any move with an obligation (G6, `Rule.because`): `Because p`
  with `p` known, or an operation's derived fact (`ProofReason`). The row underneath reads the
  sentence without it, in the context with the reason its next fact, against the move's proof;
  the reason is then compared with the text's, the move's own obligations must use it, an
  operation's hidden facts must go unused, and the reason is gone from every continuation
  (`Step.reasonedBy`). A move with no obligation takes no reason. -/
  | reasoned {Γ : Context} {G : Term} {frames : List Frame} {r : Reason} {rs : List Reason}
      {m : Move} {text : Text} {reason reasonProof : Term} {name : Lean.Name}
      {hidden : List Nat} {body : Skeleton} {s : Step} :
      ProofReason J sig Γ r reason reasonProof name hidden →
      Matches J sig aux R (Γ.fact name reason) G (.mk frames none rs m [] :: text) body s →
      s.primary ≠ [] →
      s.avoids aux hidden = true →
      s.continuations.all (·.withinTail text.length) = true →
      Matches J sig aux R Γ G (.mk frames none (r :: rs) m [] :: text)
        (.because reason reasonProof body) (s.reasonedBy aux Γ r reason reasonProof hidden body)

  /-- `If p, then the desired result holds` (ArtaReader's `walkIfDesired`): the forward cut of a
  claim under binders, as `If p, then q` is, read off the claim the same way (`underClaim`), whose
  conclusion is the goal: the text says it is the desired result, and the relation compares it
  with the goal, as ArtaReader's validator does (`isDefEq conclusion target`). -/
  | ifDesired {Γ : Context} {G G' claim conclusion : Term} {xs : Binders} {binds : List Bind}
      {reasons ob : List Reason} {d : Discharge} {proof : Skeleton} {text : Text}
      {rest : Skeleton} :
      xs ≠ { names := [] } →
      underClaim xs Γ.next claim = some (binds, conclusion) →
      Matches J sig aux R Γ G (.mk [] none reasons (.ifDesired xs (.mk ob d)) [] :: text)
        (.note claim G' (.under binds proof) rest)
        { statements := (Γ, G', G) :: (Γ.withBinds [] binds, G, conclusion) ::
            (underStatements xs Γ.next binds).map (Γ.withBinds [] binds, ·),
          obligations := [⟨Γ.withBinds [] binds, conclusion, some d, proof, reasons ++ ob.map (Reason.instantiate xs Γ.next),
            some Γ, 0⟩],
          uses := [(rest, Γ.next)], continuations := [⟨Γ.fact `this claim, G', text, rest, none,
              [], .rest, .inherit⟩] }
  /-- A claim with no ending that states the goal closes it, as `, as desired` does (ArtaReader's
  `useClaim`; its validator requires the claim to state the goal without unfolding, which the
  certificate's comparison records as its transparency, `reducible`). -/
  | unmarkedCloses {Γ : Context} {G : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {xs : Binders} {links : List Link} {cs cs' : List Consequence}
      {proof : Skeleton} :
      proof.closesGoal = true →
      Matches J sig aux R Γ G [.mk frames lead reasons (.claim (.mk xs links none cs)) cs'] proof
        { continuations := [⟨Γ, G, [.mk frames lead reasons
            (.claim (.mk xs links (some .desired) cs)) cs'], proof, R.previous?, [], .rest, .inherit⟩] }
  /-- A claim that completes the proof, `q, completing the proof`: it closes the goal, as `, as
  desired` says, and the whole proof or named current part, with no goals left inside that scope
 , so that in a case split it stands in the last case. -/
  | completingClaim {Γ : Context} {G : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {xs : Binders} {links : List Link} {cs cs' : List Consequence}
      {proof : Skeleton} {completed : Completed} :
      R.completionAllowed completed = true →
      Matches J sig aux R Γ G
        [.mk frames lead reasons (.claim (.mk xs links (some (.completing completed)) cs)) cs'] proof
        { continuations := [⟨Γ, G, [.mk frames lead reasons
            (.claim (.mk xs links (some .desired) cs)) cs'], proof, R.previous?, [], .rest, .inherit⟩] }
  /-- An implicit goal has no written formula to copy from a different case. The actual
  closing claim and closing goal are independently compared with the goal in force. -/
  | desiredImplicit {Γ : Context} {G claim closed : Term} {ob : List Reason}
      {d : Discharge} {proof : Skeleton} :
      Matches J sig aux R Γ G
        [moveSentence [] (.close .desired (some (.mk ob d)))]
        (.closes claim closed proof)
        { primary := [0], statements := [(Γ, claim, G), (Γ, closed, G)],
          obligations := [⟨Γ, claim, some d, proof, ob, none, 0⟩] }
  /-- ¬-elimination on the latest fact, `This contradicts X`, whatever the fact is named (F3): the
  claim is the latest fact, its type compared with the claim by the kernel's equality, as every
  statement is, so that the row reads no binder's name in it, which
  `byContradiction` takes from the text; the goal the proof records compared with the goal in
  force alike, as `claimContradiction`'s is. The contradiction's `this` is the latest fact
  itself, the proof's leaf, and so an authenticated copy of it (`Context.factAlias`): `This
  contradicts h and hn`, `hn` the latest fact, uses `hn` through `this`. -/
  | contradicts {Γ : Context} {G G' claim : Term} {e : Entry} {against : List Cited}
      {absurdReasons : List Reason} {absurdD : Discharge} {absurd : Skeleton} :
      Γ.latestFact? = some e →
      Matches J sig aux R Γ G
        [moveSentence [] (.close (.contradiction against (.mk absurdReasons absurdD)) none)]
        (.contradiction claim G' (.leaf (.ref (.fvar e.id))) absurd)
        { statements := [(Γ, e.type, claim), (Γ, G', G)],
          obligations := [⟨Γ.factAlias `this claim e.id, .falsity, some absurdD, absurd,
              .cited against :: absurdReasons, none, 0⟩],
          uses := [(absurd, Γ.next)] }
  /-- ∃-elimination. `reasons, there exists x such that p := j`, `Choose`: the obligation that it
  exists, using the skeleton's property abstracted over its witness, with the text's property
  checked independently by conversion; the rest has `x` and `hx`, and must use `hx`. A choice states no further property after
  a bound, which only a claim's binding reads (`Binders.further?`). The actual continuation goal
  is independently compared with the inherited goal, as a claim's continuation is. -/
  | exist {Γ : Context} {G G' domain property p : Term} {xs : Binders} {x : Lean.Name}
      {ob : List Reason} {d : Discharge} {proof : Skeleton} {text : Text}
      {rest : Skeleton} :
      xs.names = [x] → xs.property? = some p → xs.further? = none →
      Matches J sig aux R Γ G (moveSentence [] (.bind xs (some (.mk ob d))) :: text)
        (.choose domain property G' proof rest)
        { primary := [0], statements := (Γ.bound x domain, p.instantiate (.ref (.fvar Γ.next)), property) ::
            (xs.choiceTypeStatements Γ.next [domain]).map (Γ, ·) ++ [(Γ, G', G)],
          obligations := [⟨Γ, .exists domain (property.abstract Γ.next), some d, proof, ob, none, 0⟩],
          uses := [(rest, Γ.next + 1)], restUses := [0],
          continuations := [⟨(Γ.bound x domain).fact (hypothesisName x) property, G', text, rest,
              none, [], .rest, .inherit⟩] }
  /-- Pointwise choice: the text's justification proves the statement for each index;
  the reserved operation derives the function's existence by the exact kernel proof. -/
  | existEach {Γ : Context} {G G' domain property p pointwise indexType valueType : Term}
      {indices xs : Binders} {k x indexBinder : Lean.Name} {ob : List Reason} {d : Discharge}
      {written operation : Term} {rest : Skeleton} {text : Text} :
      indices.names = [k] → xs.names = [x] → xs.property? = some p →
      indices.bound? = none → indices.further? = none → indices.property? = none →
      indices.asType? = none → xs.further? = none →
      domain = .pi indexBinder indexType valueType →
      J.derives Γ `Arta.Rule.eachChoice [] [pointwise] [written]
        (.exists domain (property.abstract Γ.next)) (.app operation written) →
      Matches J sig aux R Γ G
        (moveSentence [] (.bindEach indices xs pointwise (.mk ob d)) :: text)
        (.choose domain property G' (.leaf (.app operation written)) rest)
        { primary := [0],
          statements := (Γ.bound x domain,
              (Term.pi k indexType p).instantiate (.ref (.fvar Γ.next)), property) ::
            (indices.typeStatements Γ.next [indexType]).map (Γ, ·) ++
            (xs.choiceTypeStatements Γ.next [valueType]).map (fun (a, b) =>
              (Γ.bound k indexType, a.instantiate (.ref (.fvar Γ.next)),
                b.instantiate (.ref (.fvar Γ.next)))) ++ [(Γ, G', G)],
          obligations := [⟨Γ, pointwise, some d, .leaf written, ob, none, 0⟩],
          uses := [(rest, Γ.next + 1)], restUses := [0],
          continuations := [⟨(Γ.bound x domain).fact (hypothesisName x) property, G', text, rest,
            none, [], .rest, .inherit⟩] }
  /-- ∃-elimination of several witnesses together, `reasons, there exist x, y such that p := j`,
  `Choose x, y such that p`: the obligation that they exist, `∃ x, ∃ y, p`, the first choice's
  existential, which the proof proves meeting every reason; then `Rule.choose` once for each
  witness after the first, each from the property the one before left, `rest.1` (`chooseRest`).
  The rest has the witnesses, their `rest.1`s, and the last property, `hx` after the first
  witness, which is the text's `p` at the witnesses and which the rest must use; a written type
  is each witness's, one for all, `x, y : τ`, or each its own, `(x : α) (y : β)`; no further
  property after a bound, as for `exist`. -/
  | existSeveral {Γ Γ' : Context} {G domain property p last : Term} {xs : Binders}
      {x y : Lean.Name} {more : List Lean.Name} {ob : List Reason} {d : Discharge}
      {proof body rest : Skeleton} {domains : List Term} {text : Text} :
      xs.names = x :: y :: more → xs.property? = some p → xs.further? = none →
      chooseRest (hypothesisName x) ((Γ.bound x domain).fact (.num `rest 1) property) property
        (y :: more) body = some (Γ', domains, last, rest) →
      Matches J sig aux R Γ G (moveSentence [] (.bind xs (some (.mk ob d))) :: text)
        (.choose domain property G proof body)
        { primary := [0], statements := (Γ', p.instantiateAll (chosenVariables Γ.next (more.length + 2)), last) ::
            (xs.choiceTypeStatements Γ.next (domain :: domains)).map (Γ', ·),
          obligations := [⟨Γ, .exists domain (property.abstract Γ.next), some d, proof,
            ob, none, 0⟩],
          uses := [(rest, Γ'.next - 1)], restUses := [0],
          continuations := [⟨Γ', G, text, rest, none, [], .rest, .inherit⟩] }
  /-- The backward cut. `reasons, it suffices to show q := j`: the obligation that `q` implies the
  goal; the rest has the goal `q`. -/
  | suffices {Γ : Context} {G q claim : Term} {ob : List Reason} {d : Discharge}
      {proof : Skeleton} {text : Text} {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.suffices q (.mk ob d) false) :: text)
        (.suffices claim G proof body)
        { primary := [0], statements := [(Γ, q, claim)],
          obligations := [⟨Γ, .arrow claim G, some d, proof, ob, none, 0⟩],
          continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] }
  /-- A backward extensionality step: recompute its exact reduction proof, anchored in the
  emitted kernel skeleton; no supplied proof or arbitrary operation metadata substitutes it. -/
  | sufficesExtensionality {Γ : Context} {G q claim reduction : Term}
      {text : Text} {body : Skeleton} :
      J.derives Γ `Arta.Backward.extensionality [] [claim, G] [] (.arrow claim G) reduction →
      Matches J sig aux R Γ G
        (moveSentence [.extensionality] (.suffices q (.mk [] .implied) false) :: text)
        (.suffices claim G (.leaf reduction) body)
        { statements := [(Γ, q, claim)],
          continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] }
  /-- The backward cut by definition. `We show p`, `It remains to show p`: the
  goal restated as `p`. -/
  | sufficesByDefinition {Γ : Context} {G p statement : Term} {rs : List Reason}
      {onlyGoal : Bool} {text : Text} {body : Skeleton} :
      rs = [] ∨ rs = [.word .definition] →
      Matches J sig aux R Γ G (moveSentence [] (.suffices p (.mk rs .implied) onlyGoal) :: text)
        (.restate statement G body)
        { statements := [(Γ, p, statement), (Γ, statement, G)],
          continuations := [⟨Γ, statement, text, body, none, [], .rest, .inherit⟩] }
  /-- The explicit `By definition` sentence keeps the actual backward-cut bridge. Recompute
  that bridge from the definitions, rather than replacing it by proof irrelevance. -/
  | sufficesDefinition {Γ : Context} {G q claim reduction : Term}
      {text : Text} {body : Skeleton} :
      J.derives Γ `Arta.Backward.definition [] [claim, G] [] (.arrow claim G) reduction →
      Matches J sig aux R Γ G
        (moveSentence [] (.suffices q (.mk [.word .definition] .implied) false) :: text)
        (.suffices claim G (.leaf reduction) body)
        { statements := [(Γ, q, claim)],
          continuations := [⟨Γ, claim, text, body, none, [], .rest, .inherit⟩] }
  /-- ∧-introduction with one side known: `It remains to show q` (D1). -/
  | remainsConjunct {Γ : Context} {G q known remaining : Term} {e : Entry} {text : Text}
      {body : Skeleton} :
      e ∈ Γ → e.kind = .fact →
      (J.conv Γ (.and known remaining) G ∨ J.conv Γ (.and remaining known) G) →
      Matches J sig aux R Γ G (moveSentence [] (.suffices q (.mk [] .implied) true) :: text)
        (.remains known remaining (.ref (.fvar e.id)) body)
        { statements := [(Γ, e.type, known), (Γ, q, remaining)],
          continuations := [⟨Γ, remaining, text, body, none, [], .rest, .inherit⟩] }
  /-- ∀-introduction. `Let x`, `Let x : τ`, `Let x ∈ S` for a goal over `↥S`: the variable
  alone, as the binding states it; then the rest of `Let x, y, …`, and the supposition of `Let x
  be such that p` once its names are introduced, as `Let x. Suppose p.`.
  A further property after a bound or written type is also supposed after the names; it does
  not replace another supposition-property. -/
  | introduce {Γ : Context} {G type bodyGoal : Term} {xs : Binders} {x : Lean.Name}
      {more : List Lean.Name} {text : Text} {body : Skeleton} :
      xs.names = x :: more → BindsAlone J Γ xs type →
      (xs.further? = none ∨ xs.supposition? = none) →
      Matches J sig aux R Γ G (moveSentence [] (.bind xs none) :: text) (.let type bodyGoal body)
        { continuations := [⟨Γ.variable x type, bodyGoal,
            introduceRest xs (.ref (.fvar Γ.next)) more text, body, none, [], .rest, .inherit⟩] }
  /-- ∀-introduction with a hypothesis. `Let x ∈ S`, `Let x > 0`: the variable and `hx`, as the
  binding states them; any further supposition follows the last introduced name. -/
  | introduceSuch {Γ : Context} {G type property bodyGoal : Term} {xs : Binders}
      {x : Lean.Name} {more : List Lean.Name} {text : Text} {body : Skeleton} :
      xs.names = x :: more → BindsWith J Γ x xs type property →
      (xs.further? = none ∨ xs.supposition? = none) →
      Matches J sig aux R Γ G (moveSentence [] (.bind xs none) :: text)
        (.letSuch type property bodyGoal body)
        { continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, bodyGoal,
            introduceRest xs (.ref (.fvar Γ.next)) more text, body, none, [], .rest, .inherit⟩] }
  /-- ∀-introduction with a hypothesis the rest of the goal depends on (`Rule.letSuchDep`), as on a
  proof argument its terms fill from it, `pred n` under `n ≠ 0` (arta-2.md §5): the goal
  `∀ x, ∀ hx : R x, P x hx`, read as `introduceSuch` reads `∀ x, R x → P x`, the rest proving
  `P x hx` with `x` and `hx` the next two variables. -/
  | introduceSuchDep {Γ : Context} {G type property bodyGoal : Term} {xs : Binders}
      {x : Lean.Name} {more : List Lean.Name} {text : Text} {body : Skeleton} :
      xs.names = x :: more → BindsWith J Γ x xs type property →
      (xs.further? = none ∨ xs.supposition? = none) →
      Matches J sig aux R Γ G (moveSentence [] (.bind xs none) :: text)
        (.letSuchDep type property bodyGoal body)
        { continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, bodyGoal,
            introduceRest xs (.ref (.fvar Γ.next)) more text, body, none, [], .rest, .inherit⟩] }
  /-- A definition's introduction. `Let x = t`, `Define x : τ = t`: Lean's `let` and its equation
  `x_def`, a fact never the latest. -/
  | define {Γ : Context} {G t type value : Term} {x : Lean.Name} {type? : Option Term}
      {text : Text} {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.define x type? t none) :: text)
        (.define type value Γ.next body)
        { statements := (Γ, t, value) :: type?.toList.map (Γ, ·, type),
          continuations := [⟨definitionEntry Γ x type value :: Γ.boundValue x type value, G, text, body,
              none, [], .rest, .inherit⟩] }
  /-- A definition of a proof, `Define h = j`: a named fact, no equation. -/
  | defineFact {Γ : Context} {G t statement proof : Term} {h : Lean.Name} {type? : Option Term}
      {text : Text} {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.define h type? t none) :: text)
        (.defineFact statement proof Γ.next body)
        { statements := (Γ, t, proof) :: type?.toList.map (Γ, ·, statement),
          continuations := [⟨Γ.factValue h statement proof, G, text, body, none, [], .rest, .inherit⟩] }
  /-- A definition by formula, `Define x : τ by x v = e := j`: the value, whose construction
  contains the obligation's proof, meets every reason; and what the construction requires is the
  obligation the text discharges, `:= j` its proof as the proof records it. A value the formula
  alone builds, a function, requires nothing, and the text discharges nothing (`.implied`). -/
  | defineBy {Γ : Context} {G τ type spec spec' property value : Term} {x : Lean.Name}
      {ob : List Reason} {d : Discharge} {obligation? : Option (Term × Skeleton)}
      {text : Text} {body : Skeleton} :
      (obligation? = none → d = .implied) →
      Matches J sig aux R Γ G (moveSentence [] (.defineBy x τ spec (.mk ob d)) :: text)
        (.defineBy type spec' property value obligation? body)
        { primary := [0], statements := [(Γ, τ, type), (Γ, .lam .anonymous τ spec, spec')],
          obligations := ⟨Γ, .app spec' value, none, .leaf value, ob, none, 0⟩ ::
            obligation?.toList.map fun (φ, proof) => ⟨Γ, φ, some d, proof, [], none, 0⟩,
          continuations := [⟨(Γ.bound x type).fact (hypothesisName x) property, G, text, body,
              none, [], .rest, .inherit⟩] }
  /-- A definition by properties, `Define x ∈ τ such that P := j`: the obligation that `P`
  specifies a unique value. -/
  | defineUnique {Γ : Context} {G τ type spec spec' uniqueness property : Term} {x : Lean.Name}
      {ob : List Reason} {d : Discharge} {witness : Skeleton} {text : Text}
      {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.defineUnique x τ spec (.mk ob d)) :: text)
        (.defineUnique type spec' uniqueness property witness body)
        { primary := [0], statements := [(Γ, τ, type), (Γ, .lam .anonymous τ spec, spec')],
          obligations := [⟨Γ, .uniquely type spec', some d, witness, ob, none, 0⟩],
          continuations := [⟨(((Γ.bound x type).fact (appendAfter x "_unique")
              uniqueness).fact (hypothesisName x) property), G, text, body, none, [], .rest, .inherit⟩] }
  /-- ∃-introduction. `Take t, u, …`: the goal's existentials at the witnesses, in turn
  (`takeChain`), each that bounds its variable by `Rule.takeBounded`, its bound an obligation, any
  other by `Rule.take`; the sentence has an obligation exactly when a witness has a bound, and its
  one discharge discharges each bound. -/
  | witness {Γ : Context} {G goal : Term} {ts : List Term} {ob? : Option Obligation}
      {statements : List (Term × Term)} {bounds : List (Term × Skeleton)} {text : Text}
      {proof body : Skeleton} :
      ts ≠ [] → takeChain G ts proof = some (statements, bounds, goal, body) →
      bounds.isEmpty = ob?.isNone →
      Matches J sig aux R Γ G (moveSentence [] (.witness ts ob?) :: text) proof
        { statements := statements.map (Γ, ·), obligations := boundObligations Γ bounds ob?,
          continuations := [⟨Γ, goal, text, body, none, [], .rest, .inherit⟩] }
  /-- The same written witness term slot, instantiated at each actual bound obligation. -/
  | witnessBounds {Γ : Context} {G goal written : Term} {ts actual : List Term}
      {reasons : List Reason} {statements : List (Term × Term)}
      {bounds : List (Term × Skeleton)} {text : Text} {proof body : Skeleton} :
      ts ≠ [] → takeChain G ts proof = some (statements, bounds, goal, body) →
      bounds ≠ [] → actual.length = bounds.length →
      Matches J sig aux R Γ G
        (moveSentence [] (.witness ts (some (.mk reasons (.term written)))) :: text) proof
        { statements := statements.map (Γ, ·),
          obligations := boundObligationsAt Γ bounds reasons actual,
          continuations := [⟨Γ, goal, text, body, none, [], .rest, .inherit⟩] }
  /-- ∃!-introduction. `Take t` for a goal that there exists a unique value (`Rule.takeUnique`):
  `t`, then its property, proved by the sentences until their proof closes, then that it is the
  only one, the uniqueness, by the rest, which may begin `To prove uniqueness, S`, the aim the
  uniqueness goal, and only it, answers (ArtaReader's `elabTo` checks the goal's tag; the
  validator's `walkSentence`, `Rule.takeUnique`); its property bounds no variable
  (`uniqueBound?`). -/
  | witnessUnique {Γ : Context} {G t value instantiated uniqueness : Term}
      {whole existenceText uniquenessText : Text} {body uniquenessProof : Skeleton} :
      whole = moveSentence [] (.witness [t] none) :: existenceText ++ uniquenessText →
      G.uniqueBound? = none →
      Matches J sig aux R Γ G whole
        (.take value instantiated body (some (uniqueness, uniquenessProof)))
        { statements := [(Γ, t, value)],
          continuations := [⟨Γ, instantiated, existenceText, body, none, [],
              .from (existenceText.length + uniquenessText.length), .inherit⟩,
            ⟨Γ, uniqueness, uniquenessText.withoutUniquenessAim, uniquenessProof, none, [],
                .rest, .inherit⟩] }
  /-- ∃!-introduction for a goal that there exists a unique value bounded so, `∃! x > 0, P x`
  (`uniqueBound?`, `Rule.takeUniqueBounded`): `Take t`'s bound, the goal's at `t`, an obligation
  of the sentence, as for `∃`, and the existence `P t`, then the uniqueness. -/
  | witnessUniqueBounded {Γ : Context} {G t value bound instantiated uniqueness b rest : Term}
      {rs : List Reason} {d : Discharge} {whole existenceText uniquenessText : Text}
      {boundProof body uniquenessProof : Skeleton} :
      whole = moveSentence [] (.witness [t] (some (.mk rs d))) :: existenceText ++ uniquenessText →
      G.uniqueBound? = some (b, rest) →
      Matches J sig aux R Γ G whole
        (.takeBounded value bound instantiated boundProof body (some (uniqueness, uniquenessProof)))
        { statements := [(Γ, t, value), (Γ, b.instantiate value, bound)],
          obligations := [⟨Γ, bound, some d, boundProof, rs, none, 0⟩],
          continuations := [⟨Γ, instantiated, existenceText, body, none, [],
              .from (existenceText.length + uniquenessText.length), .inherit⟩,
            ⟨Γ, uniqueness, uniquenessText.withoutUniquenessAim, uniquenessProof, none, [],
                .rest, .inherit⟩] }
  /-- →-introduction. `Suppose p`: the goal's hypothesis the next fact. -/
  | suppose {Γ : Context} {G p hypothesis conclusion : Term} {mode : Supposition} {name : Lean.Name}
      {text : Text} {body : Skeleton} :
      mode.hypothesisName? = some name →
      Matches J sig aux R Γ G (moveSentence [] (.suppose p mode) :: text)
        (.suppose hypothesis conclusion body)
        { statements := [(Γ, p, hypothesis)],
          continuations := [⟨Γ.fact name hypothesis, conclusion, text, body, none, [], .rest, .inherit⟩] }
  /-- →-introduction where the rest of the goal depends on the hypothesis, as on an instance
  `FiniteDimensional F W` its later terms use: the goal
  `∀ h : p, q h`, the rest proving `q h`, the hypothesis named as the supposition says. -/
  | supposeDep {Γ : Context} {G p hypothesis bodyGoal : Term} {mode : Supposition}
      {name : Lean.Name} {text : Text} {body : Skeleton} :
      mode.hypothesisName? = some name →
      Matches J sig aux R Γ G (moveSentence [] (.suppose p mode) :: text)
        (.supposeDep hypothesis bodyGoal body)
        { statements := [(Γ, p, hypothesis)],
          continuations := [⟨Γ.fact name hypothesis, bodyGoal, text, body, none, [], .rest, .inherit⟩] }
  /-- The excluded middle. `Now suppose p := j`, a case: the case `¬ p` settled by the obligation,
  then `p` the next fact, named by its clause or `this`, which the rest must use; no
  consequence word before it. -/
  | supposeCase {Γ : Context} {G p case : Term} {ob : List Reason} {d : Discharge}
      {name? : Option Lean.Name} {proof : Skeleton} {text : Text} {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.suppose p (.case (.mk ob d) name?)) :: text)
        (.casesOf case G proof body)
        { primary := [0], statements := [(Γ, p, case)],
          obligations := [⟨Γ, .arrow (.neg case) G, some d, proof, ob, none, 0⟩],
          uses := [(body, Γ.next)], continuations := [⟨Γ.fact (name?.getD `this) case, G, text, body, none,
              [], .rest, .inherit⟩] }
  /-- Symmetry. `reasons, without loss of generality, suppose p := j`: the reduction proved meeting
  every reason (F4), and the rest under the supposition, which it must use. Mathlib's `wlog`
  reverts the context, and its branch binds it again, then the supposition: the rest is in the
  context that binds, its goal the goal at the variables bound again (`wlogGoal`), as a
  definition the context made, `Let c = a`, is bound again with its value and equation. -/
  | withoutLoss {Γ : Context} {G p supposition reductionGoal goal hypothesis : Term}
      {ob : List Reason} {d : Discharge} {reduction : Skeleton} {binds : List Bind}
      {text : Text} {body : Skeleton} {routes : List ReboundRoute} :
      (∃ i b, binds[i]? = some b ∧ J.conv (Γ.withWlogBinds binds routes) b.type supposition ∧
        body.uses aux (.fvar (Γ.next + i)) = true) →
      wlogGoal reductionGoal Γ.next binds.length = some goal →
      wlogReductionHypothesis? reductionGoal = some hypothesis →
      Matches J sig aux R Γ G (moveSentence [] (.suppose p (.withoutLoss (.mk ob d))) :: text)
        (.wlog supposition reductionGoal reduction binds body routes)
        { primary := [0], statements := [(Γ, .neg p, hypothesis)],
          obligations := [⟨Γ, reductionGoal, some d, reduction, ob, none, 0⟩],
          continuations := [⟨Γ.withWlogBinds binds routes, goal, text, body, none, [], .rest, .inherit⟩] }
  /-- ¬-introduction. `Suppose for a contradiction that p`, or `Suppose p`, the goal `¬ p`: the
  supposition, the rest proving `False` and using it. The words for a contradiction assert that
  the rest proves `False`, which this row and `byContradiction` alone give. -/
  | supposeContrary {Γ : Context} {G p hypothesis : Term} {mode : Supposition} {text : Text}
      {body : Skeleton} :
      mode = .plain ∨ mode = .byContradiction →
      Matches J sig aux R Γ G (moveSentence [] (.suppose p mode) :: text)
        (.supposeContrary hypothesis body)
        { statements := [(Γ, p, hypothesis)], uses := [(body, Γ.next)], restUses := [0],
          continuations := [⟨Γ.fact `this hypothesis, .falsity, text, body, none, [], .rest, .inherit⟩] }
  /-- Classical reductio. `Suppose for a contradiction that ¬ q`, the goal `q`. -/
  | byContradiction {Γ : Context} {G p : Term} {text : Text} {body : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.suppose p .byContradiction) :: text)
        (.byContradiction G body)
        { statements := [(Γ, p, .neg G)], uses := [(body, Γ.next)], restUses := [0],
          continuations := [⟨Γ.fact `this p, .falsity, text, body, none, [], .rest, .inherit⟩] }
  /-- ↔-introduction by its directions, `Suppose p. … Conversely, suppose q. …`. -/
  | iff {Γ : Context} {G p q p' q' : Term} {whole forwardText backwardText : Text}
      {backFrames : List Frame} {backLead : Option String} {backMode : Supposition}
      {forward backward : Skeleton} :
      backFrames = [] ∨ backFrames = [.aim .otherDirection] →
      backMode.isConverse = true →
      whole = moveSentence [] (.suppose p' (.direction true)) :: forwardText ++
        .mk backFrames backLead [] (.suppose q' backMode) [] :: backwardText →
      Matches J sig aux R Γ G whole (.iff p q forward backward)
        { statements := [(Γ, p', p), (Γ, q', q)], reads := [backwardText.length + 1],
          continuations := [⟨Γ.fact `this p, q, forwardText, forward, none, [],
              .from (forwardText.length + 1 + backwardText.length), .inherit⟩,
            ⟨Γ.fact `this q, p, backwardText, backward, none, [], .rest, .inherit⟩] }
  /-- A numbered converse retains the alias that the proof introduces for its supposition.
  The alias is the actual preceding hypothesis and its goal annotation is checked. As for
  an unlabelled supposition, the hypothesis need not be used unless the text cites it. -/
  | iffLabeled {Γ : Context} {G p q p' q' backGoal : Term}
      {whole forwardText backwardText : Text} {backFrames : List Frame}
      {backLead : Option String} {backMode : Supposition} {label : Label} {name : Lean.Name}
      {forward backward : Skeleton} :
      backFrames = [] ∨ backFrames = [.aim .otherDirection] →
      backMode.isConverse = true →
      label.factName? = some name →
      whole = moveSentence [] (.suppose p' (.direction true)) :: forwardText ++
        .mk (.label label :: backFrames) backLead [] (.suppose q' backMode) [] :: backwardText →
      Matches J sig aux R Γ G whole
        (.iff p q forward (.note q backGoal (.leaf (.ref (.fvar Γ.next))) backward))
        { statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this q, backGoal, p)],
          reads := [backwardText.length + 1],
          continuations := [⟨Γ.fact `this p, q, forwardText, forward, none, [],
              .from (forwardText.length + 1 + backwardText.length), .inherit⟩,
            ⟨(Γ.fact `this q).factAlias name q Γ.next, backGoal, backwardText,
              backward, none, [], .rest, .inherit⟩] }
  /-- A named first direction, `First suppose p, and call this h`: the alias the proof
  introduces for its supposition, checked as a named converse's is (`iffLabeled`). -/
  | iffForwardLabeled {Γ : Context} {G p q p' q' forwardGoal : Term}
      {whole forwardText backwardText : Text} {backFrames : List Frame}
      {backLead : Option String} {backMode : Supposition} {label : Label} {name : Lean.Name}
      {forward backward : Skeleton} :
      backFrames = [] ∨ backFrames = [.aim .otherDirection] →
      backMode.isConverse = true →
      label.factName? = some name →
      whole = .mk [.label label] none [] (.suppose p' (.direction true)) [] :: forwardText ++
        .mk backFrames backLead [] (.suppose q' backMode) [] :: backwardText →
      Matches J sig aux R Γ G whole
        (.iff p q (.note p forwardGoal (.leaf (.ref (.fvar Γ.next))) forward) backward)
        { statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this p, forwardGoal, q)],
          reads := [backwardText.length + 1],
          continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next, forwardGoal, forwardText,
              forward, none, [], .from (forwardText.length + 1 + backwardText.length), .inherit⟩,
            ⟨Γ.fact `this q, p, backwardText, backward, none, [], .rest, .inherit⟩] }
  /-- Both directions named, `First suppose p, and call this h. … Conversely, suppose q, and call
  this h'`: each alias as `iffForwardLabeled` and `iffLabeled` read one. -/
  | iffBothLabeled {Γ : Context} {G p q p' q' forwardGoal backGoal : Term}
      {whole forwardText backwardText : Text} {backFrames : List Frame}
      {backLead : Option String} {backMode : Supposition} {label backLabel : Label}
      {name backName : Lean.Name} {forward backward : Skeleton} :
      backFrames = [] ∨ backFrames = [.aim .otherDirection] →
      backMode.isConverse = true →
      label.factName? = some name →
      backLabel.factName? = some backName →
      whole = .mk [.label label] none [] (.suppose p' (.direction true)) [] :: forwardText ++
        .mk (.label backLabel :: backFrames) backLead [] (.suppose q' backMode) [] :: backwardText →
      Matches J sig aux R Γ G whole
        (.iff p q (.note p forwardGoal (.leaf (.ref (.fvar Γ.next))) forward)
          (.note q backGoal (.leaf (.ref (.fvar Γ.next))) backward))
        { statements := [(Γ, p', p), (Γ, q', q), (Γ.fact `this p, forwardGoal, q),
            (Γ.fact `this q, backGoal, p)],
          reads := [backwardText.length + 1],
          continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next, forwardGoal, forwardText,
              forward, none, [], .from (forwardText.length + 1 + backwardText.length), .inherit⟩,
            ⟨(Γ.fact `this q).factAlias backName q Γ.next, backGoal, backwardText,
              backward, none, [], .rest, .inherit⟩] }
  /-- ↔-introduction whose second direction the text proves as a whole, `First suppose p. …
  Conversely, if q, then p`: the first direction from its supposition, as for `iff`; then the
  rest proves the implication `q → p`, as a claim of it that closes it does (ArtaReader's `First
  suppose` leaves the other direction a goal of its own). -/
  | iffConverse {Γ : Context} {G p q p' : Term} {whole forwardText backwardText : Text}
      {forward backward : Skeleton} :
      whole = moveSentence [] (.suppose p' (.direction true)) :: forwardText ++ backwardText →
      Matches J sig aux R Γ G whole (.iffConverse p q forward backward)
        { statements := [(Γ, p', p)],
          continuations := [⟨Γ.fact `this p, q, forwardText, forward, none, [],
              .from (forwardText.length + backwardText.length), .inherit⟩,
            ⟨Γ, .pi .anonymous q p, backwardText, backward, none, [], .rest, .inherit⟩] }
  /-- `iffConverse` with its first direction named, `First suppose p, and call this h`, as
  `iffForwardLabeled` reads one. -/
  | iffConverseLabeled {Γ : Context} {G p q p' forwardGoal : Term} {label : Label}
      {name : Lean.Name} {whole forwardText backwardText : Text} {forward backward : Skeleton} :
      label.factName? = some name →
      whole = .mk [.label label] none [] (.suppose p' (.direction true)) [] :: forwardText ++
        backwardText →
      Matches J sig aux R Γ G whole
        (.iffConverse p q (.note p forwardGoal (.leaf (.ref (.fvar Γ.next))) forward) backward)
        { statements := [(Γ, p', p), (Γ.fact `this p, forwardGoal, q)],
          continuations := [⟨(Γ.fact `this p).factAlias name p Γ.next, forwardGoal, forwardText,
              forward, none, [], .from (forwardText.length + backwardText.length), .inherit⟩,
            ⟨Γ, .pi .anonymous q p, backwardText, backward, none, [], .rest, .inherit⟩] }
  /-- =-elimination. `Substituting e for x := j`: the equation `x = e`, and the rest in the
  context the substitution leaves. -/
  | substitute {Γ : Context} {G type e x e' x' goal' : Term} {ob : List Reason} {d : Discharge}
      {equation : Skeleton} {erased : List Nat} {restated : List Bind} {routes : List ReboundRoute}
      {text : Text} {proof : Skeleton} :
      Matches J sig aux R Γ G (moveSentence [] (.substitute [(e, x)] (some (.mk ob d))) :: text)
        (.substitution type x' e' equation erased restated goal' proof routes)
        { statements := [(Γ, x, x'), (Γ, e, e')],
          obligations := [⟨Γ, .eq type x' e', some d, equation, ob, none, 0⟩],
          continuations := [⟨Γ.substituted erased restated routes, goal', text, proof, none, [],
              .rest, .inherit⟩] }
  /-- =-elimination by an equation known, `Substituting e for x`, no justification written: the
  equation `x = e`, or `e = x`, is stated by a fact of the argument or a conjunct of one, whose
  proof the proof's equation is (`KnownEquation`), as ArtaReader reads the latest hypothesis that
  states it; then the rest in the context the substitution leaves. The text
  writes nothing to discharge, and nothing is drafted. -/
  | substituteKnown {Γ : Context} {G type e x e' x' goal' j : Term} {erased : List Nat}
      {restated : List Bind} {routes : List ReboundRoute} {text : Text} {proof : Skeleton} :
      KnownEquation J Γ type x' e' j →
      Matches J sig aux R Γ G (moveSentence [] (.substitute [(e, x)] none) :: text)
        (.substitution type x' e' (.leaf j) erased restated goal' proof routes)
        { statements := [(Γ, x, x'), (Γ, e, e')],
          continuations := [⟨Γ.substituted erased restated routes, goal', text, proof, none, [],
              .rest, .inherit⟩] }
  /-- An ordered substitution sequence, continued in the intermediate context. -/
  | substituteMoreKnown {Γ : Context} {G type e x e' x' goal' j : Term}
      {next : Term × Term} {more : List (Term × Term)} {erased : List Nat}
      {restated : List Bind} {routes : List ReboundRoute} {text : Text} {proof : Skeleton} :
      KnownEquation J Γ type x' e' j →
      Matches J sig aux R Γ G
        (moveSentence [] (.substitute ((e, x) :: next :: more) none) :: text)
        (.substitution type x' e' (.leaf j) erased restated goal' proof routes)
        { statements := [(Γ, x, x'), (Γ, e, e')],
          continuations := [⟨Γ.substituted erased restated routes, goal',
            moveSentence [] (.substitute (next :: more) none) :: text, proof, none, [], .rest, .inherit⟩] }
  /-- One written proof supplies the conjunction from which the first equation is
  actually projected. The remaining pairs are read in the actual intermediate context. -/
  | substituteBundle {Γ : Context} {G type e x e' x' goal' j source : Term}
      {reasons : List Reason} {next : Term × Term} {more : List (Term × Term)}
      {erased : List Nat} {restated : List Bind} {routes : List ReboundRoute} {text : Text} {proof : Skeleton} :
      Matches J sig aux R Γ G
        (moveSentence [] (.substitute ((e, x) :: next :: more)
          (some (.mk reasons (.term source)))) :: text)
        (.substitution type x' e' (.leaf j) erased restated goal' proof routes)
        { statements := [(Γ, x, x'), (Γ, e, e')],
          obligations := [⟨Γ, (substitutionSource (.eq type x' e') j).1,
            some (.term source), .leaf (substitutionSource (.eq type x' e') j).2,
            reasons, none, 0⟩],
          continuations := [⟨Γ.substituted erased restated routes, goal',
            moveSentence [] (.substitute (next :: more) none) :: text, proof, none, [],
            .substitution, .inherit⟩] }
  /-- The supplied conjunction remains inline through a sequence of term rewrites. -/
  | substituteBundleInline {Γ after : Context} {G type x' e' j goal source : Term}
      {e x : Term} {next : Term × Term} {more : List (Term × Term)} {reasons : List Reason}
      {erased : List Nat} {restated : List Bind} {routes : List ReboundRoute} {nodeGoal : Term}
      {rest proof : Skeleton} {text : Text} {statements : List (Context × Term × Term)} :
      inlineSubstitutions (substitutionSource (.eq type x' e') j).2 Γ
        ((e, x) :: next :: more) (.substitution type x' e' (.leaf j) erased restated nodeGoal rest routes) =
          some (statements, after, goal, proof) →
      Matches J sig aux R Γ G
        (moveSentence [] (.substitute ((e, x) :: next :: more)
          (some (.mk reasons (.term source)))) :: text)
        (.substitution type x' e' (.leaf j) erased restated nodeGoal rest routes)
        { statements,
          obligations := [⟨Γ, (substitutionSource (.eq type x' e') j).1,
            some (.term source), .leaf (substitutionSource (.eq type x' e') j).2,
            reasons, none, 0⟩],
          continuations := [⟨after, goal, text, proof, none, [], .rest, .inherit⟩] }
  /-- A result stated as a structure of propositions, `Both p q`, proved by its parts as the
  conjunction of its fields' statements (`Rule.asConjunction`; ArtaReader's `beginPart`, which
  converts it at its first part): the conjunction is its fields', as Lean's environment declares
  them (`Judgments.fields`), what the parts' labels name; then the text, from its first part,
  proves the conjunction. -/
  | asConjunction {Γ : Context} {G result conjunction build : Term} {f : Frame}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {text : Text} {proof : Skeleton} :
      PartLabel 'a' f → J.fields Γ result conjunction →
      Matches J sig aux R Γ G (.mk (f :: frames) lead reasons m cs :: text)
        (.asConjunction result conjunction build proof)
        { statements := [(Γ, result, G)],
          continuations := [⟨Γ, conjunction, .mk (f :: frames) lead reasons m cs :: text, proof,
            R.previous?, [], .rest, .inherit⟩] }
  /-- A proof-part heading converts its obligation to the conjunction of its declared parts,
  retaining the aim so the next row checks exactly what this heading names. -/
  | aimAsConjunction {Γ : Context} {G result conjunction build p : Term}
      {frames : List Frame} {lead : Option String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} {text : Text} {proof : Skeleton} :
      J.premises Γ result conjunction →
      Matches J sig aux R Γ G (.mk (.aim (.goal p) :: frames) lead reasons m cs :: text)
        (.asConjunction result conjunction build proof)
        { statements := [(Γ, result, G)],
          continuations := [⟨Γ, conjunction, .mk (.aim (.goal p) :: frames) lead reasons m cs :: text, proof,
            R.previous?, [], .rest, .inherit⟩] }
  /-- ∧-introduction by parts, `(a) … (b) …`, each part labeled as the part it proves, from `(a)`
  (`PartsAssign`): each part's sentences until its proof closes, the rest with the part a fact
  `part_a`. Where a part's text ends is where its proof does. -/
  | parts {Γ : Context} {G : Term} {f : Frame} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {m : Move} {cs : List Consequence} {text : Text} {proof : Skeleton}
      {conts : List Continuation} :
      PartsAssign R.previous? [] Γ G 'a' (.mk (f :: frames) lead reasons m cs) text proof conts →
      Matches J sig aux R Γ G (.mk (f :: frames) lead reasons m cs :: text) proof
        { continuations := conts }
  /-- `This completes the proof`, after a text whose proof is complete: the sentence speaks of the
  whole proof, of which no goal is open outside its text, so that in a case split it stands in the last case. -/
  | completes {Γ : Context} {G : Term} {whole text : Text} {proof : Skeleton} :
      R.outside = 0 →
      whole = text ++ [completesSentence] →
      Matches J sig aux R Γ G whole proof
        { continuations := [⟨Γ, G, text, proof, R.previous?, [], .from (text.length + 1), .inherit⟩],
          reads := [1] }
  /-- A block of sentences read as one sentence, as `In each case,` frames one:
  the block's sentences, in its slot, prove the goal, a replay at their beginning naming what one
  at the sentence would. -/
  | block {Γ : Context} {G : Term} {body : Text} {proof : Skeleton} :
      Matches J sig aux R Γ G [moveSentence [] (.block body)] proof
        { continuations := [⟨Γ, G, body, proof, R.previous?, [], .block 1 0, .inherit⟩] }
  /-- A consequence, `…, so r`: the claim `r` after the sentence, from the latest fact, under the
  binders its chain records, those of the claim it follows where that claim holds under binders
  (`Consequence`). -/
  | consequence {Γ : Context} {G : Term} {s first next : Sentence} {text : Text}
      {proof : Skeleton} :
      s.splitConsequence = some (first, next) →
      Matches J sig aux R Γ G (s :: text) proof
        { continuations := [⟨Γ, G, first :: next :: text, proof, R.previous?, [], .consequence, .inherit⟩] }
  /-- Elimination of a value's type. `We consider the cases of x (using P)`: the value the text's,
  the eliminator the one it cites or the type's own, the cases the branches. It generalizes only
  what depends on the value, the text naming nothing (`Generalizes`). -/
  | cases {Γ : Context} {G x target : Term} {reasons : List Reason} {proof : Skeleton}
      {view : Context → Context → Prop} {principle? : Option Cited} {eliminator : Lean.Name}
      {erased : SplitBindings} {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} {goalChange? : Option CaseGoalChange} :
      CaseUnfolding J Γ G (.split .cases eliminator target erased branches) reasons proof view →
      EliminatorFor J sig Γ target false principle? eliminator →
      Generalizes Γ x target [] erased →
      CaseValues J (Γ.erase erased) x branches erased.caseValues →
      CasesAssign J .equation view (Γ.erase erased) items [] branches conts views →
      CaseChange J (Γ.erase erased).next reasons views erased.caseGoals erased.routes goalChange? →
      Matches J sig aux R Γ G (moveSentence reasons (.split (.cases x principle?)) :: items)
        proof { statements := [(Γ, x, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items }
  /-- Induction on a value of an inductive type, `We use induction on x`, by the type's own
  principle or the one the text cites, `using P` (the eliminator of an inductive family, §7), and
  generalizing what the text names, `, for every y and z`, and what depends on them
  (`Generalizes`; their domains and conditions checked by `GeneralizedBinders`): some case must use an induction
  hypothesis, or the induction is a case analysis (ArtaReader's `walkStructural`). At indices that
  are not variables (`Rule.structuralAt`), the text says the same: each case's text begins where
  its indices are unified, the proof generalizing through equations the text does not name. A
  principle that takes several targets is applied to the values the text names, `on x, y and z
  using P`, which are the targets the split's marker records, in order (`targetStatements`). -/
  | induction {Γ : Context} {G x target : Term} {principle : Principle}
      {principle? : Option Cited} {generalized : Binders} {kind : SplitKind}
      {eliminator : Lean.Name} {statements : List (Context × Term × Term)}
      {erased : SplitBindings} {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      kind.structural = true →
      principle.cited? = some principle? →
      targetStatements Γ x principle.further target = some statements →
      EliminatorFor J sig Γ target true principle? eliminator →
      Generalizes Γ x target generalized.names erased →
      GeneralizedBinders J Γ generalized →
      CaseValues J (Γ.erase erased) x branches erased.caseValues →
      CasesAssign J .conjuncts (· = ·) (Γ.erase erased) items [] branches conts views →
      (branches.any (·.hasInductive) = true →
        branchesUseInductive aux (Γ.erase erased) erased.routes branches = true) →
      Matches J sig aux R Γ G
        (moveSentence [] (.split (.induction x principle generalized)) :: items)
        (.split kind eliminator target erased branches)
        { statements, continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items }
  /-- Strong induction, along `<`, `We use strong induction on n`, and on an expression's value,
  `on the size of x` its `sizeOf x`: `Rule.induction`, whose one premise, the
  step, binds the value and the induction hypothesis `ih`, then again what the induction
  generalized (`Generalizes`). The text goes on there, with no cases. The original expression
  is compared in the source scope, using the embedding-authenticated induction value; the
  step marker stays in its own scope. The step must use `ih` (ArtaReader's
  `walkInduction`). The text calls the value by the written measure name when present, otherwise
  by the name `Context.inductedName` gives, and the hypothesis `ih`. Along another relation is
  designed, not built. -/
  | inductionAlong {Γ : Context} {G x r target goal : Term} {generalized : Binders}
      {erased : SplitBindings} {value ih : Bind} {binds : List Bind} {c : Lean.Name} {text : Text}
      {name? : Option Lean.Name} {body : Skeleton} :
      J.conv Γ r .natLt →
      ih.fact = true → ih.inductionHypothesis = true →
      Generalizes Γ x (erased.inductionValue?.getD target) generalized.names erased →
      GeneralizedBinders J Γ generalized →
      Matches J sig aux R Γ G
        (moveSentence [] (.split (.induction x (.along r name?) generalized)) :: text)
        (.split .induction `Arta.Rule.induction target erased
          [.mk c (value :: ih :: binds) goal body])
        { statements := [(Γ, x, erased.inductionValue?.getD target)], uses := [(body, Γ.next + 1)],
          continuations := [⟨(Γ.erase erased).withStrongInduction target [name?.getD (Γ.inductedName value x), `ih]
            value ih binds, goal, text, body, none, [], .rest, .inherit⟩] }
  /-- The cases of an expression of an indexed family, `We consider the cases of g 0` for `g : ℕ →
  SizedValue (n + 1)`: ArtaReader names the expression's value first, `obtain
  ⟨value, this⟩ : ∃ x, e = x`, and the cases speak of it, so the value, of the type the cases
  take apart, and its equation, that the expression the cases are of is it, are the context's
  next two variables; then the text, unchanged, is the cases' in that context. The two kernel
  copies of the expression may differ only in lambda, pi, or let bound names. The internal
  obtain pair reserves its kernel numbers without introducing source names or facts. -/
  | obtain {Γ : Context} {G target : Term} {text : Text} {value equation : Bind}
      {kind : SplitKind} {eliminator : Lean.Name} {erased : SplitBindings} {branches : List Branch} :
      (kind = .cases ∨ kind = .inversion) → value.fact = false → value.value? = none →
      equation.fact = true → equation.value? = none →
      equation.type.alphaEq (.eq value.type target (.ref (.fvar Γ.next))) = true →
      Matches J sig aux R Γ G text
        (.obtain value equation (.split kind eliminator target erased branches))
        { continuations := [⟨Γ.afterObtain value equation, G, text,
            .split kind eliminator target erased branches, R.previous?, [], .rest, .inherit⟩] }
  /-- A deferred unfolding scopes across the expression split's obtain binders. Its named
  places must already mention the definitions before those administrative binders are added. -/
  | obtainDeferred {Γ : Context} {G target x : Term} {value equation : Bind}
      {kind : SplitKind} {eliminator : Lean.Name} {erased : SplitBindings} {branches : List Branch}
      {names : List Lean.Name} {places? : Option (List (Option Lean.Name))}
      {principle? : Option Cited} {items : Text} :
      (kind = .cases ∨ kind = .inversion) → value.fact = false → value.value? = none →
      equation.fact = true → equation.value? = none →
      equation.type.alphaEq (.eq value.type target (.ref (.fvar Γ.next))) = true →
      MentionsAt Γ G names places? →
      Matches J sig aux R Γ G
        (moveSentence [.unfolding names places?] (.split (.cases x principle?)) :: items)
        (.unfolding G G [] [] (.obtain value equation
          (.split kind eliminator target erased branches)))
        { continuations := [⟨Γ.afterObtain value equation, G,
            moveSentence [.unfolding names places?] (.split (.cases x principle?)) :: items,
            .unfolding G G [] [] (.split kind eliminator target erased branches),
            R.previous?, [], .rest, .inherit⟩] }
  /-- Inversion, `Inverting h`: the cases of `h`, an unfolding left to each case
  made in it (`CaseUnfolding`), as `walkInversion` reads it. -/
  | inversion {Γ : Context} {G h target : Term} {reasons : List Reason} {proof : Skeleton}
      {view : Context → Context → Prop} {eliminator : Lean.Name} {erased : SplitBindings}
      {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} {goalChange? : Option CaseGoalChange} :
      CaseUnfolding J Γ G (.split .inversion eliminator target erased branches) reasons proof
        view →
      CasesAssign J .inversion view (Γ.erase erased) items [] branches conts views →
      CaseChange J (Γ.erase erased).next reasons views erased.caseGoals erased.routes goalChange? →
      Matches J sig aux R Γ G (moveSentence reasons (.split (.cases h none)) :: items) proof
        { statements := [(Γ, h, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items }
  /-- Simultaneous induction, `We prove the following simultaneously, by induction on x: (a) φ (b)
  ψ`: by the type's own recursor, which has a motive for each of mutually
  inductive types or of the types a nested type is built with; the claims the statements of
  motives, no motive twice (`ClaimsAre`), every other motive `True` of every value, whose cases
  the proof gives outside the text; what it generalizes what depends on the value and its type's
  indices, the text naming nothing (`Generalizes`); the cases of the claims' types taken by the
  text's items, each proving the claim its rule's type concerns, the induction hypothesis for each
  field of a claimed type, cited by its claim's label, `(b) for t`, as the case names it; and some
  case uses an induction hypothesis. `by induction on x, y and z using P` is the same induction by
  the principle the text cites, applied to the values it names, its targets (`Inducted.reading?`),
  a motive for each claim, as a mutual definition's functional induction has. -/
  | simultaneous {Γ : Context} {G target x : Term} {on : Inducted}
      {statements : List (Context × Term × Term)} {principle? : Option Cited}
      {claims : List (Char × Term)}
      {motives : List Term} {witness : List Nat} {eliminator : Lean.Name} {erased : SplitBindings}
      {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      on.reading? Γ target = some (x, statements, principle?) →
      EliminatorFor J sig Γ target true principle? eliminator →
      Generalizes Γ x target [] erased →
      ClaimsAre J Γ motives claims witness → witness.Nodup →
      unclaimedTrivial motives witness = true →
      CasesAssign J .conjuncts (· = ·) (Γ.erase erased) items [] branches conts views →
      (branches.any (·.hasInductive) = true →
        branchesUseInductive aux (Γ.erase erased) erased.routes branches = true) →
      Matches J sig aux R Γ G (moveSentence [] (.split (.simultaneous on claims)) :: items)
        (.split (.simultaneous motives) eliminator target erased branches)
        { statements, continuations := inheritCaseInduction Γ erased.routes 0 branches conts,
          reads := Text.places items }
  /-- Simultaneous induction proving the parts of the goal, `We prove the following
  simultaneously, by induction on h: (a) φ (b) ψ` where no variable in scope is named `h`, `We prove the following simultaneously, by induction on the derivations of J₁ and
  J₂: (a) φ (b) ψ`: the judgments, in order, those of the motives the claims concern, in the order
  the claims first concern them (`JudgmentsAre`); each claim the statement of a motive or, where several
  concern one type, of its part, the motive their conjunction (`ClaimsAre`); every other motive
  `True` of every value; the goal is the conjunction of the claims, in order; each motive's
  recursor, the recursors of the block of the split's eliminator, a recursor of it, by motive
  (`J.recursor`), in the order the claims first concern them, all applied to the same motives and
  cases, which generalize nothing; the cases taken by the text's items, as a simultaneous
  induction's are; and some case uses an induction hypothesis. -/
  | simultaneousParts {Γ : Context} {G : Term} {judgments : List Term}
      {claims : List (Char × Term)}
      {motives : List Term} {witness : List Nat} {eliminator : Lean.Name}
      {eliminators : List Lean.Name}
      {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      JudgmentsAre J Γ motives judgments witness.eraseDups →
      eliminators = witness.eraseDups.map (J.recursor Γ eliminator) →
      ClaimsAre J Γ motives claims witness →
      unclaimedTrivial motives witness = true →
      CasesAssign J .conjuncts (· = ·) Γ items [] branches conts views →
      (branches.any (·.hasInductive) = true → branches.any (·.usesInductive aux Γ) = true) →
      Matches J sig aux R Γ G
        (moveSentence [] (.split (.simultaneous (.derivations judgments) claims)) :: items)
        (.split (.simultaneousParts motives eliminators) eliminator G ({} : SplitBindings) branches)
        { statements := [(Γ, G, claimsConjunction claims)], continuations := conts,
          reads := Text.places items }
  /-- Functional inversion, `We consider how f x was computed`: the cases of
  the definition the proof's term applies, by its functional cases principle (`funCasesName`),
  the text's term the one the proof records; what the split generalizes is what depends on what
  it takes apart, the text naming nothing (`Generalizes`); and its cases taken by the text's
  items, each `Case` stating, whole, conditions its branch tests or anything else it knows
  (`PremiseMode.whole`), the cases the proof omits impossible. -/
  | computation {Γ : Context} {G e target : Term} {f : Lean.Name} {erased : SplitBindings}
      {items : Text} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)} :
      target.headOf = .ref (.const f) →
      Generalizes Γ e target [] erased →
      CasesAssign J .whole (· = ·) (Γ.erase erased) items [] branches conts views →
      Matches J sig aux R Γ G (moveSentence [] (.split (.computed e)) :: items)
        (.split .computation (funCasesName f) target erased branches)
        { statements := [(Γ, e, target)], continuations := inheritCaseInduction Γ erased.routes 0 branches conts, reads := Text.places items }
  /-- ∨-elimination. `reasons, we consider the cases p, q := j`: the disjunction, proved meeting
  every reason, its cases the text's, in turn, each the proof's disjunct, the last the rest of
  the disjunction (`Term.disjunctsN`), as many as the text lists, as ArtaReader's validator compares
  them (`walkDisjunction`); and its cases taken by the text's items (`DisjunctItems`); the proof
  omits none. -/
  | disjunction {Γ : Context} {G statement : Term} {listed : List Term} {reasons ob : List Reason}
      {d : Discharge} {proof : Skeleton} {items : Text} {branches : List Branch} {cases : Step} :
      (statement.disjunctsN listed.length).length = listed.length →
      (∀ b ∈ branches, b.isOmitted = false) →
      DisjunctItems J Γ (statement.disjunctsN listed.length) branches (givenBranches branches) []
        true none items cases →
      Matches J sig aux R Γ G (moveSentence reasons (.split (.listed listed (.mk ob d))) :: items)
        (.disjunction statement proof branches)
        (Step.append
          { statements := (listed.zip (statement.disjunctsN listed.length)).map (Γ, ·),
            obligations := [⟨Γ, statement, some d, proof, reasons ++ ob, none, 0⟩],
            reads := Text.places items } cases)
  /-- ∨-elimination of a disjunction known, `We consider the cases of h`, `h` a proof of `p ∨ q`:
  the proof is by the text's `h`, not the excluded middle, and its cases are taken as listed
  cases are; the proof omits none (ArtaReader's `walkDisjunction`). -/
  | disjunctionOf {Γ : Context} {G h j statement : Term} {items : Text} {branches : List Branch}
      {cases : Step} :
      j.emOf? = none →
      (∀ b ∈ branches, b.isOmitted = false) →
      DisjunctItems J Γ statement.disjuncts branches (givenBranches branches) [] true none items
        cases →
      Matches J sig aux R Γ G (moveSentence [] (.split (.cases h none)) :: items)
        (.disjunction statement (.leaf j) branches)
        (Step.append { statements := [(Γ, h, j)], reads := Text.places items } cases)
  /-- The excluded middle as cases, `We consider the cases p and ¬ p` (§7's classical row): the
  text's first formula is the `p'` of `Classical.em p'` and its second is `¬ p'`, each checked,
  for the proof may omit the case that would state it; and its second is the negation of its
  first, which the checker compares with only reducible definitions unfolded, so that one which
  hides the negation owes its reason (`propositionCasesRow`). The cases are taken as a
  disjunction's are, each beginning where its `if`s on `p` are reduced by its supposition (at
  `Rule.reduced`, where the branch's goal and proof are read). A case the proof omits needs no
  text: its hypotheses make it impossible, or its goal holds (`OmittedCase`). -/
  | propositionCases {Γ : Context} {G p q p' statement : Term} {split : Split} {items : Text}
      {branches : List Branch} {cases : Step} :
      split.proposition? = some (p, q) →
      J.conv Γ q p.not →
      (∀ b ∈ branches, b.isOmitted = true → OmittedCase J Γ b) →
      DisjunctItems J Γ statement.disjuncts branches (givenBranches branches) [] true none items
        cases →
      Matches J sig aux R Γ G (moveSentence [] (.split split) :: items)
        (.disjunction statement (.leaf (.app (.ref (.const `Classical.em)) p')) branches)
        (Step.append { statements := [(Γ, p, p'), (Γ, q, p'.not)], reads := Text.places items }
          cases)
  /-- Listed disjunction cases with one checked context/body view for each actual continuation.
  The ordinary introduction reasons remain fixed when there is no deferred unfolding. Keep the
  source reasons as an independent index so inversion can reject a different sentence move
  before solving the decomposition of its reason list. -/
  | disjunctionViewed {Γ : Context} {G statement : Term} {listed : List Term}
      {sourceReasons front reasons ob : List Reason} {d : Discharge} {reasonProof proof : Skeleton}
      {items : Text} {branches : List Branch} {cases : Step}
      {view : Context → Context → Prop} {actuals : List Continuation} :
      sourceReasons = front ++ reasons →
      (front ≠ [] → reasons = []) →
      CaseUnfolding J Γ G (.disjunction statement reasonProof branches) front proof view →
      (statement.disjunctsN listed.length).length = listed.length →
      (∀ b ∈ branches, b.isOmitted = false) →
      DisjunctItems J Γ (statement.disjunctsN listed.length) branches (givenBranches branches) []
        true none items cases → CaseContinuations view cases.continuations actuals →
      Matches J sig aux R Γ G
        (moveSentence sourceReasons (.split (.listed listed (.mk ob d))) :: items) proof
        (Step.append
          { statements := (listed.zip (statement.disjunctsN listed.length)).map (Γ, ·),
            obligations := [⟨Γ, statement, some d, reasonProof, reasons ++ ob, none, 0⟩],
            reads := Text.places items } { cases with continuations := actuals })
  /-- The known disjunction keeps its original proof while every actual case has its own view. -/
  | disjunctionOfViewed {Γ : Context} {G h j statement : Term} {front : List Reason}
      {proof : Skeleton} {items : Text} {branches : List Branch} {cases : Step}
      {view : Context → Context → Prop} {actuals : List Continuation} :
      CaseUnfolding J Γ G (.disjunction statement (.leaf j) branches) front proof view →
      j.emOf? = none → (∀ b ∈ branches, b.isOmitted = false) →
      DisjunctItems J Γ statement.disjuncts branches (givenBranches branches) [] true none items
        cases → CaseContinuations view cases.continuations actuals →
      Matches J sig aux R Γ G (moveSentence front (.split (.cases h none)) :: items) proof
        (Step.append { statements := [(Γ, h, j)], reads := Text.places items }
          { cases with continuations := actuals })
  /-- Proposition cases retain the comparison of their two formulas, their omitted-case evidence,
  source patterns and every actual proof. Their case contexts are independently unfolded and their
  body views preserve P1. -/
  | propositionCasesViewed {Γ : Context} {G p q p' statement : Term} {split : Split}
      {front : List Reason} {proof : Skeleton} {items : Text} {branches : List Branch}
      {cases : Step} {view : Context → Context → Prop} {actuals : List Continuation} :
      split.proposition? = some (p, q) →
      J.conv Γ q p.not →
      CaseUnfolding J Γ G
        (.disjunction statement (.leaf (.app (.ref (.const `Classical.em)) p')) branches)
        front proof view →
      (∀ b ∈ branches, b.isOmitted = true → OmittedCase J Γ b) →
      DisjunctItems J Γ statement.disjuncts branches (givenBranches branches) [] true none items
        cases → CaseContinuations view cases.continuations actuals →
      Matches J sig aux R Γ G (moveSentence front (.split split) :: items) proof
        (Step.append { statements := [(Γ, p, p'), (Γ, q, p'.not)], reads := Text.places items }
          { cases with continuations := actuals })
  /-- A definitional pre-case restatement keeps hypothesis identifiers. It is supplied from
  the source walk, independently checked, and leaves the original inner proof unchanged. The
  unfolding is of the goal the proof records, `G'`, the goal in force up to the kernel's
  equality, as `unfoldingCases`'s is. -/
  | unfoldingBeforeView {Γ actual : Context} {G G' unfolded : Term} {names : List Lean.Name}
      {places? : Option (List (Option Lean.Name))} {split : Split}
      {items : Text} {body : Skeleton} :
      split.followsUnfolding = true →
      J.conv Γ G' G →
      UnfoldsBeforeView J Γ G' names places? actual unfolded →
      Matches J sig aux R Γ G
        (moveSentence [.unfolding names places?] (.split split) :: items)
        (.unfolding G' unfolded [] [] body)
        { continuations := [⟨actual, unfolded,
            moveSentence [] (.split split) :: items, body,
            R.previous?, [], .rest, .inherit⟩] }
  /-- `Unfolding f in h, we consider the cases of x` (also `in h and the goal`; with no `in`,
  everywhere), where the definitions unfold before the cases: the unfolding the proof records
  is the text's (`UnfoldsBefore`), and the cases are of the context and goal it leaves, at
  `Rule.unfolded` (a conversion, §7's row of definitions). The unfolding starts from the goal the
  proof records, `G'`, which is the goal in force up to the kernel's equality, as a case's goal is
  once its constructor's matches and projections are reduced (`reduceMatches`), and as a claim's
  recorded goal is (`claimNote`). An unfolding that changes nothing before the cases is left to
  each (`CaseUnfolding`). -/
  | unfoldingCases {Γ : Context} {G G' unfolded : Term} {names : List Lean.Name}
      {places? : Option (List (Option Lean.Name))} {erased : List Nat}
      {restated : List Bind} {split : Split} {items : Text}
      {body : Skeleton} :
      split.followsUnfolding = true →
      J.conv Γ G' G →
      UnfoldsBefore J Γ G' names places? erased (restated.map fun b => (b.name, b.type)) unfolded →
      Matches J sig aux R Γ G
        (moveSentence [.unfolding names places?] (.split split) :: items)
        (.unfolding G' unfolded erased restated body)
        { continuations := [⟨(Γ.erase erased).withBinds [] restated, unfolded,
            moveSentence [] (.split split) :: items, body, none, [], .rest, .inherit⟩] }
  /-- A labeled part may leave an unlabeled conjunct after its own proof. The first proof
  retains its written aim, and the rest knows the completed part under its actual name. -/
  | partTail {Γ : Context} {G first second : Term} {c : Char} {outside : Nat}
      {head : Sentence} {whole subText rest : Text} {firstProof restProof : Skeleton} :
      R.part? = some (c, outside) →
      whole = head :: subText ++ rest →
      Matches J sig aux R Γ G whole (.parts first second firstProof restProof)
        { continuations := [⟨Γ, first, head :: subText, firstProof, R.previous?, [],
            .from (subText.length + rest.length + 1), .part c⟩,
          ⟨Γ.fact (partName c) first, second, rest, restProof,
            some ⟨some (partLabelName c), Γ, head :: subText⟩,
            [⟨some (partLabelName c), Γ, head :: subText⟩], .rest, .part (nextPart c)⟩] }
  /-- An aim before parts, `To prove that p, S …`: `p` the first part. -/
  | aimPart {Γ : Context} {G p first second : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {m : Move} {cs : List Consequence} {whole subText rest : Text}
      {firstProof restProof : Skeleton} :
      whole = .mk (.aim (.goal p) :: frames) lead reasons m cs :: subText ++ rest →
      Matches J sig aux R Γ G whole (.parts first second firstProof restProof)
        { statements := [(Γ, p, first)],
          continuations := [⟨Γ, first, .mk frames lead reasons m cs :: subText, firstProof,
              R.previous?, [], .from (subText.length + rest.length + 1), .inherit⟩,
            ⟨Γ.fact `this first, second, rest, restProof, none, [], .rest, .inherit⟩] }
  /-- An aim before a claim, `To prove that p, S …`: the forward cut, `p` proved by the sentences
  from `S`, which the rest must use. -/
  | aimClaim {Γ : Context} {G G' p claim : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {m : Move} {cs : List Consequence} {whole subText restText : Text}
      {proof rest : Skeleton} :
      whole = .mk (.aim (.goal p) :: frames) lead reasons m cs :: subText ++ restText →
      Matches J sig aux R Γ G whole (.note claim G' proof rest)
        { statements := (Γ, G', G) :: [(Γ, p, claim)], uses := [(rest, Γ.next)],
          continuations := [⟨Γ, claim, .mk frames lead reasons m cs :: subText, proof,
              R.previous?, [], .from (subText.length + restText.length + 1), .inherit⟩,
            ⟨Γ.fact `this claim, G', restText, rest, none, [], .rest, .inherit⟩] }
  /-- An aim at the goal, `To prove that p, S …`: the goal restated. -/
  | aimRestate {Γ : Context} {G G' p statement : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {m : Move} {cs : List Consequence} {text : Text} {body : Skeleton} :
      G'.alphaEq G = true →
      Matches J sig aux R Γ G (.mk (.aim (.goal p) :: frames) lead reasons m cs :: text)
        (.restate statement G' body)
        { statements := [(Γ, p, statement), (Γ, statement, G)],
          continuations := [⟨Γ, statement, .mk frames lead reasons m cs :: text, body,
            R.previous?, [], .rest, .inherit⟩] }
  /-- An aim that announces nothing to check, `To do this, S`, `To complete the proof, S`, `To get
  started, S`: `S`. -/
  | aimNothing {Γ : Context} {G : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {m : Move} {cs : List Consequence} {text : Text} {proof : Skeleton} :
      Matches J sig aux R Γ G (.mk (.aim .nothing :: frames) lead reasons m cs :: text) proof
        { continuations := [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, R.previous?, [],
            .rest, .inherit⟩] }
  /-- `To prove the inclusion in the other direction, S` (also of an inequality, `the other
  direction`), for a goal `a = b` of which a fact states one direction, `b ⊆ a` or `b ≤ a`: the
  forward cut of its reverse, `a ⊆ b`, proved by the sentences from `S` until their proof closes,
  then the rest with it, which must use it (ArtaReader's `beginOtherDirection`, `walkOtherDirection`).
  The other direction of an equivalence is its second, after `First suppose` (the `iff` row). -/
  | aimOtherDirection {Γ : Context} {G G' α a b claim reversed x y : Term} {e : Entry}
      {frames : List Frame}
      {lead : Option String} {reasons : List Reason} {m : Move} {cs : List Consequence}
      {whole subText restText : Text} {proof rest : Skeleton} :
      whole = .mk (.aim .otherDirection :: frames) lead reasons m cs :: subText ++ restText →
      G = .eq α a b →
      e ∈ Γ → e.kind = .fact → e.type.sides? = some (x, y) →
      ((J.conv Γ x a ∧ J.conv Γ y b) ∨ (J.conv Γ x b ∧ J.conv Γ y a)) →
      e.type.reversed? = some reversed →
      Matches J sig aux R Γ G whole (.note claim G' proof rest)
        { statements := (Γ, G', G) :: [(Γ, reversed, claim)], uses := [(rest, Γ.next)],
          continuations := [⟨Γ, claim, .mk frames lead reasons m cs :: subText, proof,
              R.previous?, [], .from (subText.length + restText.length + 1), .inherit⟩,
            ⟨Γ.fact `this claim, G', restText, rest, none, [], .rest, .inherit⟩] }
  /-- A supposition's induction clause names the current strong induction's expression or
  bound, or a value visibly below that bound. The comparison is made after the actual
  supposition, which can establish the needed inequality. -/
  | inductionClause {Γ after : Context} {G p target bound : Term} {c : InductionClause}
      {original : Bool} {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {mode : Supposition} {cs : List Consequence} {text : Text} {proof : Skeleton} :
      Γ.strongInduction? = some (target, bound) →
      mode.clauseContext? Γ proof = some after →
      c.correct J after target bound original →
      Matches J sig aux R Γ G
        (.mk (.inductionHypothesis c :: frames) lead reasons (.suppose p mode) cs :: text) proof
        { continuations := [⟨Γ, G, .mk frames lead reasons (.suppose p mode) cs :: text, proof,
            R.previous?, [], .rest, .inherit⟩] }
  /-- →-introduction in a result that the following are equivalent, `Suppose (a) holds` (also
  `First suppose`, `Now suppose`; ArtaReader's `elabSupposeCondition` and `walkCondition`), or the
  condition written as its formula, `Suppose p`, `First suppose p` (`Supposition.conditionIndex?`):
  the forward cut of the implication from the condition, its supposition `this`, proved by the
  sentences from here until it is concluded, the context recording it as open
  (`Context.supposeCondition`); then the rest, with the implication the next fact. The goal states
  the conditions (`Term.conditions?`), the supposition is one of them, the text's statement of it
  is it, and so is the proof's supposition; and no implication is open, one being concluded before
  the next is supposed. The implication records the goals open outside it, those outside the sentence's
  text and the rest after it, unless the conditions' result closes the rest
  (`Skeleton.goals`), as ArtaReader's `walkCondition` counts them, so that its end is read
  over the whole proof of it. -/
  | conditionSuppose {Γ : Context} {G G' list p supposed conclusion condition : Term}
      {conditions : List Term} {mode : Supposition} {k : Nat}
      {whole implicationText restText : Text} {body rest : Skeleton} {n : Lean.Name} :
      G.conditions? = some (list, conditions) → mode.conditionIndex? conditions supposed = some k →
      conditions[k]? = some condition → Γ.openImplication? = none →
      whole = moveSentence [] (.suppose p mode) :: implicationText ++ restText →
      Matches J sig aux R Γ G whole
        (.note (.pi n supposed conclusion) G'
          (.under [⟨`this, supposed, true, false, none⟩] body) rest)
        { statements := (Γ, G', G) :: [(Γ, p, condition), (Γ, condition, supposed)],
          continuations :=
            [⟨Γ.supposeCondition supposed
                ⟨list, k, conclusion, R.outside + rest.goals⟩,
                conclusion, implicationText, body,
                none, [], .from (implicationText.length + restText.length), .inherit⟩,
              ⟨Γ.fact `this (.pi n supposed conclusion), G', restText, rest, none, [], .rest, .inherit⟩] }
  /-- `To prove that (b) holds, S` (also `To complete the proof that (b) holds`), within the
  implication open: the goal is condition (b) of the conditions it is among (ArtaReader's
  `restateCondition`); then `S`. -/
  | aimCondition {Γ : Context} {G condition : Term} {o : OpenImplication} {conditions : List Term}
      {l : Label} {k : Nat} {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {m : Move} {cs : List Consequence} {text : Text} {proof : Skeleton} :
      Γ.openImplication? = some o → o.list.listElements? = some conditions →
      l.conditionIndex? = some k → conditions[k]? = some condition →
      Matches J sig aux R Γ G (.mk (.aim (.label l) :: frames) lead reasons m cs :: text) proof
        { statements := [(Γ, condition, G)],
          continuations := [⟨Γ, G, .mk frames lead reasons m cs :: text, proof, R.previous?, [],
              .rest, .inherit⟩] }
  /-- A standalone `(a) implies (b)` claim states the whole implication between the goal's
  conditions. Its explicit marker distinguishes it from a claim that ends an open implication.
  The proof notes that implication, whose consequent the source names; its continuation must
  consume the new fact, just as for an ordinary forward claim. -/
  | conditionClaim {Γ : Context} {G G' list claim p antecedent consequent : Term}
      {conditions : List Term} {a b : Label} {ka kb : Nat} {reasons ob : List Reason}
      {relation : Option Relation} {d : Discharge} {proof rest : Skeleton} {text : Text} :
      Γ.openImplication? = none → G.conditions? = some (list, conditions) →
      a.conditionIndex? = some ka → b.conditionIndex? = some kb →
      conditions[ka]? = some antecedent → conditions[kb]? = some consequent →
      Matches J sig aux R Γ G
        (.mk [.conditionImplication] none reasons
          (.claim (.mk { names := [] } [.mk relation p none (.mk ob d)]
            (some (.completing (.implication a b))) [])) [] :: text)
        (.note claim G' proof rest)
        { primary := [0],
          statements := [(Γ, G', G), (Γ, p, consequent), (Γ, claim, .arrow antecedent consequent)],
          obligations := [⟨Γ, claim, some d, proof, reasons ++ ob, none, 0⟩],
          uses := [(rest, Γ.next)],
          continuations := [⟨Γ.fact `this claim, G', text, rest, none, [], .rest, .inherit⟩] }
  /-- The end of the implication open, `q, completing the proof that (a) implies (b)` (also
  `proving that`, and `(a) implies (b)` itself, which within the implication states (b)): the
  implication is the one open, from (a), and its conclusion is condition (b), and the proof
  marks its end there (`Rule.implied`, ArtaReader's `concludeImplication`); then the claim closes
  the goal, as `, as desired` says. The end closes the whole proof of the implication: no goal of
  it is open outside the sentence's text, those open being the ones outside the implication
 , so that in a case split
  it stands in the last case. -/
  | impliedClaim {Γ : Context} {G condition : Term} {o : OpenImplication}
      {conditions : List Term} {a b : Label} {ka kb : Nat} {frames : List Frame}
      {lead : Option String} {reasons : List Reason} {xs : Binders} {links : List Link}
      {cs cs' : List Consequence} {closing : Skeleton} :
      Γ.openImplication? = some o → o.list.listElements? = some conditions →
      a.conditionIndex? = some ka → b.conditionIndex? = some kb → ka = o.supposed →
      conditions[kb]? = some condition → R.outside = o.outside →
      Matches J sig aux R Γ G
        [.mk frames lead reasons
          (.claim (.mk xs links (some (.completing (.implication a b))) cs)) cs']
        (.implied o.list ka kb closing)
        { statements := [(Γ, condition, o.conclusion)],
          continuations := [⟨Γ, G, [.mk (Frame.afterImplication frames) lead reasons
            (.claim (.mk xs links (some .desired) cs)) cs'], closing, R.previous?, [], .rest, .inherit⟩] }
  /-- The end of the implication open that completes the whole proof too, `(a) implies (b),
  completing the proof` (ArtaReader's `checkImplied`, then `checkEnding` of `, completing the
  proof`): the claim completes the proof, as `completingClaim` reads it, no goal of the whole
  proof open outside its text (`Replayable.outside`) and no sentence of the text left after it,
  the sentence being the whole of its text; and it ends the implication, the continuation, the
  same claim ending at the implication alone, read by `impliedClaim`, which requires that no goal
  of the implication is open outside the text (`OpenImplication.outside`). The continuation
  keeps the count, the step leaving nothing beside it, so that the two are read of one text. -/
  | impliedCompleting {Γ : Context} {G : Term} {frames : List Frame} {lead : Option String}
      {reasons : List Reason} {xs : Binders} {links : List Link} {a b : Label}
      {cs cs' : List Consequence} {proof : Skeleton} :
      R.outside = 0 →
      Matches J sig aux R Γ G
        [.mk frames lead reasons
          (.claim (.mk xs links (some (.completing (.implicationAndProof a b))) cs)) cs']
        proof
        { continuations := [⟨Γ, G, [.mk frames lead reasons
            (.claim (.mk xs links (some (.completing (.implication a b))) cs)) cs'], proof,
            R.previous?, [], .rest, .inherit⟩] }
  /-- `This completes the proof that (a) implies (b)`: the latest fact closes the goal, ending the
  implication open, from (a), at condition (b), its conclusion (ArtaReader's
  `walkCompletesImplication`), and closing the whole proof of it, as for `impliedClaim`. -/
  | impliedCloses {Γ : Context} {G G' claim condition : Term} {o : OpenImplication} {e : Entry}
      {conditions : List Term} {a b : Label} {ka kb : Nat} :
      Γ.openImplication? = some o → o.list.listElements? = some conditions →
      a.conditionIndex? = some ka → b.conditionIndex? = some kb → ka = o.supposed →
      conditions[kb]? = some condition → R.outside = o.outside → Γ.latestFact? = some e →
      Matches J sig aux R Γ G [moveSentence [] (.close (.completing (.implication a b)) none)]
        (.implied o.list ka kb (.closes claim G' (.leaf (.ref (.fvar e.id)))))
        { statements := [(Γ, condition, o.conclusion), (Γ, e.type, claim), (Γ, claim, G'), (Γ, G', G)] }
  /-- The same implication end may combine its latest fact with earlier facts to close a
  conjunction. The exact closing bridge is reconstructed independently, as for `desiredWith`. -/
  | impliedClosesWith {Γ : Context} {G G' claim condition bridge : Term} {o : OpenImplication} {e : Entry}
      {conditions : List Term} {a b : Label} {ka kb : Nat} :
      Γ.openImplication? = some o → o.list.listElements? = some conditions →
      a.conditionIndex? = some ka → b.conditionIndex? = some kb → ka = o.supposed →
      conditions[kb]? = some condition → R.outside = o.outside → Γ.latestFact? = some e →
      J.derives Γ `Arta.Claims.closing [] [claim, G'] [] (.arrow claim G') bridge →
      Matches J sig aux R Γ G [moveSentence [] (.close (.completing (.implication a b)) none)]
        (.implied o.list ka kb (.closesWith claim G' bridge (.leaf (.ref (.fvar e.id)))))
        { statements := [(Γ, condition, o.conclusion), (Γ, e.type, claim), (Γ, G', G)] }
  /-- A result that the following are equivalent, or that they form a chain of implications,
  closed once the implications shown connect every condition (`Rule.equivalent`,
  `Rule.implications`; ArtaReader's `closeEquivalence?`), by a proof built from them: no sentence of
  the text remains for it. -/
  | conditionsClosed {Γ : Context} {G list : Term} {equivalence : Bool} {proof : Skeleton} :
      Matches J sig aux R Γ G [] (.conditions equivalence list proof)
        { statements := [(Γ, Term.conditionsGoal equivalence list, G)] }
  /-- `We have shown that (a) ⇒ (b) ⇒ …`, the result closed: it names conditions of the proof's
  list, two at least, and each implication it states, the facts give (`Judgments.implication`);
  `, completing the proof` ends the text, and the whole proof, no goal open outside its text, and
  `, which shows that S` states the result (ArtaReader's `walkEquivalent`). -/
  | shown {Γ : Context} {G list : Term} {labels : List Label} {stated : List Term}
      {ending? : Option ShownEnding} {text : Text} {equivalence : Bool} {proof : Skeleton} :
      list.conditionsNamed labels = some stated → 2 ≤ stated.length →
      (∀ p ∈ stated.zip stated.tail, J.implication Γ p.1 p.2) →
      (ending? = some .completing → text = [] ∧ R.outside = 0) →
      Matches J sig aux R Γ G (moveSentence [] (.shown labels ending?) :: text)
        (.conditions equivalence list proof)
        { statements := (ShownEnding.statements G ending?).map (Γ, ·),
          continuations := [⟨Γ, G, text, .conditions equivalence list proof, R.previous?, [],
              .rest, .inherit⟩] }
  /-- A lead word, `Then`, `Now`, which asserts nothing. -/
  | lead {Γ : Context} {G : Term} {frames : List Frame} {w : String} {reasons : List Reason}
      {m : Move} {cs : List Consequence} {text : Text} {proof : Skeleton} :
      Matches J sig aux R Γ G (.mk frames (some w) reasons m cs :: text) proof
        { continuations := [⟨Γ, G, .mk frames none reasons m cs :: text, proof, R.previous?, [],
            .rest, .inherit⟩] }
  /-- Induction with a stated motive, `We use induction on k, proving P for k = a, …, b`: the start, the last value and the statement at each value the text's, and the
  start the pattern of its first case; then `Case a` and its block, which proves the statement at
  `a` with `this : a ≤ b`; then `Case j + 1` and its block, which proves the statement at `j + 1`
  under the binders the proof gives, `j`, named as the text names it, and the three facts `this :
  a ≤ j`, `this : j + 1 ≤ b`, and the induction hypothesis, the statement at `j`, named after `j`
  (`motiveHypothesisName`); and the rest, with `this`, the statement at the last value if there is
  one. The two cases are read by the step, each block a continuation. -/
  | statedMotive {Γ : Context} {G start last state start' last' state' a firstGoal stepGoal
        finishFact : Term} {firstBind j : Bind} {facts : List Bind} {k jName : Lean.Name}
      {firstText stepText restText : Text} {first step finish : Skeleton} :
      firstBind.fact = true → j.fact = false → facts.length = 3 → (∀ b ∈ facts, b.fact = true) →
      Matches J sig aux R Γ G
        (moveSentence [] (.split (.statedMotive k state start last)) ::
          moveSentence [] (.split (.motiveCase (.start a) firstText)) ::
          moveSentence [] (.split (.motiveCase (.next jName) stepText)) :: restText)
        (.statedMotive start' last' state' [firstBind] firstGoal first (j :: facts) stepGoal step
          finishFact finish)
        { statements := [(Γ, start, start'), (Γ, last, last'),
            (Γ, .lam k (.ref (.const `Nat)) state, state'), (Γ, a, start')],
          reads := [restText.length + 2, restText.length + 1],
          continuations := [⟨Γ.fact `this firstBind.type, firstGoal, firstText, first, none, [],
              .block (restText.length + 2) 0, .inherit⟩,
            ⟨Γ.withBinds [jName, `this, `this, motiveHypothesisName jName] (j :: facts), stepGoal,
              stepText, step, none, [], .block (restText.length + 1) 0, .inherit⟩,
            ⟨Γ.fact `this finishFact, G, restText, finish, none, [], .rest, .inherit⟩] }

/-- The terms explicitly named by a cited contradiction, in order. A removed local name cannot
fall back to a constant of the same name. `the definition of x` names what it cites
(`definitionCited?`), as ArtaReader resolves it before the contradiction (`resolvedReason?`): the
equation `x_def` of a value the proof defined, the defining property of one it introduced, or the
library's equation. The ordinary citation check authenticates every reference. -/
def contradictionTerms (sig : Signature) (Γ : Context) (against : List Cited) :
    Option (List Term) :=
  List.flatten <$> against.mapM (m := Option) fun (cited : Cited) => match cited with
    | .result name => match Γ.find? (fun (e : Entry) => e.name == name) with
      | some e => if e.kind == EntryKind.gone then none else some [Term.ref (.fvar e.id)]
      | none => some [Term.ref (.const name)]
    | .term t => some [t]
    | .definitionOf names => names.mapM fun x => (definitionCited? sig Γ x).map Term.ref
    | _ => none

/-- The native cited contradiction, replayed with exactly the written opponents and checked
against the exact erased proof. This judgment does not enlarge `evident`. -/
def CitedContradiction (J : Judgments) (sig : Signature) (Γ : Context) (against : List Cited)
    (statement proof : Term) : Prop :=
  ∃ operands, contradictionTerms sig Γ against = some operands ∧
    J.derives Γ `Arta.Claims.contradiction [] operands [] statement proof

mutual

/-- How the discharge of an obligation `φ` corresponds to its proof, a replay at its beginning
naming what `R` holds: a written justification is the proof's leaf; a draft's proof is whatever
the search found; a block's sentences correspond to the proof, the block's first sentence
following what its sentence follows. -/
inductive Discharges (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Discharge → Skeleton → Prop where
  | term {R : Replayable} {Γ : Context} {φ j : Term} :
      Discharges J sig aux R Γ φ (.term j) (.leaf j)
  | draft {R : Replayable} {Γ : Context} {φ j : Term} :
      Discharges J sig aux R Γ φ .draft (.leaf j)
  | block {R : Replayable} {Γ : Context} {φ : Term} {body : Text} {proof : Skeleton} :
      CorrAt J sig aux R Γ φ body proof → Discharges J sig aux R Γ φ (.block body) proof
  /-- Found by inspection: the statement evident in the context, the proof a leaf, what
  inspection found. -/
  | inspection {R : Replayable} {Γ : Context} {φ j : Term} :
      J.evident Γ φ → Discharges J sig aux R Γ φ .inspection (.leaf j)
  | citedContradiction {R : Replayable} {Γ : Context} {φ j : Term} {against : List Cited} :
      CitedContradiction J sig Γ against φ j →
      Discharges J sig aux R Γ φ (.citedContradiction against) (.leaf j)

/-- The correspondence of a text to a proof, a replay at the text's beginning naming what `R`
holds: one rule. A row of the table says what the step asserts; its statements are equal up to
the kernel's equality, its obligations discharged as the text says and meeting their reasons,
what must be used used, and every continuation corresponds, what a replay at its beginning names
handed on as the row says, and the goals outside it as the step leaves them (`Replayable.into`,
`Replayable.block`). -/
inductive CorrAt (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Text → Skeleton → Prop where
  | step {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step} :
      Matches J sig aux R Γ G text proof s →
      (∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2) →
      (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d →
        Discharges J sig aux (R.block s) o.ctx o.statement d o.proof) →
      (∀ o ∈ s.obligations,
        ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons) →
      (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true) →
      (∀ c ∈ s.continuations, CorrAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof) →
      CorrAt J sig aux R Γ G text proof

end

/-- `Corr J sig aux Γ G text proof`: in the signature `sig`, with the auxiliary lemmas `aux`, the
context `Γ`, and the goal `G`, the text of a proof corresponds to the proof; at its beginning, no
block has been completed for a replay to name. -/
abbrev Corr (J : Judgments) (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term)
    (text : Text) (proof : Skeleton) : Prop :=
  CorrAt J sig aux {} Γ G text proof

/-- That `p` holds of each element of a list, as a conjunction a concrete list unfolds to. -/
def allOf {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | [x] => p x
  | x :: xs => p x ∧ allOf p xs

theorem allOf_mem {α : Type} {p : α → Prop} : ∀ {l : List α}, allOf p l → ∀ x ∈ l, p x
  | [], _, _, h => nomatch h
  | [_], hp, _, .head _ => hp
  | _ :: _ :: _, ⟨hp, _⟩, _, .head _ => hp
  | _ :: y :: ys, ⟨_, hs⟩, x, .tail _ h => allOf_mem (l := y :: ys) hs x h

/-- `CorrAt.step` with each of its assertions a conjunction over its list, as a concrete step's
lists unfold to: how a derivation, and the checker's soundness proof, build one. -/
theorem CorrAt.of {J : Judgments} {sig : Signature} {aux : Auxiliaries} {R : Replayable}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step}
    (m : Matches J sig aux R Γ G text proof s)
    (statements : allOf (fun p => J.conv p.1 p.2.1 p.2.2) s.statements)
    (discharged : allOf (fun o => ∀ d, o.discharge? = some d →
      Discharges J sig aux (R.block s) o.ctx o.statement d o.proof) s.obligations)
    (reasons : allOf (fun o =>
      ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons)
      s.obligations)
    (uses : allOf (fun u => u.1.uses aux (.fvar u.2) = true) s.uses)
    (continuations : allOf (fun c => CorrAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof)
      s.continuations) :
    CorrAt J sig aux R Γ G text proof :=
  .step m (allOf_mem statements) (allOf_mem discharged) (allOf_mem reasons) (allOf_mem uses)
    (allOf_mem continuations)

/-- `CorrAt.of` for a proof's text as a whole. -/
theorem Corr.of {J : Judgments} {sig : Signature} {aux : Auxiliaries} {Γ : Context} {G : Term}
    {text : Text} {proof : Skeleton} {s : Step} (m : Matches J sig aux {} Γ G text proof s)
    (statements : allOf (fun p => J.conv p.1 p.2.1 p.2.2) s.statements)
    (discharged : allOf (fun o => ∀ d, o.discharge? = some d →
      Discharges J sig aux (({} : Replayable).block s) o.ctx o.statement d o.proof) s.obligations)
    (reasons : allOf (fun o =>
      ReasonsHold J sig aux o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons)
      s.obligations)
    (uses : allOf (fun u => u.1.uses aux (.fvar u.2) = true) s.uses)
    (continuations : allOf (fun c =>
      CorrAt J sig aux (({} : Replayable).into s c) c.ctx c.goal c.text c.proof)
      s.continuations) :
    Corr J sig aux Γ G text proof :=
  CorrAt.of m statements discharged reasons uses continuations

/-! Still to come: that a formula's recorded property is its `spec` at `x`.

Implicit branch-value bindings have the `CaseValues` premise, and an unfolding left to the
cases must satisfy `CaseChange`. Case binders retain names; `PremisesKnown` and `caseNames`
assign the hypotheses and labels a case introduces. Named structural groups retain constructor
patterns, and `CasesAssign` covers every written pattern without reusing one.

Read only in part, and why:
- induction along a relation other than `<`, designed, not built;
- of a result that the following are equivalent, a claim about labeled conditions, `(a) and (b)
  are equivalent`, whose labels the formula's elaboration reads, not the relation;
- a label on a sentence other than a claim, as `(h) Suppose p`;
- an operation's claim with a range or an ending, and an equation behind a definition at its
  head (`SameDim u v`), which ArtaReader's `equationType?` unfolds and the model's `isEq` does not;
- for `the definition of x` read as the definition itself, that `x` is a definition, which the
  signature, a list of names, does not say;
- of the blocks a replay may name, those the rows hand on: the block of a claim, of a
  disjunction's `Case`, or of a part, just before the replay at its level, and the labeled blocks
  completed at its level or an enclosing one. Not handed on, and so not replayable here though
  ArtaReader replays them: a labeled block inside an earlier block, as `(A) We claim` within the
  previous case, for `As in (A)`; the previous case of a value's cases or an induction, for a
  `Similarly` beginning a case (the items take the branches in any order, so the item before is
  not the branch before); and, within a replay, the block before the replayed one, which ArtaReader's
  `find?` would give a `Similarly` beginning the replayed text;
- that a variable a replay keeps is the variable it was, not another of the same number in
  another branch, or one that a later variable of its name hides here, where ArtaReader reads the
  name again: the model's variables are numbers, its contexts positions;
- a label on a replay, `(2.29) Similarly, q`, and a replay in a remark.

A chain's range is its binders (`claimBody?`, a chain under binders). -/

end ArtaSemantics
