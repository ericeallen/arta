import Arta.Host

/-! Start with reasons and the mutually recursive grammar of proofs and justifications.
The second half describes library declarations, what meets a reason, and how an input is read. -/
namespace Arta
open Term Telescope
/-- Supplied readings are deliberately distinct from written parse trees. -/
inductive Input where
  /-- A written term that the host reader must interpret. -/
  | written (s : String)
  /-- A host term supplied by elaboration whose typing the rule checks. -/
  | supplied (e : Term)
  deriving DecidableEq, Repr
/-- The connective tells whether the step must use some preceding fact. -/
inductive Word where
  /-- A step with no additional occurrence requirement. -/
  | plain
  /-- The step must use some fact from the telescope. -/
  | hence
  deriving DecidableEq, Repr
/-- A citation names a library result, a data constant, or a local definition. -/
inductive Citation where
  /-- Cite the result r. -/
  | result (r : Name)
  /-- Cite the data constant f or one of its declared equations. -/
  | data (f : Name)
  /-- Cite the local definition x or its marked equation. -/
  | definition (x : Name)
  deriving DecidableEq, Repr
/-- A reason R records its connective, the named facts and the citations. -/
structure Reason where
  word : Word
  facts : List Name
  citations : List Citation
  deriving DecidableEq, Repr
/-- The mode m determines whether the continuation must use the intermediate claim. -/
inductive HaveMode where
  /-- The continuation must use the fact. -/
  | arg
  /-- The continuation may omit the fact. -/
  | remark
  deriving DecidableEq, Repr
/-- An application head c is a local fact or a library result at a universe instance. -/
inductive Head where
  /-- Use a local fact as the head. -/
  | fact (h : Name)
  /-- Use a library result at its universe instance. -/
  | result (r : Name) (us : List Level)
  deriving DecidableEq, Repr
namespace Head
/-- Interpret a local head as a free variable and a result as a signature constant. -/
def term : Head → Term
  | .fact h => .free h
  | .result r us => .const r us
end Head

/-- A split part binds its label in the following parts and proves the corresponding field. -/
structure SplitPart (P : Type) where
  label : Name
  proof : P
  deriving Inhabited

/-- Display a part as its label paired with its proof. -/
instance [Repr P] : Repr (SplitPart P) where
  reprPrec p := reprPrec (p.label, p.proof)

/-- A case arm names its case and binds the listed names in its proof, in order. -/
structure CaseArm (P : Type) where
  caseName : Name
  binders : List Name
  proof : P
  deriving Inhabited

/-- Display an arm as its case, binders and proof. -/
instance [Repr P] : Repr (CaseArm P) where
  reprPrec a := reprPrec (a.caseName, a.binders, a.proof)

mutual
  /-- A justification j supplies a term, an application, a tuple or a closer call. -/
  inductive Justification where
    /-- Read the input t. -/
    | term (t : Input)
    /-- Apply c to the written arguments. -/
    | app (c : Head) (as : List Argument)
    /-- Construct the tuple from its ordered components. -/
    | tuple (bs : List Component)
    /-- Call κ with the bracketed inputs. -/
    | closer (κ : Name) (ts : List Input)
    deriving Repr
  /-- An application argument a is a term, a data hole or a closer call. -/
  inductive Argument where
    /-- Read an explicit argument. -/
    | term (t : Input)
    /-- Record the host term chosen for a data hole. -/
    | hole
    /-- Supply a proposition-valued argument with a closer. -/
    | closer (κ : Name) (ts : List Input)
    deriving Repr
  /-- A tuple component b is a term or a justification. -/
  inductive Component where
    /-- Read a field value. -/
    | term (t : Input)
    /-- Justify a proposition-valued field. -/
    | just (j : Justification)
    deriving Repr
  /-- An obligation accepts a justification j or a proof block {p}. -/
  inductive JustificationForm where
    /-- Discharge the obligation directly with j. -/
    | just (j : Justification)
    /-- Discharge the obligation with the block {p}. -/
    | block (p : Proof)
    deriving Repr
  /-- A core proof p consists of the ten sentence forms below. -/
  inductive Proof where
    /-- Prove φ by J and bind h in the continuation p. -/
    | «have» (m : HaveMode) (R : Reason) (h : Name) (φ : Input) (J : JustificationForm) (p : Proof)
    /-- State the final claim φ and prove it by J. -/
    | show (R : Reason) (φ : Input) (J : JustificationForm)
    /-- Reduce the goal to φ by J, then prove φ with p. -/
    | suffices (R : Reason) (φ : Input) (J : JustificationForm) (p : Proof)
    /-- Introduce the data variable x : A in p. -/
    | «let» (x : Name) (A : Input) (p : Proof)
    /-- Introduce the hypothesis h : φ in p. -/
    | suppose (h : Name) (φ : Input) (p : Proof)
    /-- Choose a witness x and a proof h of its property for use in p. -/
    | choose (R : Reason) (x : Name) (A : Input) (h : Name) (φ : Input) (J : JustificationForm) (p : Proof)
    /-- Supply the witness a and continue at the instantiated goal. -/
    | take (a : Input) (p : Proof)
    /-- Define x by a and name its equation h in p. -/
    | letDef (x h : Name) (a : Input) (p : Proof)
    /-- Prove the labeled fields in dependency order. -/
    | split (parts : List (SplitPart Proof))
    /-- Apply E to the targets, with generalized variables, parameters, an optional side
    obligation and one proof per arm. -/
    | cases (xs vs : List Name) (E : Name) (bs : List Input) (R : Reason)
        (sideJ : Option JustificationForm) (arms : List (CaseArm Proof))
    deriving Repr
end

/-- Use a supplied Prop when a total list lookup needs a default input. -/
instance : Inhabited Input := ⟨.supplied .prop⟩
/-- Use a hole as the default argument for total list lookup. -/
instance : Inhabited Argument := ⟨.hole⟩
/-- Use a term as the default component for total list lookup. -/
instance : Inhabited Component := ⟨.term default⟩
/-- Use a show step as the default proof for total list lookup. -/
instance : Inhabited Proof := ⟨.show ⟨.plain, [], []⟩ default (.just (.term default))⟩

namespace Term
/-- Simultaneous substitution replaces only free names, never bound indices. -/
def substMany (σ : List (Name × Term)) : Term → Term
  | .free x => (σ.lookup x).getD (.free x)
  | .app f a => .app (substMany σ f) (substMany σ a)
  | .pi A B => .pi (substMany σ A) (substMany σ B)
  | .lam A b => .lam (substMany σ A) (substMany σ b)
  | .letE A a b => .letE (substMany σ A) (substMany σ a) (substMany σ b)
  | t => t
end Term
namespace Telescope
/-- Form Π Δ · G, retaining local definitions as lets. -/
def pi : Telescope → Term → Term
  | [], G => G
  | e :: Δ, G => match e.value with
    | none => Term.all e.name e.type (pi Δ G)
    | some a => Term.lets e.name e.type a (pi Δ G)
/-- Form λ Δ · e, retaining local definitions as lets. -/
def lambda : Telescope → Term → Term
  | [], e => e
  | d :: Δ, e => match d.value with
    | none => Term.lambda d.name d.type (lambda Δ e)
    | some a => Term.lets d.name d.type a (lambda Δ e)
/-- The arguments ⟨Δ⟩ are the free names of entries without a definiens. -/
def arguments (Δ : Telescope) : List Term :=
  Δ.filterMap fun e => if e.value.isNone then some (.free e.name) else none
/-- Substitute simultaneously in every type and definiens of Δ. -/
def substMany (σ : List (Name × Term)) (Δ : Telescope) : Telescope := Δ.map fun e =>
  { e with type := Term.substMany σ e.type, value := e.value.map (Term.substMany σ) }
end Telescope

/-- Fixed identifiers here belong to the model's signature, not Lean's environment. -/
inductive Builtin where
  /-- Sequence a claim and its continuation. -/
  | note
  /-- Apply a reduction of the goal. -/
  | suffices
  /-- Eliminate an existential proof into the goal. -/
  | choose
  /-- Introduce an existential witness. -/
  | take
  /-- The host existential quantifier. -/
  | exists
  /-- Host negation. -/
  | not
  /-- The empty proposition. -/
  | false
  /-- Host equality. -/
  | eq
  /-- Reflexivity of host equality. -/
  | refl
  deriving DecidableEq, Repr
namespace Builtin
/-- Only distinctness matters for these fixed identifiers. Identifier 4 is unused. -/
def name : Builtin → Name
  | .note => 0 | .suffices => 1 | .choose => 2 | .take => 3
  | .exists => 5 | .not => 6 | .false => 7 | .eq => 8 | .refl => 9
/-- Use a builtin constant at the given universe instance. -/
def term (b : Builtin) (us : List Level := []) : Term := .const b.name us
/-- Build Exists A P at the universe level of A. -/
def existsTerm (u : Level) (A P : Term) : Term := Term.apps (term .exists [u]) [A, P]
/-- Build Eq A a b at the universe level of A. -/
def eqTerm (u : Level) (A a b : Term) : Term := Term.apps (term .eq [u]) [A, a, b]
/-- Build the host term Not G. -/
def notTerm (G : Term) : Term := .app (term .not) G
/-- Polymorphic types are built with fresh internal free names, then closed. -/
def type (b : Builtin) (u : Level := 0) : Term :=
  let domainId : Name := 100
  let predicateId : Name := 101
  let goalId : Name := 102
  let witnessId : Name := 103
  let A := Term.free domainId
  let P := Term.free predicateId
  let G := Term.free goalId
  let x := Term.free witnessId
  match b with
  | .note => Term.all domainId .prop (Term.all goalId .prop (Term.arrow A (Term.arrow (Term.arrow A G) G)))
  | .suffices => Term.all domainId .prop (Term.all goalId .prop (Term.arrow (Term.arrow A G) (Term.arrow A G)))
  | .exists => Term.all domainId (.sort u) (Term.arrow (Term.arrow A .prop) .prop)
  | .not => Term.arrow .prop .prop
  | .false => .prop
  | .eq => Term.all domainId (.sort u) (Term.arrow A (Term.arrow A .prop))
  | .refl => Term.all domainId (.sort u) (Term.all witnessId A (eqTerm u A x x))
  | .choose => Term.all domainId (.sort u) (Term.all predicateId (Term.arrow A .prop)
      (Term.all goalId .prop (Term.arrow (existsTerm u A P)
        (Term.arrow (Term.all witnessId A (Term.arrow (.app P x) G)) G))))
  | .take => Term.all domainId (.sort u) (Term.all predicateId (Term.arrow A .prop)
      (Term.all witnessId A (Term.arrow (.app P x) (existsTerm u A P))))
end Builtin

/-- A declared single-constructor unit. No theorem assumes its applications sound. -/
structure SingleConstructor where
  typeName : Name
  constructor : Name
  levels : List Level
  parameters : Telescope
  fields : Telescope
  resultSort : Level
  noDefinitions : ∀ e ∈ parameters ++ fields, e.value = none
  distinct : (parameters ++ fields).names.Nodup

/-- Apply the declared type constructor to its parameters. -/
def SingleConstructor.result (s : SingleConstructor) : Term :=
  Term.apps (.const s.typeName s.levels) s.parameters.arguments

/-- The type constructor abstracts over the parameters and returns its declared sort. -/
def SingleConstructor.typeType (s : SingleConstructor) : Term := s.parameters.pi (.sort s.resultSort)
/-- The constructor abstracts over the parameters and fields and returns the applied type. -/
def SingleConstructor.constructorType (s : SingleConstructor) : Term :=
  s.parameters.pi (s.fields.pi s.result)

/-- A role locates an eliminator argument in the displayed case rule. -/
inductive BinderRole where
  /-- A parameter read before case analysis. -/
  | parameter
  /-- The predicate applied to the targets. -/
  | motive
  /-- The premise proved by arm i. -/
  | minor (i : Nat)
  /-- The variable analyzed at position i. -/
  | target (i : Nat)
  /-- The optional side obligation. -/
  | side
  deriving DecidableEq, Repr, Inhabited
/-- An eliminator records its original binder order, roles, target types and the names and arities
of its cases. -/
structure Eliminator where
  name : Name
  levels : List Level
  binders : Telescope
  roles : List BinderRole
  roleCount : roles.length = binders.length
  motiveName : Name
  targets : Telescope
  caseNames : List Name
  binderCounts : List Nat
  caseCount : caseNames.length = binderCounts.length
  codomain : Term
  /-- Permutation indexes for the displayed order (parameters, motive, minors,
  targets, side); original binders retain their types and names. -/
  displayed : List Nat
  permutation : displayed.Perm (List.range binders.length)

namespace Eliminator
/-- Select the binders with a given role in declaration order. -/
def entries (E : Eliminator) (role : BinderRole) : Telescope :=
  (E.binders.zip E.roles).filterMap fun p => if p.2 = role then some p.1 else none
/-- Select the original positions of binders with a given role. -/
def indices (E : Eliminator) (role : BinderRole) : List Nat :=
  (List.range E.binders.length).filter fun i => E.roles[i]! == role
/-- The role and arity checks give the declared shape. The last three clauses are D0, D1 and D2.
D0 allows parameter types to depend only on parameters among the binders. D1 excludes target and
side names from motive and minor types. D2 excludes each minor name from every later binder type. -/
def Valid (E : Eliminator) : Prop :=
  (∀ e ∈ E.binders, e.type.locallyClosedAt 0) ∧
  E.binders.names.Nodup ∧ (∀ e ∈ E.binders, e.value = none) ∧
  E.entries .motive = [⟨E.motiveName, E.targets.pi .prop, none, none⟩] ∧
  E.targets = (List.range E.targets.length).flatMap (fun i => E.entries (.target i)) ∧
  E.codomain = Term.apps (.free E.motiveName) E.targets.arguments ∧
  (∀ i, (E.entries (.minor i)).length = if i < E.caseNames.length then 1 else 0) ∧
  (∀ i, (E.entries (.target i)).length = if i < E.targets.length then 1 else 0) ∧
  (E.entries .side).length ≤ 1 ∧
  E.displayed = E.indices .parameter ++ E.indices .motive ++
    ((List.range E.caseNames.length).flatMap fun i => E.indices (.minor i)) ++
    ((List.range E.targets.length).flatMap fun i => E.indices (.target i)) ++ E.indices .side ∧
  -- D0: parameters depend only on parameters (besides signature constants).
  (∀ e ∈ E.entries .parameter, ∀ x ∈ E.binders.names,
    e.type.occurs x → x ∈ (E.entries .parameter).names) ∧
  -- D1: no target or side variable occurs in the motive's type or a minor.
  (∀ p ∈ E.binders.zip E.roles, p.2 = .motive ∨ (∃ i, p.2 = .minor i) →
    ∀ x ∈ E.targets.names ++ (E.entries .side).names, ¬ p.1.type.occurs x) ∧
  -- D2: no minor variable occurs in any later binder type.
  (∀ i j, i < E.binders.length → j < E.binders.length → i < j →
    (∃ k, E.roles[i]! = .minor k) → ¬ E.binders[j]!.type.occurs E.binders[i]!.name)
/-- A rule instance may alpha-rename the declaration's binders. Its closed
host type, role positions, universe instance, and cases remain identical. -/
def SameDeclaration (E D : Eliminator) : Prop :=
  E.name = D.name ∧ E.levels = D.levels ∧ E.roles = D.roles ∧
  E.caseNames = D.caseNames ∧ E.binderCounts = D.binderCounts ∧ E.displayed = D.displayed ∧
  E.binders.pi E.codomain = D.binders.pi D.codomain
/-- Arrange the original binders in the order used to display the eliminator. -/
def displayedBinders (E : Eliminator) : Telescope := E.displayed.map fun i => E.binders[i]!
end Eliminator

/-- The language supplies the reader state and opened names, the raw-input test, head visibility,
finite lists of registered declarations, core results, closer theories and equations. Each registration of a
single-constructor type or eliminator fixes one universe instance. A use at another instance
requires its own registration. -/
structure Language (H : Host) where
  reader : H.ReaderState
  names : H.OpenNames
  /-- The language supplies the raw parse-tree test on a written input. -/
  raw : Signature → Telescope → String → Prop
  /-- Explicit/implicit position marks belong to the head declaration or entry. -/
  binderVisibility : Signature → Head → List Bool
  units : List SingleConstructor
  eliminators : List Eliminator
  core : List Name
  closerTheory : Name → Option (List Name)
  /-- Library equations offered for each data constant. -/
  equations : Name → List Name

namespace Language
/-- Σ₀ is the closure of all data constants and the declared core. -/
def base (L : Language H) (Sg : Signature) (c : Name) : Prop := Closure Sg
  (fun c => c ∈ L.core ∨ ∃ d ∈ Sg, d.name = c ∧ ¬ H.IsProp Sg d.universeParams [] d.type) c

/-- A fact is an undefined local entry of propositional type. -/
def isFact (H : Host) (Sg : Signature) (U : Nat) (Γ : Telescope) (x : Name) :=
  ∃ e ∈ Γ, e.name = x ∧ e.value = none ∧ H.IsProp Sg U Γ e.type

/-- A result is a signature declaration whose type is a proposition. -/
def isResult (H : Host) (Sg : Signature) (c : Name) :=
  ∃ d ∈ Sg, d.name = c ∧ H.IsProp Sg d.universeParams [] d.type

/-- A data constant is a signature declaration whose type is not a proposition. -/
def isData (H : Host) (Sg : Signature) (c : Name) :=
  ∃ d ∈ Sg, d.name = c ∧ ¬ H.IsProp Sg d.universeParams [] d.type

/-- A local definition is an entry with a definiens. -/
def isDefinition (Γ : Telescope) (x : Name) := ∃ e ∈ Γ, e.name = x ∧ e.value.isSome

/-- Each named fact must occur free. A result citation requires its constant, a data citation
accepts the constant or one of its equations, and a local definition citation accepts the name or
a marked equation fact. A hence step also requires some fact to occur free. -/
def met (L : Language H) (Sg : Signature) (U : Nat) (Γ : Telescope) (R : Reason) (e : Term) : Prop :=
  (∀ h ∈ R.facts, isFact H Sg U Γ h ∧ e.occurs h) ∧
  (∀ c ∈ R.citations, match c with
    | .result r => isResult H Sg r ∧ e.constant r
    | .data f => isData H Sg f ∧ (e.constant f ∨ ∃ q ∈ L.equations f, e.constant q)
    | .definition x => isDefinition Γ x ∧ (e.occurs x ∨ ∃ h, Γ.equation x h ∧ e.occurs h)) ∧
  (R.word = .hence → ∃ h, isFact H Sg U Γ h ∧ e.occurs h)
end Language

/-- Both routes of (Rd) are recorded. H6 is used only for written terms. -/
inductive Reading (H : Host) (L : Language H) (Sg : Signature) (U : Nat) (Γ : Telescope)
    (mode : Bool) : Input → Option Term → Term → Prop where
  /-- Check the parse tree and record the host reader's answer. -/
  | written (admissible : if mode then H.statedTree Sg L.names Γ s else L.raw Sg Γ s)
      (reads : H.read Sg U L.reader L.names Γ s expected = some e) : Reading H L Sg U Γ mode (.written s) expected e
  /-- Check the supplied term against A. -/
  | suppliedAt (typed : H.typing Sg U Γ e A) : Reading H L Sg U Γ mode (.supplied e) (some A) e
  /-- Record a type for the supplied term. -/
  | suppliedInfer (typed : H.typing Sg U Γ e A) : Reading H L Sg U Γ mode (.supplied e) none e

namespace Reading
/-- Reading at the expected type A yields a host term of type A. -/
theorem typed (r : Reading H L Sg U Γ mode t (some A) e) : H.typing Sg U Γ e A := by
  cases r with
  | written _ h => exact H.H6_expected h
  | suppliedAt h => exact h

/-- Reading without an expected type yields a term of some host type. -/
theorem inferred (r : Reading H L Sg U Γ mode t none e) : ∃ A, H.typing Sg U Γ e A := by
  cases r with
  | written _ h => exact H.H6_infer h
  | suppliedInfer h => exact ⟨_, h⟩
end Reading
end Arta
