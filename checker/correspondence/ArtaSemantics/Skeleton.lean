import ArtaSemantics.Shared

/-!
# The skeleton of a proof

The proof term ArtaReader builds, read as the `Arta.Rule` applications it is made of, one
constructor for each rule the correspondence relation speaks of, with the justifications at its
leaves as terms of the model. Reading a kernel term into a skeleton is the extraction's
(ArtaReader's `ArtaReader.Certify`): it matches a rule's constant, takes its arguments, and drops the
identity markers (`Rule.case`, `Rule.structural`, …) once their place is recorded. It is not
trusted: the skeleton it reads must denote the kernel term (`ArtaSemantics.Embed`).

A node that binds variables for the part after it, a fact, a variable, a witness and its
property, binds them as the context's next variables, numbered in order, and carries what the
part after it needs already instantiated with them: the goal of a body, the statement of a
chosen witness's property. The model has no β-reduction, and needs none: instantiating is the
extraction's, and the embedding checks it by abstracting again.
-/

namespace ArtaSemantics

/-- Which elimination a split is: what the bespoke moves of the core language apply. -/
inductive SplitKind where
  /-- Induction on a value, by a principle. -/
  | induction
  /-- Structural induction on a value of a family at indices that are not variables, as `v : Vec
  (n + 1)` (`Rule.structuralAt`): the statement generalized to every index equal to the value's,
  each case unifying its indices with them before its text begins (`Rule.unified`). -/
  | inductionAt
  /-- Cases of a value, by its type's eliminator. -/
  | cases
  /-- Inversion of a hypothesis of an inductive relation. -/
  | inversion
  /-- Cases of a disjunction. -/
  | disjunction
  /-- Simultaneous induction on a value of one of mutually inductive types or of a nested
  inductive type, by its type's recursor (`Rule.simultaneous`), whose motives, one for each of the
  types, are `motives`, each a function of a type's indices and a value of it. -/
  | simultaneous (motives : List Term)
  /-- Simultaneous induction proving its claims, the parts of the goal (`Rule.simultaneousParts`):
  each part by `eliminators`' entry in its place, a recursor of one block of mutually inductive
  types or of a nested inductive type, all applied to the same motives `motives` and cases. -/
  | simultaneousParts (motives : List Term) (eliminators : List Lean.Name)
  /-- The cases of how a definition computed its value at its arguments, by its functional cases
  principle, `f.fun_cases_unfolding` (`Rule.computation`): each case binds what its branch's
  patterns bind and the conditions it tests, then what ArtaReader generalized, each restated with
  the branch's value. -/
  | computation
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- Values and authenticated administrative restatements belong to their exact binder. -/
structure BindMetadata where
  /-- The native reader’s default name, authenticated from the actual structural branch.
  Kernel embedding continues to use `Bind.name`. -/
  sourceName? : Option Lean.Name := none
  value? : Option Term := none
  restated? : Option Term := none
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

instance : Coe (Option Term) BindMetadata := ⟨fun value? => { value? }⟩
instance {α : Type} : CoeDep (Option α) none BindMetadata := ⟨{}⟩

/-- What a branch of a split binds, one binder: the name the proof gives it, which it keeps
where the text names none (a hypothesis the split restates); its type, instantiated with the
binders before it; whether it is a proof, a fact, rather than a value; whether it is an
induction hypothesis; and, for a variable Lean binds with `let`, its value, as `wlog` binds again
a definition it reverts, `Let c = a` before it. -/
structure Bind where
  name : Lean.Name
  type : Term
  fact : Bool
  inductionHypothesis : Bool
  metadata : BindMetadata := {}
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- The reader’s default name, with the kernel binder name retained for embedding. -/
def Bind.sourceName (b : Bind) : Lean.Name := b.metadata.sourceName?.getD b.name

/-- The actual value of a `let` binder. -/
def Bind.value? (b : Bind) : Option Term := b.metadata.value?

/-- The exact marked proof rebound administratively after a case reduction. -/
def Bind.restated? (b : Bind) : Option Term := b.metadata.restated?

/-- A rebound branch binder and the actual argument supplied to it by the eliminator.
The embedding checks both positions against the kernel application's frame. -/
structure ReboundRoute where
  branch : Nat
  binder : Nat
  source : Term
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

/-- What a split reverts, together with the argument routes that preserve actual dependence.
A route counts only when its branch proof uses its particular rebound binder. -/
structure SplitBindings where
  erased : List Nat := []
  arity? : Option Nat := none
  routes : List ReboundRoute := []
  /-- The original value of a strong induction, resolved from its independently embedded glue.
  The split target itself remains the expression recorded inside the step's binders. -/
  inductionValue? : Option Term := none
  /-- Values of ordinary structural branches, in kernel minor-premise order. The reader
  authenticates these against the actual eliminator and its declaration environment. -/
  caseValues : List (Option Term) := []
  /-- Original `Rule.case` goals, in branch order, independently recomputed from the frame.
  A goal with administrative loose binders has no usable witness. -/
  caseGoals : List (Option Term) := []
  deriving BEq, ReflBEq, LawfulBEq, Repr, Inhabited

instance : Coe (List Nat) SplitBindings := ⟨fun erased => ⟨erased, none, [], none, [], []⟩⟩
instance : Coe SplitBindings (List Nat) := ⟨SplitBindings.erased⟩
instance {α : Type} : CoeDep (List α) ([] : List α) SplitBindings := ⟨{}⟩

mutual

/-- One branch of a split: the constructor or disjunct it is for, what it binds, in order, its
goal, and its proof. -/
inductive Branch where
  | mk (constructor : Lean.Name) (binds : List Bind) (goal : Term) (body : Skeleton)

/-- A proof, as the rules ArtaReader built it from. -/
inductive Skeleton where
  /-- Anything the relation does not read through: a justification, a draft's proof, a block
  of Lean. -/
  | leaf (proof : Term)
  /-- Proofs consumed outside a case's written text: its transports and, for an omitted
  case, its omission proof. Only a branch embedding admits this wrapper, after recomputing
  the proofs from its actual transport glue and omitted-rule argument. -/
  | prepared (proofs : List Term) (body : Skeleton)
  /-- `Rule.note φ G j rest`: the claim `φ`, proved by `j`, becomes the next fact for `rest`. -/
  | note (claim goal : Term) (proof : Skeleton) (rest : Skeleton)
  /-- `Rule.closes φ G same j`: the claim states the goal (`same : φ = G`, `rfl`). -/
  | closes (claim goal : Term) (proof : Skeleton)
  /-- `Rule.closesSymm`: the claim is the goal's equation the other way round. -/
  | closesSymm (claim goal : Term) (proof : Skeleton)
  /-- `Rule.closesWith φ G glue j`: the claim, completed by known facts, is the goal. -/
  | closesWith (claim goal : Term) (glue : Term) (proof : Skeleton)
  /-- `Rule.contradiction φ G j absurd`: the claim, and its contradiction `absurd : φ → False`,
  which binds the claim as the next fact. -/
  | contradiction (claim goal : Term) (proof : Skeleton) (absurd : Skeleton)
  /-- `Rule.suffices p G reduction body`: the reduction `p → G`, then the goal `p`. -/
  | suffices (claim goal : Term) (reduction : Skeleton) (body : Skeleton)
  /-- `Rule.choose`: a witness of `∃ x, p x` proved by `witness`; `rest` with `x : domain` and
  `hx : property` (the property at `x`) the next two variables, the goal unchanged. -/
  | choose (domain property goal : Term) (witness : Skeleton) (rest : Skeleton)
  /-- Lean's `let x : type := value`, then `Rule.definedAs rfl body`: `body` with `x` and its
  equation `hx : x = value` the next two variables, the goal unchanged. `binder` is
  authenticated as the actual next variable by the embedding and row check. -/
  | define (type value : Term) (binder : Nat) (body : Skeleton)
  /-- Lean's `let h : p := j`, `p` a proposition: a definition of a proof, `body` with `h` the
  next fact; no equation, which any two proofs of `p` would satisfy. The embedding
  and row check authenticate `binder`, so use through a live alias follows its actual value. -/
  | defineFact (statement proof : Term) (binder : Nat) (body : Skeleton)
  /-- `Rule.defineBy spec value holds body`: the value of type `type` that `spec` (a function)
  specifies, built by a constructor whose proof obligations `value` contains; `obligation?` what
  the construction requires, the conjunction of the constructor's obligations, and its proof,
  the one the sentence's justification gives, which `value` contains, as ArtaReader's elaborator
  proves it (`buildFromFunction`, before it projects the proof onto the obligations), or none
  for a value the formula alone builds, a function, which requires nothing; `body` with `x` and
  `hx : property` (`spec` at `x`) the next two variables. -/
  | defineBy (type spec property value : Term) (obligation? : Option (Term × Skeleton))
      (body : Skeleton)
  /-- `Rule.defineProperties spec witness body`: the value `spec` (a function) specifies
  uniquely, `witness` proving it does; `body` with `x`, `x_unique : uniqueness`, and
  `hx : property` the next three variables, as instantiated at `x`. -/
  | defineUnique (type spec uniqueness property : Term) (witness : Skeleton) (body : Skeleton)
  /-- `Rule.take t body`: the goal's existential at `t`, `body` proving its instance; or, for a
  goal that there exists a unique value, `Rule.takeUnique t body uniqueness`, `uniqueness` its
  statement, that `t` is the only one, and its proof. -/
  | take (value instantiated : Term) (body : Skeleton) (uniqueness? : Option (Term × Skeleton))
  /-- `Rule.takeBounded t bound body`, for a goal whose existential bounds its variable, `∃ x, R x
  ∧ P x` (`∃ x > 0, P x`): the witness `t`, the bound at it, `R t`, and its proof, and `body`
  proving the rest at it, `P t`; or, for a goal that there exists a unique value so bounded, the
  same with the uniqueness, its statement and proof, as for `take`. -/
  | takeBounded (value bound instantiated : Term) (boundProof : Skeleton) (body : Skeleton)
      (uniqueness? : Option (Term × Skeleton))
  /-- `Rule.let`: the goal `∀ x, P x`, `body` proving `P x` with `x : type` the next variable. -/
  | «let» (type bodyGoal : Term) (body : Skeleton)
  /-- `Rule.letSuch`: the goal `∀ x, R x → P x`, `body` with `x : type` and `hx : R x` the next
  two variables. -/
  | letSuch (type property bodyGoal : Term) (body : Skeleton)
  /-- `Rule.letSuchDep`: the goal `∀ x, ∀ hx : R x, P x hx`, whose rest depends on the hypothesis,
  `body` with `x : type` and `hx : R x` the next two variables, `bodyGoal` mentioning both. -/
  | letSuchDep (type property bodyGoal : Term) (body : Skeleton)
  /-- `Rule.suppose`: the goal `p → q`, `body` proving `q` with `this : p` the next fact. -/
  | suppose (hypothesis conclusion : Term) (body : Skeleton)
  /-- `Rule.supposeDep`: the goal `∀ h : p, q h`, whose rest depends on the hypothesis, `body`
  proving `q h` with the hypothesis the next fact. -/
  | supposeDep (hypothesis bodyGoal : Term) (body : Skeleton)
  /-- `Rule.supposeContrary`: the goal `¬ p`, `body` proving `False` with `this : p`. -/
  | supposeContrary (hypothesis : Term) (body : Skeleton)
  /-- `Rule.byContradiction`: the goal `q`, `body` proving `False` with `this : ¬ q`. -/
  | byContradiction (goal : Term) (body : Skeleton)
  /-- `Rule.iff`: the goal `p ↔ q`, its two directions, each binding its hypothesis. -/
  | iff (p q : Term) (forward backward : Skeleton)
  /-- `Rule.iff` whose second direction is proved as a whole: the goal `p ↔ q`, `forward` binding
  its hypothesis `p`, and `backward` proving the implication `q → p`, as a claim of it does,
  `Conversely, if q, then p`. -/
  | iffConverse (p q : Term) (forward backward : Skeleton)
  /-- `Rule.cases p other body`: the case `¬ p`, settled by `other`, a proof of `¬ p → G` in the
  context; then `body`, with the case `p` the next fact, the goal unchanged. -/
  | casesOf (p goal : Term) (other body : Skeleton)
  /-- `Rule.parts a b first rest`: the part `a`, then the rest `b` with `a` the next fact. -/
  | parts (first second : Term) (firstProof rest : Skeleton)
  /-- `Rule.asConjunction build proof`: the goal `result`, a structure of propositions, as `Both p
  q`, proved by `proof` as `conjunction`, the conjunction of its fields' statements, which
  `build` makes it from. -/
  | asConjunction (result conjunction build : Term) (proof : Skeleton)
  /-- `Rule.remainsRight known body` (or `remainsLeft`): the goal a conjunction of `known`, already
  a fact, proved by `fact`, and `remaining`, which `body` proves. -/
  | remains (known remaining fact : Term) (body : Skeleton)
  /-- `Rule.restate φ G same body`: the goal restated as `φ`. -/
  | restate (statement goal : Term) (body : Skeleton)
  /-- `Rule.substitution x e h proof`: `x : type` replaced by `e`, by the equation `h : x = e`;
  where the proof continues, at its `Rule.substituted`, the context has lost the variables
  `erased` (the one eliminated, its equation, and what depends on them) and gained the
  binders that mentioned them, restated with their data or fact classification, and the goal
  is `goal`. The routes authenticate the actual arguments supplying the restated binders. -/
  | substitution (type x e : Term) (equation : Skeleton) (erased : List Nat)
      (restated : List Bind) (goal : Term) (proof : Skeleton) (routes : List ReboundRoute)
  /-- `Rule.chain` (and its membership forms): links combined by transitivity, each with the
  statement the rule records for it and its proof, in the text's order. What they combine to is
  the claim of the node above, which the kernel's typing of `Trans` guarantees. -/
  | chain (links : List (Term × Skeleton))
  /-- A split: the eliminator `eliminator` applied to `target`, one branch for each of its
  premises, in the eliminator's order. Each branch is in the context without `erased`, the
  value split and what depends on it, which the branch binds again as it is in the case.
  Strong induction, `Rule.induction`, has one branch, its step, which binds the value and the
  induction hypothesis, then what the induction generalized; its `target` is the expression the
  step's `Rule.inductionStep` records, and the value an expression's induction names first
  (`obtain ⟨n, hn⟩ : ∃ n, e = n`) is the step's. -/
  | split (kind : SplitKind) (eliminator : Lean.Name) (target : Term) (erased : SplitBindings)
      (branches : List Branch)
  /-- `Rule.disjunctionCases`: the disjunction `statement`, proved by `proof`, and one branch for
  each disjunct, in order, binding it. -/
  | disjunction (statement : Term) (proof : Skeleton) (branches : List Branch)
  /-- `Rule.unfolding G (… Rule.unfolded G' body)`: the goal `G`, its definitions unfolded to
  `G'`, where `body` continues; as for a substitution, the context there has lost the variables
  `erased`, the hypotheses the unfolding restated, and gained their restatements, under their
  names, retaining their data or fact classification. -/
  | unfolding (goal unfolded : Term) (erased : List Nat) (restated : List Bind)
      (body : Skeleton)
  /-- A proof under binders, `fun x h => body`, each a variable or a hypothesis, the hypotheses
  facts for `body`: the proof of a claim under binders, as many as the text's binders give it
  (`If x ∈ S, then q := j`, `q for every v ∈ V`), `body` the proof of its conclusion within them:
  the justification, a contradiction under `If p`, or a chain under `∀ x` (D3). -/
  | under (binds : List Bind) (body : Skeleton)
  /-- `Rule.omitted`: a case the proof omits, which a hypothesis makes impossible. -/
  | omitted
  /-- Mathlib's `wlog`, its branch marked `Rule.withoutLoss supposition`: the reduction, a proof
  of `reductionGoal`, and the branch, in the context of what it binds on the way to the mark
  (the variables generalized and the supposition), proving the goal. -/
  | wlog (supposition reductionGoal : Term) (reduction : Skeleton) (binds : List Bind)
      (body : Skeleton) (routes : List ReboundRoute := [])
  /-- A replay, `let x := t; …; Rule.similarly ψ replay`: the `let`s that bind each variable of
  the replayed block the substitution changes, in order, each its name, its type, and its image,
  bound as the context's next variables, numbered in order; then `Rule.similarly`, the block's
  conclusion `target` read there, and `replay`, the proof the block's sentences give again
  there. The claim the proof proves is `target` with the `let`s unfolded, as the kernel's typing
  of the claim's rule guarantees. -/
  | similarly (lets : List (Lean.Name × Term × Term)) (target : Term) (replay : Skeleton)
  /-- `Rule.statedMotive a b state first step finish`: the stated motive, `start` and `last` its
  first and last values and `state` its statement at each, a function. Each of its three proofs is
  under binders, the hypotheses facts, like a branch of a split: `first`, the start's case, with
  `this : a ≤ b` (`firstBinds`), proving `firstGoal`, the statement at `a`; `step`, the case of the
  value after `j`, binding `j`, then `a ≤ j`, `j + 1 ≤ b`, and the induction hypothesis, the
  statement at `j` (`stepBinds`), proving `stepGoal`, the statement at `j + 1`; and `finish`, the
  rest of the proof, with `this` stating the statement at the last value if there is one
  (`finishFact`), proving the goal. -/
  | statedMotive (start last state : Term) (firstBinds : List Bind) (firstGoal : Term)
      (first : Skeleton) (stepBinds : List Bind) (stepGoal : Term) (step : Skeleton)
      (finishFact : Term) (finish : Skeleton)
  /-- `Rule.implied l a b proof`: the end of the implication from condition `a` of the conditions
  `list` (a list literal), at condition `b`, numbered from 0, `proof` closing its goal there. -/
  | implied (list : Term) (supposed concluded : Nat) (proof : Skeleton)
  /-- `Rule.equivalent l proof` (`equivalence`), or `Rule.implications l proof`: that the
  conditions `list` are equivalent, or form a chain of implications, proved by `proof`, which
  ArtaReader builds from the implications shown once they connect every condition. -/
  | conditions (equivalence : Bool) (list : Term) (proof : Skeleton)
  /-- The value of an expression whose cases `body` takes, an expression of an indexed family, as
  `g 0 : SizedValue (n + 1)`: ArtaReader names it first, `obtain ⟨value, this⟩ : ∃ x, e = x`, and
  the cases' statements speak of it (`value ≍ .node a`), so the value and its equation are the
  context's next two variables, bound before the split's eliminator. -/
  | obtain (value equation : Bind) (body : Skeleton)
  /-- `Rule.because p G reason body`: the reason `reason`, proved by `reasonProof`, the next fact
  for `body`, the sentence's move, which proves the goal; a reason with a proof before any move.
The goal is the frame's, as `define`'s is: the kernel's
  typing makes it the goal the node stands at, which the body proves too. -/
  | because (reason reasonProof : Term) (body : Skeleton)
  deriving Inhabited

end

/-- Whether a split is a structural induction: at variables, or at indices that are not
(`Rule.structural`, `Rule.structuralAt`). -/
def SplitKind.structural : SplitKind → Bool
  | .induction | .inductionAt => true
  | _ => false

/-! ## Equality

Structural equality of skeletons, for authenticated use-site selection (`Step.copyUse`). It is
written out by structural recursion, not derived: Lean derives `BEq` for a nested inductive type
as a `partial` function, which neither the kernel nor a proof can unfold, so a `decide +kernel`
replay of a certificate whose derivation copies a use would stall on it, as one comparing names
through `Name.toString` did. Each node is compared field by field, terms
by their own `==`, and nodes of different kinds are unequal. -/

mutual

/-- Whether two branches are equal, field by field. -/
def Branch.beq : Branch → Branch → Bool
  | .mk c bs g body, .mk c' bs' g' body' => c == c' && bs == bs' && g == g' && body.beq body'
termination_by structural b _ => b

/-- Whether two skeletons are equal, node by node. -/
def Skeleton.beq : Skeleton → Skeleton → Bool
  | .leaf p, s => match s with
    | .leaf p' => p == p'
    | _ => false
  | .prepared ps j, s => match s with
    | .prepared ps' j' => ps == ps' && j.beq j'
    | _ => false
  | .note a g j k, s => match s with
    | .note a' g' j' k' => a == a' && g == g' && j.beq j' && k.beq k'
    | _ => false
  | .closes a g j, s => match s with
    | .closes a' g' j' => a == a' && g == g' && j.beq j'
    | _ => false
  | .closesSymm a g j, s => match s with
    | .closesSymm a' g' j' => a == a' && g == g' && j.beq j'
    | _ => false
  | .closesWith a g glue j, s => match s with
    | .closesWith a' g' glue' j' => a == a' && g == g' && glue == glue' && j.beq j'
    | _ => false
  | .contradiction a g j k, s => match s with
    | .contradiction a' g' j' k' => a == a' && g == g' && j.beq j' && k.beq k'
    | _ => false
  | .suffices a g j k, s => match s with
    | .suffices a' g' j' k' => a == a' && g == g' && j.beq j' && k.beq k'
    | _ => false
  | .choose d p g j k, s => match s with
    | .choose d' p' g' j' k' => d == d' && p == p' && g == g' && j.beq j' && k.beq k'
    | _ => false
  | .define t v n j, s => match s with
    | .define t' v' n' j' => t == t' && v == v' && n == n' && j.beq j'
    | _ => false
  | .defineFact t v n j, s => match s with
    | .defineFact t' v' n' j' => t == t' && v == v' && n == n' && j.beq j'
    | _ => false
  | .defineBy t f p v o j, s => match s with
    | .defineBy t' f' p' v' o' j' =>
      t == t' && f == f' && p == p' && v == v' && Skeleton.optionBeq o o' && j.beq j'
    | _ => false
  | .defineUnique t f u p j k, s => match s with
    | .defineUnique t' f' u' p' j' k' =>
      t == t' && f == f' && u == u' && p == p' && j.beq j' && k.beq k'
    | _ => false
  | .take v i j o, s => match s with
    | .take v' i' j' o' => v == v' && i == i' && j.beq j' && Skeleton.optionBeq o o'
    | _ => false
  | .takeBounded v b i j k o, s => match s with
    | .takeBounded v' b' i' j' k' o' =>
      v == v' && b == b' && i == i' && j.beq j' && k.beq k' && Skeleton.optionBeq o o'
    | _ => false
  | .let t g j, s => match s with
    | .let t' g' j' => t == t' && g == g' && j.beq j'
    | _ => false
  | .letSuch t p g j, s => match s with
    | .letSuch t' p' g' j' => t == t' && p == p' && g == g' && j.beq j'
    | _ => false
  | .letSuchDep t p g j, s => match s with
    | .letSuchDep t' p' g' j' => t == t' && p == p' && g == g' && j.beq j'
    | _ => false
  | .suppose h c j, s => match s with
    | .suppose h' c' j' => h == h' && c == c' && j.beq j'
    | _ => false
  | .supposeDep h g j, s => match s with
    | .supposeDep h' g' j' => h == h' && g == g' && j.beq j'
    | _ => false
  | .supposeContrary h j, s => match s with
    | .supposeContrary h' j' => h == h' && j.beq j'
    | _ => false
  | .byContradiction g j, s => match s with
    | .byContradiction g' j' => g == g' && j.beq j'
    | _ => false
  | .iff p q j k, s => match s with
    | .iff p' q' j' k' => p == p' && q == q' && j.beq j' && k.beq k'
    | _ => false
  | .iffConverse p q j k, s => match s with
    | .iffConverse p' q' j' k' => p == p' && q == q' && j.beq j' && k.beq k'
    | _ => false
  | .casesOf p g j k, s => match s with
    | .casesOf p' g' j' k' => p == p' && g == g' && j.beq j' && k.beq k'
    | _ => false
  | .parts a b j k, s => match s with
    | .parts a' b' j' k' => a == a' && b == b' && j.beq j' && k.beq k'
    | _ => false
  | .asConjunction r c b j, s => match s with
    | .asConjunction r' c' b' j' => r == r' && c == c' && b == b' && j.beq j'
    | _ => false
  | .remains k r f j, s => match s with
    | .remains k' r' f' j' => k == k' && r == r' && f == f' && j.beq j'
    | _ => false
  | .restate a g j, s => match s with
    | .restate a' g' j' => a == a' && g == g' && j.beq j'
    | _ => false
  | .substitution t x e h es bs g j rs, s => match s with
    | .substitution t' x' e' h' es' bs' g' j' rs' =>
      t == t' && x == x' && e == e' && h.beq h' && es == es' && bs == bs' && g == g' &&
        j.beq j' && rs == rs'
    | _ => false
  | .chain ls, s => match s with
    | .chain ls' => Skeleton.linksBeq ls ls'
    | _ => false
  | .split k e t b bs, s => match s with
    | .split k' e' t' b' bs' =>
      k == k' && e == e' && t == t' && b == b' && Skeleton.branchesBeq bs bs'
    | _ => false
  | .disjunction a j bs, s => match s with
    | .disjunction a' j' bs' => a == a' && j.beq j' && Skeleton.branchesBeq bs bs'
    | _ => false
  | .unfolding g u es bs j, s => match s with
    | .unfolding g' u' es' bs' j' => g == g' && u == u' && es == es' && bs == bs' && j.beq j'
    | _ => false
  | .under bs j, s => match s with
    | .under bs' j' => bs == bs' && j.beq j'
    | _ => false
  | .omitted, s => match s with
    | .omitted => true
    | _ => false
  | .wlog a g j bs k rs, s => match s with
    | .wlog a' g' j' bs' k' rs' =>
      a == a' && g == g' && j.beq j' && bs == bs' && k.beq k' && rs == rs'
    | _ => false
  | .similarly ls t j, s => match s with
    | .similarly ls' t' j' => ls == ls' && t == t' && j.beq j'
    | _ => false
  | .statedMotive a l st fb fg f sb sg j ff k, s => match s with
    | .statedMotive a' l' st' fb' fg' f' sb' sg' j' ff' k' =>
      a == a' && l == l' && st == st' && fb == fb' && fg == fg' && f.beq f' && sb == sb' &&
        sg == sg' && j.beq j' && ff == ff' && k.beq k'
    | _ => false
  | .implied l a c j, s => match s with
    | .implied l' a' c' j' => l == l' && a == a' && c == c' && j.beq j'
    | _ => false
  | .conditions e l j, s => match s with
    | .conditions e' l' j' => e == e' && l == l' && j.beq j'
    | _ => false
  | .obtain v e j, s => match s with
    | .obtain v' e' j' => v == v' && e == e' && j.beq j'
    | _ => false
  | .because r p j, s => match s with
    | .because r' p' j' => r == r' && p == p' && j.beq j'
    | _ => false
termination_by structural s _ => s

/-- Whether two optional statements with proofs are equal. -/
def Skeleton.optionBeq : Option (Term × Skeleton) → Option (Term × Skeleton) → Bool
  | none, o => o.isNone
  | some (a, j), o => match o with
    | some (a', j') => a == a' && j.beq j'
    | none => false
termination_by structural o _ => o

/-- Whether two chains' links are equal, link by link. -/
def Skeleton.linksBeq : List (Term × Skeleton) → List (Term × Skeleton) → Bool
  | [], ls => ls.isEmpty
  | (a, j) :: ls, ms => match ms with
    | (a', j') :: ms' => a == a' && j.beq j' && Skeleton.linksBeq ls ms'
    | [] => false
termination_by structural ls _ => ls

/-- Whether two lists of branches are equal, branch by branch. -/
def Skeleton.branchesBeq : List Branch → List Branch → Bool
  | [], bs => bs.isEmpty
  | b :: bs, cs => match cs with
    | c :: cs' => b.beq c && Skeleton.branchesBeq bs cs'
    | [] => false
termination_by structural bs _ => bs

end

instance instBEqBranch : BEq Branch := ⟨Branch.beq⟩
instance instBEqSkeleton : BEq Skeleton := ⟨Skeleton.beq⟩

namespace Skeleton

/-- An omitted case can retain its authenticated branch preparation. Nested wrappers are
not admitted by the embedding. -/
def isOmitted : Skeleton → Bool
  | .omitted | .prepared _ .omitted => true
  | _ => false

/-- Follow authenticated argument routes backwards from the binders the body uses. Routes
are ordered by binder, and each internal source refers only to earlier binders. A source
contributes only when its particular destination is consumed, including through a later route. -/
def routeSources (aux : Auxiliaries) (bodyUses : Ref → Bool) (routes : List ReboundRoute)
    (branch : Nat) : List Term :=
  routes.foldr (init := []) fun route sources =>
    if route.branch == branch && (bodyUses (.fvar route.binder) ||
        sources.any (fun source => ArtaSemantics.uses aux source (.fvar route.binder))) then
      route.source :: sources else sources

/-- A reference in the body or in a source reaching a consumed rebound binder. -/
def usesRoutes (aux : Auxiliaries) (bodyUses : Ref → Bool) (routes : List ReboundRoute)
    (branch : Nat) (reference : Ref) : Bool :=
  bodyUses reference || (routeSources aux bodyUses routes branch).any
    (fun source => ArtaSemantics.uses aux source reference)

mutual

/-- Whether some leaf of the proof uses `r` (`ArtaSemantics.uses`), or some claim it states:
how a later part of the proof is said to use a fact, for the dependence a claim asserts. A claim
the proof states uses what its formula refers to (`Term.refs`), as ArtaReader's dependence reads
every reference in the rest (`Validate.enter`): a fact filled into a later claim as a proof
argument, `n ≠ 0` in `predOf n + 1 = n`, is used by it. A formula is read as written, not through
the auxiliary proofs a leaf's use reaches. -/
def uses (aux : Auxiliaries) : Skeleton → Ref → Bool
  | .leaf p, r => ArtaSemantics.uses aux p r
  | .prepared proofs body, r =>
    proofs.any (fun p => ArtaSemantics.uses aux p r) || uses aux body r
  | .note claim _ j rest, r => claim.refs.contains r || uses aux j r || uses aux rest r
  | .contradiction _ _ j rest, r | .suffices _ _ j rest, r
  | .choose _ _ _ j rest, r | .iff _ _ j rest, r | .iffConverse _ _ j rest, r
  | .casesOf _ _ j rest, r
  | .parts _ _ j rest, r => uses aux j r || uses aux rest r
  | .take _ _ j none, r => uses aux j r
  | .take _ _ j (some (_, k)), r => uses aux j r || uses aux k r
  | .takeBounded _ _ _ b j none, r => uses aux b r || uses aux j r
  | .takeBounded _ _ _ b j (some (_, k)), r => uses aux b r || uses aux j r || uses aux k r
  | .closes claim _ j, r | .closesSymm claim _ j, r => claim.refs.contains r || uses aux j r
  | .let _ _ j, r | .letSuch _ _ _ j, r | .letSuchDep _ _ _ j, r | .suppose _ _ j, r
  | .supposeDep _ _ j, r
  | .supposeContrary _ j, r
  | .byContradiction _ j, r | .restate _ _ j, r | .implied _ _ _ j, r
  | .conditions _ _ j, r => uses aux j r
  | .closesWith claim _ bridge proof, r =>
    claim.refs.contains r || ArtaSemantics.uses aux bridge r || uses aux proof r
  | .define _ value binder body, r | .defineFact _ value binder body, r =>
    uses aux body r || (uses aux body (.fvar binder) && ArtaSemantics.uses aux value r)
  | .substitution _ _ _ h _ _ _ j routes, r =>
    uses aux h r || usesRoutes aux (uses aux j) routes 0 r
  | .chain links, r => linksUse aux links r
  | .split _ _ target bindings branches, r =>
    ArtaSemantics.uses aux target r || branchesUseRoutes aux bindings.routes branches r
  | .omitted, _ => false
  | .under _ j, r => uses aux j r
  | .remains _ _ fact j, r => ArtaSemantics.uses aux fact r || uses aux j r
  | .asConjunction _ _ build j, r => ArtaSemantics.uses aux build r || uses aux j r
  | .unfolding _ _ _ _ j, r => uses aux j r
  | .defineBy _ _ _ value none rest, r => ArtaSemantics.uses aux value r || uses aux rest r
  | .defineBy _ _ _ value (some (_, j)) rest, r =>
    ArtaSemantics.uses aux value r || uses aux j r || uses aux rest r
  | .defineUnique _ _ _ _ j rest, r => uses aux j r || uses aux rest r
  | .wlog _ _ j _ rest routes, r =>
    uses aux j r || uses aux rest r ||
      routes.any (fun route => route.branch == 0 && uses aux rest (.fvar route.binder) &&
        ArtaSemantics.uses aux route.source r)
  | .disjunction _ j branches, r => uses aux j r || branchesUse aux branches r
  | .similarly lets _ replay, r =>
    lets.any (fun l => ArtaSemantics.uses aux l.2.2 r) || uses aux replay r
  | .statedMotive _ _ _ _ _ first _ _ step _ finish, r =>
    uses aux first r || uses aux step r || uses aux finish r
  | .obtain _ _ body, r => uses aux body r
  | .because _ reasonProof body, r => ArtaSemantics.uses aux reasonProof r || uses aux body r

/-- A resolved definition citation is used by its actual reference, or by one of that
definition's authenticated equation theorems. The environment association is explicit data,
validated by the caller; syntactic prefixes and the written justification establish nothing. -/
def usesDefinition (aux : Auxiliaries) (proof : Skeleton) (reference : Ref) : Bool :=
  proof.uses aux reference || match reference with
    | .fvar _ => false
    | .const owner => aux.definitionEquations.any fun (definition, equation) =>
      definition == owner && proof.uses aux (.const equation)

/-- The claim, goal and exact leaf of a direct or symmetric closing wrapper. -/
def closingClaim? : Skeleton → Option (Term × Term × Term)
  | .closes claim goal (.leaf proof) | .closesSymm claim goal (.leaf proof) =>
    some (claim, goal, proof)
  | _ => none

/-- Whether a proof closes its goal with a claim that states it (`Rule.closes`, `Rule.closesSymm`),
including the move after `Rule.because`. Supplying implicit witnesses or missing conjunction
parts requires an explicit closing ending, so `Rule.closesWith` is excluded. -/
def closesGoal : Skeleton → Bool
  | .prepared _ body => closesGoal body
  | .because _ _ body => closesGoal body
  | .closes .. | .closesSymm .. => true
  | _ => false

/-- Whether some link's proof uses `r`. -/
def linksUse (aux : Auxiliaries) : List (Term × Skeleton) → Ref → Bool
  | [], _ => false
  | (_, link) :: more, r => uses aux link r || linksUse aux more r

/-- Whether some branch's proof uses `r`. -/
def branchesUse (aux : Auxiliaries) : List Branch → Ref → Bool
  | [], _ => false
  | .mk _ _ _ body :: more, r => uses aux body r || branchesUse aux more r

/-- A rebound argument contributes only through a branch that consumes its particular binder.
Routes are numbered in branch order and shifted as the traversal advances. -/
def branchesUseRoutes (aux : Auxiliaries) (routes : List ReboundRoute) :
    List Branch → Ref → Bool
  | [], _ => false
  | .mk _ _ _ body :: more, r =>
    usesRoutes aux (uses aux body) routes 0 r ||
      branchesUseRoutes aux
        ((routes.filter (fun route => route.branch != 0)).map
          (fun route => { route with branch := route.branch - 1 })) more r

end

mutual

/-- Exact value use at the same proof boundaries as reference use. -/
def usesValueWith (checks : Term → Term → Bool) (aux : Auxiliaries) : Skeleton → Term → Bool
  | .leaf p, r => checks p r
  | .prepared proofs body, r =>
    proofs.any (fun p => checks p r) || usesValueWith checks aux body r
  | .note _ _ j rest, r | .contradiction _ _ j rest, r | .suffices _ _ j rest, r
  | .choose _ _ _ j rest, r | .iff _ _ j rest, r | .iffConverse _ _ j rest, r
  | .casesOf _ _ j rest, r
  | .parts _ _ j rest, r => usesValueWith checks aux j r || usesValueWith checks aux rest r
  | .take _ _ j none, r => usesValueWith checks aux j r
  | .take _ _ j (some (_, k)), r => usesValueWith checks aux j r || usesValueWith checks aux k r
  | .takeBounded _ _ _ b j none, r => usesValueWith checks aux b r || usesValueWith checks aux j r
  | .takeBounded _ _ _ b j (some (_, k)), r => usesValueWith checks aux b r || usesValueWith checks aux j r || usesValueWith checks aux k r
  | .closes _ _ j, r | .closesSymm _ _ j, r
  | .let _ _ j, r | .letSuch _ _ _ j, r | .letSuchDep _ _ _ j, r | .suppose _ _ j, r
  | .supposeDep _ _ j, r
  | .supposeContrary _ j, r
  | .byContradiction _ j, r | .restate _ _ j, r | .implied _ _ _ j, r
  | .conditions _ _ j, r => usesValueWith checks aux j r
  | .closesWith _ _ bridge proof, r =>
    checks bridge r || usesValueWith checks aux proof r
  | .define _ value binder body, r | .defineFact _ value binder body, r =>
    usesValueWith checks aux body r || (uses aux body (.fvar binder) && checks value r)
  | .substitution _ _ _ h _ _ _ j routes, r =>
    usesValueWith checks aux h r || usesValueWith checks aux j r ||
      (routeSources aux (uses aux j) routes 0).any (fun source => checks source r)
  | .chain links, r => linksUseValueWith checks aux links r
  | .split _ _ target bindings branches, r =>
    checks target r || branchesUseValueRoutesWith checks aux bindings.routes branches r
  | .omitted, _ => false
  | .under _ j, r => usesValueWith checks aux j r
  | .remains _ _ fact j, r => checks fact r || usesValueWith checks aux j r
  | .asConjunction _ _ build j, r => checks build r || usesValueWith checks aux j r
  | .unfolding _ _ _ _ j, r => usesValueWith checks aux j r
  | .defineBy _ _ _ value none rest, r => checks value r || usesValueWith checks aux rest r
  | .defineBy _ _ _ value (some (_, j)) rest, r =>
    checks value r || usesValueWith checks aux j r || usesValueWith checks aux rest r
  | .defineUnique _ _ _ _ j rest, r => usesValueWith checks aux j r || usesValueWith checks aux rest r
  | .wlog _ _ j _ rest routes, r =>
    usesValueWith checks aux j r || usesValueWith checks aux rest r ||
      routes.any (fun route => route.branch == 0 && uses aux rest (.fvar route.binder) &&
        checks route.source r)
  | .disjunction _ j branches, r => usesValueWith checks aux j r || branchesUseValueWith checks aux branches r
  | .similarly lets _ replay, r =>
    lets.any (fun l => checks l.2.2 r) || usesValueWith checks aux replay r
  | .statedMotive _ _ _ _ _ first _ _ step _ finish, r =>
    usesValueWith checks aux first r || usesValueWith checks aux step r || usesValueWith checks aux finish r
  | .obtain _ _ body, r => usesValueWith checks aux body r
  | .because _ reasonProof body, r =>
    checks reasonProof r || usesValueWith checks aux body r

/-- Whether some link's proof usesValue `r`. -/
def linksUseValueWith (checks : Term → Term → Bool) (aux : Auxiliaries) : List (Term × Skeleton) → Term → Bool
  | [], _ => false
  | (_, link) :: more, r => usesValueWith checks aux link r || linksUseValueWith checks aux more r

/-- Whether some branch's proof usesValue `r`. -/
def branchesUseValueWith (checks : Term → Term → Bool) (aux : Auxiliaries) : List Branch → Term → Bool
  | [], _ => false
  | .mk _ _ _ body :: more, r => usesValueWith checks aux body r || branchesUseValueWith checks aux more r

/-- Whole cited values propagate through exactly the rebound binder that consumes them. -/
def branchesUseValueRoutesWith (checks : Term → Term → Bool) (aux : Auxiliaries) (routes : List ReboundRoute) :
    List Branch → Term → Bool
  | [], _ => false
  | .mk _ _ _ body :: more, value =>
    usesValueWith checks aux body value ||
      routes.any (fun route => route.branch == 0 && uses aux body (.fvar route.binder) &&
        checks route.source value) ||
      branchesUseValueRoutesWith checks aux
        ((routes.filter (fun route => route.branch != 0)).map
          (fun route => { route with branch := route.branch - 1 })) more value

end

/-- Exact value use with the native dependency view at every proof boundary. -/
def usesValue (aux : Auxiliaries) (proof : Skeleton) (value : Term) : Bool :=
  usesValueWith (ArtaSemantics.usesValue aux) aux proof value


end Skeleton

end ArtaSemantics
