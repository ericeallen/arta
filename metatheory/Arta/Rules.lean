import Arta.Syntax

/-! Read the judgments and the constructors of Derivation for the inference rules.
The preceding definitions spell out their shared side conditions and assembled terms. -/
namespace Arta
open Term Telescope

/-- The signature must be well formed and closed and contain the required constants and closer
theories. -/
structure Setup (H : Host) (L : Language H) (Sg : Signature) (U : Nat) : Prop where
  wellFormed : H.SWF Sg
  closed : SigClosed Sg
  ruleConstants : ∀ (b : Builtin) (u : Level), u.wf U → Declared Sg U b.name
    (if b = .exists ∨ b = .choose ∨ b = .take ∨ b = .eq ∨ b = .refl then [u] else []) (b.type u)
  theories : ∀ κ Θ, L.closerTheory κ = some Θ → ∀ c ∈ Θ, SigContains Sg c
  coreSubset : ∀ c ∈ L.core, SigContains Sg c

/-- A candidate for Γ restricted to K and ψ retains the required entries and their dependencies. -/
def RestrictionCandidate (H : Host) (Sg : Signature) (U : Nat) (Γ : Telescope)
    (K : List Name) (ψ : Term) (Δ : Telescope) : Prop :=
  Δ.Sublist Γ ∧
  (∀ e ∈ Γ, (e.value.isSome ∨ ¬ H.IsProp Sg U Γ e.type ∨ e.name ∈ K ∨ ψ.occurs e.name) → e ∈ Δ) ∧
  (∀ e ∈ Δ, ∀ d ∈ Γ, Telescope.mentions e d.name → d ∈ Δ)

/-- Γ restricted to K and ψ is the least candidate in the subsequence order. -/
def Restriction (H : Host) (Sg : Signature) (U : Nat) (Γ : Telescope)
    (K : List Name) (ψ : Term) (Δ : Telescope) : Prop :=
  RestrictionCandidate H Sg U Γ K ψ Δ ∧
  ∀ Δ', RestrictionCandidate H Sg U Γ K ψ Δ' → Δ.Sublist Δ'

/-- Least forward dependent set, before removing the targets. -/
def Dependents (Γ : Telescope) (xs : List Name) (Δ : Telescope) : Prop :=
  Δ.Sublist Γ ∧
  (∀ e ∈ Γ, (∃ x ∈ xs, Telescope.mentions e x) → e ∈ Δ) ∧
  (∀ e ∈ Γ, (∃ d ∈ Δ, Telescope.mentions e d.name) → e ∈ Δ) ∧
  ∀ Δ', Δ'.Sublist Γ →
    (∀ e ∈ Γ, (∃ x ∈ xs, Telescope.mentions e x) → e ∈ Δ') →
    (∀ e ∈ Γ, (∃ d ∈ Δ', Telescope.mentions e d.name) → e ∈ Δ') → Δ.Sublist Δ'

/-- κ[t̄] records the readings and the smallest permitted signature and telescope for the returned
term. -/
structure CloserInstance (H : Host) (L : Language H) (Sg : Signature) (U : Nat)
    (Γ : Telescope) (κ : Name) (ts : List Input) (ψ : Term) where
  theory : List Name
  declared : L.closerTheory κ = some theory
  readings : List Term
  readingCount : readings.length = ts.length
  readTerms : ∀ i (_hi : i < ts.length), Reading H L Sg U Γ false ts[i]! none readings[i]!
  /-- K consists of the facts free in the bracketed readings. -/
  facts : List Name
  factsExact : ∀ h, h ∈ facts ↔ Language.isFact H Sg U Γ h ∧ ∃ d ∈ readings, d.occurs h
  /-- The bracketed results are the constants in those readings that are results outside Σ₀. -/
  results : List Name
  resultsExact : ∀ r, r ∈ results ↔ Language.isResult H Sg r ∧
    ¬ L.base Sg r ∧ ∃ d ∈ readings, d.constant r
  /-- Γ″ is Γ restricted to K and the goal ψ. -/
  restricted : Telescope
  restricts : Restriction H Sg U Γ facts ψ restricted
  /-- C consists of the constants mentioned by ψ or an entry of Γ″. -/
  mentioned : Name → Prop
  mentionedExact : ∀ c, mentioned c ↔ ψ.constant c ∨ ∃ e ∈ restricted, Telescope.mentionsConst e c
  /-- The closer checks its term in the closure of Σ₀, its theory, the bracketed results and C. -/
  signature : Signature
  /-- Closure selects ambient declarations unchanged and in ambient order. -/
  inOrder : signature.Sublist Sg
  closes : ∀ c, SigContains signature c ↔ Closure Sg
    (fun c => L.base Sg c ∨ c ∈ theory ∨ c ∈ results ∨ mentioned c) c

/-- c ā records a declared head and one value per position, including the implicit positions. -/
structure ApplicationInstance (H : Host) (L : Language H) (Sg : Signature) (U : Nat)
    (Γ : Telescope) (c : Head) (as : List Argument) where
  headType : Term
  headDeclared : HeadType Sg U Γ c.term headType
  allowed : match c with
    | .fact h => Language.isFact H Sg U Γ h
    | .result r _ => Language.isResult H Sg r ∧
        ∀ E ∈ L.eliminators, E.name ≠ r
  /-- The spine ē contains one elaborated term at each position. -/
  values : List Term
  /-- A written argument occupies each explicit slot. An empty slot takes its recorded value from ē. -/
  slots : List (Option Argument)
  count : slots.length = values.length
  written : slots.filterMap id = as
  visibility : slots.map Option.isSome = L.binderVisibility Sg c
  positions : ∀ i (_hi : i < values.length), ∃ A B, productPrefix headType (values.take i) = some (.pi A B)

/-- ⟨b̄⟩ requires the expected type to expose a registered single-constructor type at these
parameters. -/
structure TupleInstance (H : Host) (L : Language H) (Sg : Signature) (U : Nat)
    (Γ : Telescope) (ψ : Term) where
  unit : SingleConstructor
  registered : unit ∈ L.units
  typeDeclared : Declared Sg U unit.typeName unit.levels unit.typeType
  constructorDeclared : Declared Sg U unit.constructor unit.levels unit.constructorType
  /-- These are the parameters d̄ in the exposed type S d̄. -/
  parameters : List Term
  arity : parameters.length = unit.parameters.length
  exposed : H.whnf Sg U ψ = Term.apps (.const unit.typeName unit.levels) parameters
namespace TupleInstance
/-- Instantiate each field type with the parameters and the values of the preceding fields. -/
def fieldsAt (s : TupleInstance H L Sg U Γ ψ) (es : List Term) : List Term :=
  s.unit.fields.mapIdx fun i f => Term.substMany
    ((s.unit.parameters.names.zip s.parameters) ++ (s.unit.fields.names.zip (es.take i))) f.type
/-- Assemble k d̄ ē by applying the constructor to its parameters and field values. -/
def assembled (s : TupleInstance H L Sg U Γ ψ) (es : List Term) : Term :=
  Term.apps (.const s.unit.constructor s.unit.levels) (s.parameters ++ es)
end TupleInstance

/-- Split uses the same one-constructor shape, with proposition-valued fields. -/
structure SplitInstance (H : Host) (L : Language H) (Sg : Signature) (U : Nat)
    (Γ : Telescope) (G : Term) (parts : List (SplitPart Proof)) extends TupleInstance H L Sg U Γ G where
  proposition : unit.resultSort = 0
  fieldProps : ∀ i (_hi : i < unit.fields.length),
    H.IsProp Sg U (unit.parameters ++ unit.fields.take i) unit.fields[i]!.type
  labels : parts.length = unit.fields.length
  freshLabels : (Γ.names ++ parts.map SplitPart.label).Nodup
  /-- The ith entry binds the label hᵢ at the field type Fᵢ instantiated with earlier labels. -/
  instantiated : Telescope
  instantiatedExact : instantiated = unit.fields.mapIdx fun i f =>
    ⟨parts[i]!.label, Term.substMany ((unit.parameters.names.zip parameters) ++
      (unit.fields.names.zip ((parts.take i).map fun part => Term.free part.label))) f.type, none, none⟩

namespace SplitInstance
/-- Sequence the field proofs with note, then apply the constructor to the named fields. -/
def assembled (s : SplitInstance H L Sg U Γ G parts) (es : List Term) : Term :=
  let final := Term.apps (.const s.unit.constructor s.unit.levels)
    (s.parameters ++ parts.map (fun part => .free part.label))
  (s.instantiated.zip es).foldr (fun fieldAndProof rest =>
    let field := fieldAndProof.1
    let proof := fieldAndProof.2
    let h := field.name
    Term.apps Builtin.note.term [field.type, H.whnf Sg U G, proof, Term.lambda h field.type rest]) final
end SplitInstance

/-- Expose each binder by weak-head reduction and open it with its arm name. After the last
binder, normalize the body once more before comparing it with the motive application. -/
inductive Exposes (H : Host) (Sg : Signature) (U : Nat) : Term → Telescope → Term → Prop where
  /-- With no binders left to expose, the weak-head form is T'. -/
  | done (exposesBody : H.whnf Sg U T = T') : Exposes H Sg U T [] T'
  /-- Expose a product, open its body at x and continue through Δ. -/
  | bind (product : H.whnf Sg U T = .pi A B) (body : Exposes H Sg U (Term.openAt (.free x) 0 B) Δ T') :
      Exposes H Sg U T (⟨x, A, none, none⟩ :: Δ) T'

/-- A Cases instance renames the dependent telescope and goal before substituting the targets.
A field followed by a defining equality names a let of Figure 6. For example, the read parameters
determine the target telescope, and the fresh names determine the renamed goal. The arm shape
determines each substituted telescope and goal pointwise. -/
structure CasesInstance (H : Host) (L : Language H) (Sg : Signature) (U : Nat)
    (Γ : Telescope) (G : Term) (xs vs : List Name) (E : Name) (bs : List Input)
    (arms : List (CaseArm Proof)) where
  /-- E carries the case names, binder counts and role of each argument in its original order. -/
  declaration : Eliminator
  registered : ∃ D ∈ L.eliminators, declaration.SameDeclaration D
  declarationValid : declaration.Valid
  declarationFresh : ∀ x ∈ declaration.binders.names, Γ.fresh x
  nameMatches : declaration.name = E
  declared : Declared Sg U E declaration.levels (declaration.binders.pi declaration.codomain)
  parameters : Telescope
  parameterRoles : parameters = (declaration.binders.zip declaration.roles).filterMap
    (fun p => if p.2 = .parameter then some p.1 else none)
  /-- The list b̄′ contains the readings of the written parameters b̄. -/
  values : List Term
  parameterCount : bs.length = parameters.length ∧ values.length = bs.length
  parameterRead : ∀ i (_hi : i < bs.length), Reading H L Sg U Γ true bs[i]!
    (some (Term.substMany (parameters.names.zip (values.take i)) parameters[i]!.type)) values[i]!
  /-- Z̄ is the target telescope after substituting the read parameters. -/
  targets : Telescope
  targetsExact : targets = declaration.targets.substMany (parameters.names.zip values)
  minorEntries : Telescope
  minorEntriesExact : minorEntries = Telescope.substMany (parameters.names.zip values)
    ((List.range declaration.caseNames.length).flatMap (fun i => declaration.entries (.minor i)))
  motiveType : Term
  /-- Mᵢ is the type of the ith minor premise after parameter substitution. -/
  minors : List Term
  minorsExact : minors = minorEntries.map Entry.type
  /-- Q, when present, is the side condition after parameter substitution. -/
  side : Option Term
  sideExact : side = (declaration.entries .side).head?.map (fun e =>
    Term.substMany (parameters.names.zip values) e.type)
  /-- Eᶜ abstracts in displayed order and applies E in declaration order. -/
  canonical : Term
  canonicalExact : canonical = declaration.displayedBinders.lambda
    (Term.apps (.const E declaration.levels) (declaration.binders.map fun e => .free e.name))
  canonicalTyped : H.typing Sg U Γ (Term.apps canonical values)
    (Term.all declaration.motiveName motiveType
      (minors.foldr Term.arrow
        (targets.pi (match side with
          | none => Term.apps (.free declaration.motiveName) targets.arguments
          | some Q => Term.arrow Q (Term.apps (.free declaration.motiveName) targets.arguments)))))
  motiveTypeExact : motiveType = targets.pi .prop
  sideProp : ∀ Q, side = some Q →
    H.IsProp Sg U (Γ.bind declaration.motiveName motiveType ++ targets) Q
  motiveNotInSide : ∀ Q, side = some Q → ¬ Q.occurs declaration.motiveName
  targetCount : xs.length = targets.length
  distinctTargets : xs.Nodup
  targetVariables : ∀ i (_hi : i < xs.length), ∃ e ∈ Γ, e.name = xs[i]! ∧ e.value = none ∧
    ¬ H.IsProp Sg U Γ e.type ∧ H.typing Sg U Γ (.free e.name)
      (Term.substMany (targets.names.zip ((xs.take i).map .free)) targets[i]!.type)
  forVariables : ∀ v ∈ vs, v ∉ xs ∧ ∃ e ∈ Γ, e.name = v ∧ e.value = none ∧ ¬ H.IsProp Sg U Γ e.type
  dependents : Telescope
  dependentExact : Dependents Γ (xs ++ vs) dependents
  /-- Δ retains the generalized variables and the dependents of both them and the targets,
  in Γ’s order, excluding the targets themselves. -/
  delta : Telescope
  deltaExact : delta = (Γ.filter (fun e => decide (e.name ∈ vs ∨ e ∈ dependents))).filter
    (fun e => decide (e.name ∉ xs))
  noTargets : xs = [] → vs = [] ∧ delta = []
  freshTargets : List Name
  freshDelta : List Name
  freshCounts : freshTargets.length = xs.length ∧ freshDelta.length = delta.length
  freshAll : (Γ.names ++ declaration.binders.names ++ freshTargets ++ freshDelta).Nodup
  /-- Δ° is the dependent telescope at fresh target and entry names, with its equation marks renamed. -/
  renamedDelta : Telescope
  /-- G° is the goal under the same simultaneous renaming. -/
  renamedGoal : Term
  renameDelta : renamedDelta = (delta.substMany ((xs.zip (freshTargets.map .free)) ++
    (delta.names.zip (freshDelta.map .free)))).mapIdx fun i e =>
      { e with name := freshDelta[i]!, equationFor := e.equationFor.map fun x =>
        ((delta.names.zip freshDelta).lookup x).getD x }
  renameGoal : renamedGoal = Term.substMany ((xs.zip (freshTargets.map .free)) ++
    (delta.names.zip (freshDelta.map .free))) G
  /-- C₀ abstracts the fresh targets in the dependent goal Π Δ° · G°. -/
  motive : Term
  motiveExact : motive = Telescope.lambda ((targets.substMany
    (targets.names.zip (freshTargets.map .free))).mapIdx fun i e =>
      { e with name := freshTargets[i]! }) (renamedDelta.pi renamedGoal)
  motiveTyped : H ⟦Sg; U; Γ ⊢ motive : motiveType⟧
  armCount : arms.length = declaration.caseNames.length ∧ minors.length = arms.length
  /-- Ȳᵢ is the telescope exposed by minor premise i at its written binder names. -/
  armBinders : List Telescope
  /-- τ̄ᵢ is the argument list of the motive at the end of minor premise i. -/
  armTargets : List (List Term)
  /-- Δᵢ substitutes the arm targets in Δ°. -/
  armDelta : List Telescope
  /-- Gᵢ substitutes the arm targets in G°. -/
  armGoal : List Term
  armDataCount : armBinders.length = arms.length ∧ armTargets.length = arms.length ∧
    armDelta.length = arms.length ∧ armGoal.length = arms.length
  armFresh : ∀ i (_hi : i < arms.length),
    (Γ.names ++ declaration.binders.names ++ freshTargets ++ armBinders[i]!.names ++ armDelta[i]!.names).Nodup
  armShapes : ∀ i (_hi : i < arms.length),
    arms[i]!.caseName = declaration.caseNames[i]! ∧ arms[i]!.binders.length = declaration.binderCounts[i]! ∧
    armBinders[i]!.names = arms[i]!.binders ∧ armTargets[i]!.length = xs.length ∧
    (∀ t ∈ armTargets[i]!, ¬ t.occurs declaration.motiveName) ∧
    Exposes H Sg U minors[i]! armBinders[i]! (Term.apps (.free declaration.motiveName) armTargets[i]!) ∧
    armDelta[i]! = renamedDelta.substMany (freshTargets.zip armTargets[i]!) ∧
    armGoal[i]! = Term.substMany (freshTargets.zip armTargets[i]!) renamedGoal
  /-- `declaredPositions` puts values, motive, arm lambdas, targets, and the
  optional side proof into E's declaration order. -/
  declaredPositions : List (BinderRole)
  originalOrder : declaredPositions = declaration.roles

namespace CasesInstance
/-- Substitute the actual target variables in the type of the side obligation. -/
def sideGoal (c : CasesInstance H L Sg U Γ G xs vs E bs arms) (Q : Term) :=
  Term.substMany (c.targets.names.zip (xs.map .free)) Q

/-- Apply E to the parameters, motive, arm functions, targets and side proof in declaration order,
then to the arguments of Δ. -/
def assembled (c : CasesInstance H L Sg U Γ G xs vs E bs arms)
    (sideTerm : Option Term) (es : List Term) : Term :=
  let actual := c.declaredPositions.filterMap fun role => match role with
    | .parameter => none -- Parameter positions are filled below by their ordinal.
    | .motive => some c.motive
    | .minor i => some ((c.armBinders[i]!.substMany [(c.declaration.motiveName, c.motive)]).lambda
        (c.armDelta[i]!.lambda es[i]!))
    | .target i => some (.free xs[i]!)
    | .side => sideTerm
  -- Preserve original parameter positions as well as the other role positions.
  let args := (c.declaredPositions.foldl (fun (acc : List Term × Nat × Nat) role =>
    let argsSoFar := acc.1
    let nextParameter := acc.2.1
    let nextOther := acc.2.2
    match role with
    | .parameter => (argsSoFar ++ [c.values[nextParameter]!], nextParameter + 1, nextOther)
    | _ => (argsSoFar ++ [actual[nextOther]!], nextParameter, nextOther + 1)) ([], 0, 0)).1
  Term.apps (Term.apps (.const E c.declaration.levels) args) c.delta.arguments
end CasesInstance

/-- A subject selects the proof, obligation, justification, argument or tuple-component judgment. -/
inductive Subject where
  /-- A proof p checked at a goal. -/
  | proof : Proof → Subject
  /-- An obligation R J with its reason. -/
  | obligation : Reason → JustificationForm → Subject
  /-- A justification j synthesizing a term. -/
  | just : Justification → Subject
  /-- An explicit argument a checked at a domain. -/
  | argument : Argument → Subject
  /-- A tuple component b checked at its field type. -/
  | component : Component → Subject
/-- A judgment records Γ, its subject, its expected type and its assembled host term. -/
structure Judgment where
  context : Telescope
  subject : Subject
  goal : Term
  term : Term

scoped notation:45 Γ:46 " ⊢ " p:46 " ⇐ " G:46 " ⇝ " e:46 =>
  Judgment.mk Γ (Subject.proof p) G e
scoped notation:45 Γ:46 " ⊢ₒ " R:46 " ; " J:46 " ⇐ " ψ:46 " ⇝ " e:46 =>
  Judgment.mk Γ (Subject.obligation R J) ψ e
scoped notation:45 Γ:46 " ⊢ⱼ " j:46 " ⇒ " e:46 " : " ψ:46 =>
  Judgment.mk Γ (Subject.just j) ψ e
scoped notation:45 Γ:46 " ⊢ₐ " a:46 " ⇒ " e:46 " ⇐ " A:46 =>
  Judgment.mk Γ (Subject.argument a) A e
scoped notation:45 Γ:46 " ⊢ᵦ " b:46 " ⇒ " e:46 " ⇐ " A:46 =>
  Judgment.mk Γ (Subject.component b) A e

/-- Single derivation family makes the simultaneous induction explicit. Premises
under `∀ i` represent the paper's finite lists of premises. -/
inductive Derivation (H : Host) (L : Language H) (Sg : Signature) (U : Nat) : Judgment → Type where
  /-- `Γ ⊢ₒ R ; j ⇐ ψ ⇝ e`.
  A justification discharges the obligation when its term meets the reason. -/
  | O_Just
      (justifies : Derivation H L Sg U (Γ ⊢ⱼ j ⇒ e : ψ))
      (meetsReason : L.met Sg U Γ R e) :
      Derivation H L Sg U (Γ ⊢ₒ R ; .just j ⇐ ψ ⇝ e)

  /-- `Γ ⊢ₒ R ; {p} ⇐ ψ ⇝ e`.
  A block discharges the obligation when its proof term meets the reason. -/
  | O_Block
      (proves : Derivation H L Sg U (Γ ⊢ p ⇐ ψ ⇝ e))
      (meetsReason : L.met Sg U Γ R e) :
      Derivation H L Sg U (Γ ⊢ₒ R ; .block p ⇐ ψ ⇝ e)

  /-- `Γ ⊢ⱼ t ⇒ e : ψ`.
  Read the term at the expected type. -/
  | J_Term
      (readsTerm : Reading H L Sg U Γ false t (some ψ) e) :
      Derivation H L Sg U (Γ ⊢ⱼ .term t ⇒ e : ψ)

  /-- `Γ ⊢ⱼ c ā ⇒ c ē : ψ`.
  Check each explicit argument at its instantiated domain and type the completed application. -/
  | J_App
      (application : ApplicationInstance H L Sg U Γ c as)
      (checksArguments : ∀ i (_hi : i < application.values.length) a A B, application.slots[i]! = some a →
        productPrefix application.headType (application.values.take i) = some (.pi A B) →
        Derivation H L Sg U (Γ ⊢ₐ a ⇒ application.values[i]! ⇐ A))
      (typed : H ⟦Sg; U; Γ ⊢ Term.apps c.term application.values : ψ⟧) :
      Derivation H L Sg U (Γ ⊢ⱼ .app c as ⇒ Term.apps c.term application.values : ψ)

  /-- `Γ ⊢ⱼ ⟨b̄⟩ ⇒ k d̄ ē : ψ`.
  Check the components in order, substituting earlier values into later field types. -/
  | J_Tuple
      (tuple : TupleInstance H L Sg U Γ ψ)
      (termCount : es.length = bs.length)
      (fieldCount : bs.length = tuple.unit.fields.length)
      (checksFields : ∀ i (_hi : i < bs.length), Derivation H L Sg U (Γ ⊢ᵦ bs[i]! ⇒ es[i]! ⇐ (tuple.fieldsAt es)[i]!)) :
      Derivation H L Sg U (Γ ⊢ⱼ .tuple bs ⇒ tuple.assembled es : ψ)

  /-- `Γ ⊢ⱼ κ[t̄] ⇒ e : ψ`.
  Type the recorded term in the restricted signature and telescope and require every bracketed
  dependency. -/
  | J_Closer
      (closer : CloserInstance H L Sg U Γ κ ts ψ)
      (typed : H ⟦closer.signature; U; closer.restricted ⊢ e : ψ⟧)
      (usesFacts : ∀ h ∈ closer.facts, e.occurs h)
      (usesResults : ∀ r ∈ closer.results, e.constant r) :
      Derivation H L Sg U (Γ ⊢ⱼ .closer κ ts ⇒ e : ψ)

  /-- `Γ ⊢ₐ t ⇒ e ⇐ A`.
  Read the explicit argument at its expected type. -/
  | A_Term
      (readsArgument : Reading H L Sg U Γ false t (some A) e) :
      Derivation H L Sg U (Γ ⊢ₐ .term t ⇒ e ⇐ A)

  /-- `Γ ⊢ₐ _ ⇒ e ⇐ A`.
  Fill a data hole with a recorded term of the expected type. -/
  | A_Hole
      (dataType : ¬ H.IsProp Sg U Γ A)
      (typed : H ⟦Sg; U; Γ ⊢ e : A⟧) :
      Derivation H L Sg U (Γ ⊢ₐ .hole ⇒ e ⇐ A)

  /-- `Γ ⊢ₐ κ[t̄] ⇒ e ⇐ A`.
  A closer may supply an argument whose type is a proposition. -/
  | A_Closer
      (proposition : H.IsProp Sg U Γ A)
      (justifies : Derivation H L Sg U (Γ ⊢ⱼ .closer κ ts ⇒ e : A)) :
      Derivation H L Sg U (Γ ⊢ₐ .closer κ ts ⇒ e ⇐ A)

  /-- `Γ ⊢ᵦ t ⇒ e ⇐ A`.
  A-Term also reads a term at the expected type of a tuple component. -/
  | A_ComponentTerm
      (readsComponent : Reading H L Sg U Γ false t (some A) e) :
      Derivation H L Sg U (Γ ⊢ᵦ .term t ⇒ e ⇐ A)

  /-- `Γ ⊢ᵦ j ⇒ e ⇐ A`.
  A justification may supply a proposition-valued tuple component. -/
  | A_Just
      (proposition : H.IsProp Sg U Γ A)
      (justifies : Derivation H L Sg U (Γ ⊢ⱼ j ⇒ e : A)) :
      Derivation H L Sg U (Γ ⊢ᵦ .just j ⇒ e ⇐ A)

  /-- `Γ ⊢ haveᵐ R h : φ by J · p ⇐ G ⇝ note e₁ (λ h · e₂)`. Bind the proof of φ as h in p,
  requiring p to use h in argument mode. -/
  | Have
      (readsClaim : Reading H L Sg U Γ true φ (some .prop) F)
      (fresh : Γ.fresh h)
      (provesClaim : Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ F ⇝ e₁))
      (continues : Derivation H L Sg U (Γ.bind h F ⊢ p ⇐ G ⇝ e₂))
      (usesClaim : m = .remark ∨ e₂.occurs h) :
      Derivation H L Sg U (Γ ⊢ .have m R h φ J p ⇐ G ⇝
        Term.apps Builtin.note.term [F, G, e₁, Term.lambda h F e₂])

  /-- `Γ ⊢ show R φ by J ⇐ G ⇝ e`.
  An obligation for the stated claim closes a definitionally equal goal. -/
  | Show
      (readsClaim : Reading H L Sg U Γ true φ (some .prop) F)
      (sameGoal : H ⟦Sg; U; Γ ⊢ F ≡ G⟧)
      (provesClaim : Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ F ⇝ e)) :
      Derivation H L Sg U (Γ ⊢ .show R φ J ⇐ G ⇝ e)

  /-- `Γ ⊢ suffices R φ by J · p ⇐ G ⇝ suffices e₁ e₂`.
  Justify the reduction from G to φ and prove φ in the continuation. -/
  | Suffices
      (readsClaim : Reading H L Sg U Γ true φ (some .prop) F)
      (provesReduction : Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ Term.arrow F G ⇝ e₁))
      (continues : Derivation H L Sg U (Γ ⊢ p ⇐ F ⇝ e₂)) :
      Derivation H L Sg U (Γ ⊢ .suffices R φ J p ⇐ G ⇝ Term.apps Builtin.suffices.term [F, G, e₁, e₂])

  /-- `Γ ⊢ let x : A · p ⇐ G ⇝ λ x · e`.
  Open a product goal at a fresh data variable of the stated domain. -/
  | Let
      (readsDomain : Reading H L Sg U Γ true domain none A)
      (typeDomain : H.IsType Sg U Γ A)
      (fresh : Γ.fresh x)
      (exposesProduct : H.whnf Sg U G = .pi A' B)
      (sameDomain : H ⟦Sg; U; Γ ⊢ A ≡ A'⟧)
      (dataDomain : ¬ H.IsProp Sg U Γ A)
      (continues : Derivation H L Sg U (Γ.bind x A ⊢ p ⇐ Term.openAt (.free x) 0 B ⇝ e)) :
      Derivation H L Sg U (Γ ⊢ .let x domain p ⇐ G ⇝ Term.lambda x A e)

  /-- `Γ ⊢ suppose h : φ · p ⇐ G ⇝ λ h · e`.
  Open a product goal at a fresh hypothesis of the stated proposition. -/
  | Suppose
      (readsClaim : Reading H L Sg U Γ true φ (some .prop) F)
      (fresh : Γ.fresh h)
      (exposesProduct : H.whnf Sg U G = .pi F' B)
      (sameDomain : H ⟦Sg; U; Γ ⊢ F ≡ F'⟧)
      (continues : Derivation H L Sg U (Γ.bind h F ⊢ p ⇐ Term.openAt (.free h) 0 B ⇝ e)) :
      Derivation H L Sg U (Γ ⊢ .suppose h φ p ⇐ G ⇝ Term.lambda h F e)

  /-- `Γ ⊢ choose R x : A, h : φ by J · p ⇐ G ⇝ choose e₁ (λ x h · e₂)`.
  Prove existence, then use the witness or its property in the continuation. -/
  | Choose
      (readsDomain : Reading H L Sg U Γ true domain none A)
      (typeDomain : H ⟦Sg; U; Γ ⊢ A : .sort u⟧)
      (freshWitness : Γ.fresh x)
      (readsProperty : Reading H L Sg U (Γ.bind x A) true φ (some .prop) F)
      (freshFact : (Γ.bind x A).fresh h)
      (provesExistence : Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ Builtin.existsTerm u A (Term.lambda x A F) ⇝ e₁))
      (continues : Derivation H L Sg U ((Γ.bind x A).bind h F ⊢ p ⇐ G ⇝ e₂))
      (usesWitnessOrFact : e₂.occurs x ∨ e₂.occurs h) :
      Derivation H L Sg U (Γ ⊢ .choose R x domain h φ J p ⇐ G ⇝
        Term.apps (Builtin.choose.term [u]) [A, Term.lambda x A F, G, e₁,
          Term.lambda x A (Term.lambda h F e₂)])

  /-- `Γ ⊢ take a · p ⇐ G ⇝ take d e`.
  Read a witness for an existential goal and prove the predicate at that witness. -/
  | Take
      (exposesExists : H.whnf Sg U G = Builtin.existsTerm u A (.lam A₁ F))
      (readsWitness : Reading H L Sg U Γ true a (some A) d)
      (continues : Derivation H L Sg U (Γ ⊢ p ⇐ Term.openAt d 0 F ⇝ e)) :
      Derivation H L Sg U (Γ ⊢ .take a p ⇐ G ⇝ Term.apps (Builtin.take.term [u]) [A, .lam A₁ F, d, e])

  /-- `Γ ⊢ let x = a · p ⇐ G ⇝ let x := d; note (refl x) (λ h · e)`.
  Extend the continuation with a local definition and its marked equation. -/
  | LetDef
      (readsValue : Reading H L Sg U Γ true a none d)
      (typed : H ⟦Sg; U; Γ ⊢ d : A⟧)
      (freshName : Γ.fresh x)
      (freshEquation : (Γ.define x A d).fresh h)
      (continues : Derivation H L Sg U ((Γ.define x A d).mark h x (Builtin.eqTerm u A (.free x) d) ⊢ p ⇐ G ⇝ e))
      (typeDomain : H ⟦Sg; U; Γ ⊢ A : .sort u⟧) :
      Derivation H L Sg U (Γ ⊢ .letDef x h a p ⇐ G ⇝
        Term.lets x A d (Term.apps Builtin.note.term [Builtin.eqTerm u A (.free x) d, G,
          Term.apps (Builtin.refl.term [u]) [A, .free x],
          Term.lambda h (Builtin.eqTerm u A (.free x) d) e]))

  /-- `Γ ⊢ split {hᵢ : pᵢ} ⇐ G ⇝ e`.
  Prove each field with the preceding field proofs available by name, then nest a note
  for each proof around the constructor applied to those names. -/
  | Split
      (split : SplitInstance H L Sg U Γ G parts)
      (fieldCount : es.length = parts.length)
      (provesParts : ∀ i (_hi : i < parts.length), Derivation H L Sg U
        (Γ ++ split.instantiated.take i ⊢ parts[i]!.proof ⇐ split.instantiated[i]!.type ⇝ es[i]!)) :
      Derivation H L Sg U (Γ ⊢ .split parts ⇐ G ⇝ split.assembled es)

  /-- `Γ ⊢ cases x̄ [for v̄] via E b̄ R by J {arms} ⇐ G ⇝ e`.
  Apply the declared eliminator to the motive, arm proofs, targets and any side proof in
  declaration order, then apply the result to the nondefinition entries of Δ. With no
  side condition, sidePresent forces both side inputs to be absent. -/
  | Cases
      (casesInstance : CasesInstance H L Sg U Γ G xs vs E bs arms)
      (sidePresent : sideJ.isSome = casesInstance.side.isSome ∧ sideTerm.isSome = casesInstance.side.isSome)
      (provesSide : ∀ J e₀ Q, sideJ = some J → sideTerm = some e₀ → casesInstance.side = some Q →
        Derivation H L Sg U (Γ ⊢ₒ R ; J ⇐ casesInstance.sideGoal Q ⇝ e₀))
      (armCount : es.length = arms.length)
      (provesArms : ∀ i (_hi : i < arms.length), Derivation H L Sg U
        (Γ ++ (casesInstance.armBinders[i]!.substMany
                [(casesInstance.declaration.motiveName, casesInstance.motive)]) ++
             casesInstance.armDelta[i]! ⊢ arms[i]!.proof ⇐ casesInstance.armGoal[i]! ⇝ es[i]!)) :
      Derivation H L Sg U (Γ ⊢ .cases xs vs E bs R sideJ arms ⇐ G ⇝ casesInstance.assembled sideTerm es)
end Arta
