[rules]: rules.md
[host]: host.md

# Definitions used by the rules

A record requires every listed field. A field written with := is fixed by its defining equality. In a defining equation, braces bind parameters inferred from the explicit arguments. In `H ⟦Σ; U; Γ ⊢ a : A⟧` and `H ⟦Σ; U; Γ ⊢ a ≡ b⟧`, H supplies the host typing and equality judgments in brackets. U counts the item’s universe parameters. In the equations below, `Term.occurs x t` means that x occurs free in t and `Term.constant c t` means that t mentions the constant c. The order of a list is significant, indices start at zero, and xs[i]! is a total lookup with a default beyond the list. Each indexed family of subderivations has a bound. [Inference rules][rules] · [Host assumptions][host]

## Reasons and the language

### Language

The language supplies the reader state and opened names, the raw-input test, head visibility, finite lists of registered declarations, core results, closer theories and equations. Each registration of a single-constructor type or eliminator fixes one universe instance. A use at another instance requires its own registration.

```text
Language (H : Host)
reader : H.ReaderState
names : H.OpenNames
-- The language supplies the raw parse-tree test on a written input.
raw : Signature → Telescope → String → Prop
-- Explicit/implicit position marks belong to the head declaration or entry.
binderVisibility : Signature → Head → List Bool
units : List SingleConstructor
eliminators : List Eliminator
core : List Name
closerTheory : Name → Option (List Name)
-- Library equations offered for each data constant.
equations : Name → List Name
```

### Language.met

Each named fact must occur free. A result citation requires its constant, a data citation accepts the constant or one of its equations, and a local definition citation accepts the name or a marked equation fact. A hence step also requires some fact to occur free.

```text
Language.met {H : Host} (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (R : Reason)
    (e : Term) :=
  (∀ (h : Name), h ∈ R.facts → Language.isFact H Σ U Γ h ∧ Term.occurs h e) ∧
  (∀ (c : Citation),
    c ∈ R.citations →
      match c with
      | Citation.result r => Language.isResult H Σ r ∧ Term.constant r e
      | Citation.data f =>
        Language.isData H Σ f ∧
          (Term.constant f e ∨ ∃ q, q ∈ L.equations f ∧ Term.constant q e)
      | Citation.definition x =>
        Language.isDefinition Γ x ∧
          (Term.occurs x e ∨ ∃ h, Telescope.equation Γ x h ∧ Term.occurs h e)) ∧
  (R.word = Word.hence → ∃ h, Language.isFact H Σ U Γ h ∧ Term.occurs h e)
```

### Language.isFact

A fact is an undefined local entry of propositional type.

```text
Language.isFact (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (x : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = x ∧ e.value = none ∧ Host.IsProp H Σ U Γ e.type
```

### Language.isResult

A result is a signature declaration whose type is a proposition.

```text
Language.isResult (H : Host) (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c ∧ Host.IsProp H Σ d.universeParams [] d.type
```

### Language.isData

A data constant is a signature declaration whose type is not a proposition.

```text
Language.isData (H : Host) (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c ∧ ¬Host.IsProp H Σ d.universeParams [] d.type
```

### Language.isDefinition

A local definition is an entry with a definiens.

```text
Language.isDefinition (Γ : Telescope) (x : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = x ∧ Option.isSome e.value = true
```

### Language.base

Σ₀ is the closure of all data constants and the declared core.

```text
Language.base {H : Host} (L : Language H) (Σ : Signature) (c : Name) :=
  Closure Σ
    (fun c =>
      c ∈ L.core ∨
        ∃ d, d ∈ Σ ∧ d.name = c ∧ ¬Host.IsProp H Σ d.universeParams [] d.type)
    c
```

## Premises of applications, tuples, closers, split and cases

### ApplicationInstance

c ā records a declared head and one value per position, including the implicit positions.

```text
ApplicationInstance (H : Host) (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (c :
    Head) (as : List Argument)
headType : Term
headDeclared : HeadType Σ U Γ (Head.term c) headType
allowed : match c with
| Head.fact h => Language.isFact H Σ U Γ h
| Head.result r us =>
  Language.isResult H Σ r ∧ ∀ (E : Eliminator), E ∈ L.eliminators → E.name ≠ r
-- The spine ē contains one elaborated term at each position.
values : List Term
-- A written argument occupies each explicit slot. An empty slot takes its recorded value from
-- ē.
slots : List (Option Argument)
count : List.length slots = List.length values
written : List.filterMap id slots = as
visibility : List.map Option.isSome slots = L.binderVisibility Σ c
positions : ∀ (i : Nat), i < List.length values → ∃ (A : Term), ∃ (B : Term), productPrefix
    headType (List.take i values) = some (Π y : A · B)
```

### TupleInstance

⟨b̄⟩ requires the expected type to expose a registered single-constructor type at these parameters.

```text
TupleInstance (H : Host) (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (ψ : Term)
unit : SingleConstructor
registered : unit ∈ L.units
typeDeclared : Declared Σ U unit.typeName unit.levels (SingleConstructor.typeType unit)
constructorDeclared : Declared Σ U unit.constructor unit.levels
    (SingleConstructor.constructorType unit)
-- These are the parameters d̄ in the exposed type S d̄.
parameters : List Term
arity : List.length parameters = List.length unit.parameters
exposed : whnf[Σ; U](ψ) = unit.typeName.⟨unit.levels⟩ parameters…
```

### CloserInstance

κ[t̄] records the readings and the smallest permitted signature and telescope for the returned term.

```text
CloserInstance (H : Host) (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (κ : Name)
    (ts : List Input) (ψ : Term)
theory : List Name
declared : L.closerTheory κ = some theory
readings : List Term
readingCount : List.length readings = List.length ts
readTerms : ∀ (i : Nat), i < List.length ts → Σ; U; Γ ⊢ read[raw](ts[i]!, none) = readings[i]!
-- K consists of the facts free in the bracketed readings.
facts : List Name
factsExact : ∀ (h : Name), h ∈ facts ↔ Language.isFact H Σ U Γ h ∧ (∃ (d : Term), d ∈ readings ∧
    h free in d)
-- The bracketed results are the constants in those readings that are results outside Σ₀.
results : List Name
resultsExact : ∀ (r : Name), r ∈ results ↔ Language.isResult H Σ r ∧ ¬(Language.base L Σ r) ∧ (∃
    (d : Term), d ∈ readings ∧ r occurs as a constant in d)
-- Γ″ is Γ restricted to K and the goal ψ.
restricted : Telescope
restricts : Restriction H Σ U Γ facts ψ restricted
-- C consists of the constants mentioned by ψ or an entry of Γ″.
mentioned : Name → Prop
mentionedExact : ∀ (c : Name), mentioned c ↔ c occurs as a constant in ψ ∨ (∃ (e : Entry), e ∈
    restricted ∧ Telescope.mentionsConst e c)
-- The closer checks its term in the closure of Σ₀, its theory, the bracketed results and C.
signature : Signature
-- Closure selects ambient declarations unchanged and in ambient order.
inOrder : List.Sublist signature Σ
closes : ∀ (c : Name), SigContains signature c ↔ Closure Σ (fun c => Language.base L Σ c ∨ c ∈
    theory ∨ c ∈ results ∨ mentioned c) c
```

### SplitInstance

Split uses the same one-constructor shape, with proposition-valued fields.

```text
SplitInstance (H : Host) (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (G : Term)
    (parts : List (SplitPart Proof))
toTupleInstance : TupleInstance H L Σ U Γ G
proposition : toTupleInstance.unit.resultSort = 0
fieldProps : ∀ (i : Nat), i < List.length toTupleInstance.unit.fields → Σ; U;
    toTupleInstance.unit.parameters ++ List.take i toTupleInstance.unit.fields ⊢
    toTupleInstance.unit.fields[i]!.type : Prop
labels : List.length parts = List.length toTupleInstance.unit.fields
freshLabels : List.Nodup (Telescope.names Γ ++ List.map SplitPart.label parts)
-- The ith entry binds the label hᵢ at the field type Fᵢ instantiated with earlier labels.
instantiated : Telescope
instantiatedExact : instantiated = List.mapIdx
  (fun i f =>
    { name := parts[i]!.label,
      type :=
        Term.substMany
          (List.zip (Telescope.names toTupleInstance.unit.parameters)
              toTupleInstance.parameters ++
            List.zip (Telescope.names toTupleInstance.unit.fields)
              (List.map (fun part => Term.free part.label) (List.take i parts)))
          f.type,
      value := none, equationFor := none })
  toTupleInstance.unit.fields
```

### CasesInstance

A Cases instance renames the dependent telescope and goal before substituting the targets. A field followed by a defining equality names a let of Figure 6. For example, the read parameters determine the target telescope, and the fresh names determine the renamed goal. The arm shape determines each substituted telescope and goal pointwise.

```text
CasesInstance (H : Host) (L : Language H) (Σ : Signature) (U : Nat) (Γ : Telescope) (G : Term)
    (xs : List Name) (vs : List Name) (E : Name) (bs : List Input) (arms : List (CaseArm Proof))
-- E carries the case names, binder counts and role of each argument in its original order.
declaration : Eliminator
registered : ∃ (D : Eliminator), D ∈ L.eliminators ∧ Eliminator.SameDeclaration declaration D
declarationValid : Eliminator.Valid declaration
declarationFresh : ∀ (x : Name), x ∈ Telescope.names declaration.binders → x fresh for Γ
nameMatches : declaration.name = E
declared : Declared Σ U E declaration.levels
  (Telescope.pi declaration.binders declaration.codomain)
-- parameterRoles fixes parameters.
parameters : Telescope := List.filterMap (fun p => if p.snd = BinderRole.parameter then some
    p.fst else none)
  (List.zip declaration.binders declaration.roles)
-- The list b̄′ contains the readings of the written parameters b̄.
values : List Term
parameterCount : List.length bs = List.length parameters ∧ List.length values = List.length bs
parameterRead : ∀ (i : Nat), i < List.length bs → Σ; U; Γ ⊢ read[stated](bs[i]!, some
    (Term.substMany (List.zip (Telescope.names parameters) (List.take i values))
  parameters[i]!.type)) = values[i]!
-- Z̄ is the target telescope after substituting the read parameters.
-- targetsExact fixes targets.
targets : Telescope := Telescope.substMany (List.zip (Telescope.names parameters) values)
    declaration.targets
-- minorEntriesExact fixes minorEntries.
minorEntries : Telescope := Telescope.substMany (List.zip (Telescope.names parameters) values)
  (List.flatMap (fun i => Eliminator.entries declaration (BinderRole.minor i))
    (List.range (List.length declaration.caseNames)))
-- motiveTypeExact fixes motiveType.
motiveType : Term := Telescope.pi targets Term.prop
-- Mᵢ is the type of the ith minor premise after parameter substitution.
-- minorsExact fixes minors.
minors : List Term := List.map Entry.type minorEntries
-- Q, when present, is the side condition after parameter substitution.
-- sideExact fixes side.
side : Option Term := Option.map
  (fun e => Term.substMany (List.zip (Telescope.names parameters) values) e.type)
  (List.head? (Eliminator.entries declaration BinderRole.side))
-- Eᶜ abstracts in displayed order and applies E in declaration order.
-- canonicalExact fixes canonical.
canonical : Term := Telescope.lambda (Eliminator.displayedBinders declaration)
  (Term.apps (Term.const E declaration.levels)
    (List.map (fun e => Term.free e.name) declaration.binders))
canonicalTyped : Σ; U; Γ ⊢ canonical values… : Term.all(declaration.motiveName, motiveType,
    foldr(Term.arrow, Telescope.pi targets
  (match side with
  | none => Term.apps (Term.free declaration.motiveName) (Telescope.arguments targets)
  | some Q =>
    Term.arrow Q
      (Term.apps (Term.free declaration.motiveName) (Telescope.arguments targets))), minors))
sideProp : ∀ (Q : Term), side = some Q → Σ; U; Telescope.bind Γ declaration.motiveName
    motiveType ++ targets ⊢ Q : Prop
motiveNotInSide : ∀ (Q : Term), side = some Q → ¬(declaration.motiveName free in Q)
targetCount : List.length xs = List.length targets
distinctTargets : List.Nodup xs
targetVariables : ∀ (i : Nat), i < List.length xs → ∃ (e : Entry), e ∈ Γ ∧ e.name = xs[i]! ∧
    e.value = none ∧ ¬(Σ; U; Γ ⊢ e.type : Prop) ∧ (Σ; U; Γ ⊢ e.name : Term.substMany
  (List.zip (Telescope.names targets) (List.map Term.free (List.take i xs)))
  targets[i]!.type)
forVariables : ∀ (v : Name), v ∈ vs → ¬(v ∈ xs) ∧ (∃ (e : Entry), e ∈ Γ ∧ e.name = v ∧ e.value =
    none ∧ ¬(Σ; U; Γ ⊢ e.type : Prop))
dependents : Telescope
dependentExact : Dependents Γ (xs ++ vs) dependents
-- Δ retains the generalized variables and the dependents of both them and the targets, in Γ’s
-- order, excluding the targets themselves.
-- deltaExact fixes delta.
delta : Telescope := List.filter (fun e => decide ¬e.name ∈ xs)
  (List.filter (fun e => decide (e.name ∈ vs ∨ e ∈ dependents)) Γ)
noTargets : xs = [] → vs = [] ∧ delta = []
freshTargets : List Name
freshDelta : List Name
freshCounts : List.length freshTargets = List.length xs ∧ List.length freshDelta = List.length
    delta
freshAll : List.Nodup
  (Telescope.names Γ ++ Telescope.names declaration.binders ++ freshTargets ++
    freshDelta)
-- Δ° is the dependent telescope at fresh target and entry names, with its equation marks
-- renamed.
-- renameDelta fixes renamedDelta.
renamedDelta : Telescope := List.mapIdx
  (fun i e =>
    { name := freshDelta[i]!, type := e.type, value := e.value,
      equationFor :=
        Option.map
          (fun x =>
            Option.getD (List.lookup x (List.zip (Telescope.names delta) freshDelta)) x)
          e.equationFor })
  (Telescope.substMany
    (List.zip xs (List.map Term.free freshTargets) ++
      List.zip (Telescope.names delta) (List.map Term.free freshDelta))
    delta)
-- G° is the goal under the same simultaneous renaming.
-- renameGoal fixes renamedGoal.
renamedGoal : Term := Term.substMany
  (List.zip xs (List.map Term.free freshTargets) ++
    List.zip (Telescope.names delta) (List.map Term.free freshDelta))
  G
-- C₀ abstracts the fresh targets in the dependent goal Π Δ° · G°.
-- motiveExact fixes motive.
motive : Term := Telescope.lambda
  (List.mapIdx
    (fun i e =>
      { name := freshTargets[i]!, type := e.type, value := e.value,
        equationFor := e.equationFor })
    (Telescope.substMany
      (List.zip (Telescope.names targets) (List.map Term.free freshTargets)) targets))
  (Telescope.pi renamedDelta renamedGoal)
motiveTyped : Σ; U; Γ ⊢ motive : motiveType
armCount : List.length arms = List.length declaration.caseNames ∧ List.length minors =
    List.length arms
-- Ȳᵢ is the telescope exposed by minor premise i at its written binder names.
armBinders : List Telescope
-- τ̄ᵢ is the argument list of the motive at the end of minor premise i.
armTargets : List (List Term)
-- Δᵢ substitutes the arm targets in Δ°.
armDelta : List Telescope
-- Gᵢ substitutes the arm targets in G°.
armGoal : List Term
armDataCount : List.length armBinders = List.length arms ∧ List.length armTargets = List.length
    arms ∧ List.length armDelta = List.length arms ∧ List.length armGoal = List.length arms
armFresh : ∀ (i : Nat), i < List.length arms → List.Nodup
  (Telescope.names Γ ++ Telescope.names declaration.binders ++ freshTargets ++
      Telescope.names armBinders[i]! ++
    Telescope.names armDelta[i]!)
armShapes : ∀ (i : Nat), i < List.length arms → arms[i]!.caseName = declaration.caseNames[i]! ∧
    List.length arms[i]!.binders = declaration.binderCounts[i]! ∧ Telescope.names armBinders[i]!
    = arms[i]!.binders ∧ List.length armTargets[i]! = List.length xs ∧ (∀ (t : Term), t ∈
    armTargets[i]! → ¬(declaration.motiveName free in t)) ∧ Exposes H Σ U minors[i]!
    armBinders[i]!
  (Term.apps (Term.free declaration.motiveName) armTargets[i]!) ∧ armDelta[i]! =
      Telescope.substMany (List.zip freshTargets armTargets[i]!) renamedDelta ∧ armGoal[i]! =
      Term.substMany (List.zip freshTargets armTargets[i]!) renamedGoal
-- `declaredPositions` puts values, motive, arm lambdas, targets, and the optional side proof
-- into E's declaration order.
-- originalOrder fixes declaredPositions.
declaredPositions : List BinderRole := declaration.roles
```

## Assembly and substitution

### TupleInstance.fieldsAt

Instantiate each field type with the parameters and the values of the preceding fields.

```text
TupleInstance.fieldsAt {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {ψ
    : Term} (s : TupleInstance H L Σ U Γ ψ) (es : List Term) :=
  List.mapIdx
    (fun i f =>
      Term.substMany
        (List.zip (Telescope.names s.unit.parameters) s.parameters ++
          List.zip (Telescope.names s.unit.fields) (List.take i es))
        f.type)
    s.unit.fields
```

### TupleInstance.assembled

Assemble k d̄ ē by applying the constructor to its parameters and field values.

```text
TupleInstance.assembled {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {ψ
    : Term} (s : TupleInstance H L Σ U Γ ψ) (es : List Term) :=
  Term.apps (Term.const s.unit.constructor s.unit.levels) (s.parameters ++ es)
```

### SplitInstance.assembled

Sequence the field proofs with note, then apply the constructor to the named fields.

```text
SplitInstance.assembled {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {G
    : Term} {parts : List (SplitPart Proof)} (s : SplitInstance H L Σ U Γ G parts) (es : List
    Term) :=
  let final :=
    Term.apps (Term.const s.unit.constructor s.unit.levels)
      (s.parameters ++ List.map (fun part => Term.free part.label) parts);
  List.foldr
    (fun fieldAndProof rest =>
      let field := fieldAndProof.fst;
      let proof := fieldAndProof.snd;
      let h := field.name;
      Term.apps (Builtin.term Builtin.note)
        [field.type, H.whnf Σ U G, proof, Term.lambda h field.type rest])
    final (List.zip s.instantiated es)
```

### CasesInstance.sideGoal

Substitute the actual target variables in the type of the side obligation.

```text
CasesInstance.sideGoal {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {G
    : Term} {xs : List Name} {vs : List Name} {E : Name} {bs : List Input} {arms : List (CaseArm
    Proof)} (c : CasesInstance H L Σ U Γ G xs vs E bs arms) (Q : Term) :=
  Term.substMany (List.zip (Telescope.names c.targets) (List.map Term.free xs)) Q
```

### CasesInstance.assembled

Apply E to the parameters, motive, arm functions, targets and side proof in declaration order, then to the arguments of Δ.

```text
CasesInstance.assembled {H : Host} {L : Language H} {Σ : Signature} {U : Nat} {Γ : Telescope} {G
    : Term} {xs : List Name} {vs : List Name} {E : Name} {bs : List Input} {arms : List (CaseArm
    Proof)} (c : CasesInstance H L Σ U Γ G xs vs E bs arms) (sideTerm : Option Term) (es : List
    Term) :=
  let actual :=
    List.filterMap
      (fun role =>
        match role with
        | BinderRole.parameter => none
        | BinderRole.motive => some c.motive
        | BinderRole.minor i =>
          some
            (Telescope.lambda
              (Telescope.substMany [(c.declaration.motiveName, c.motive)]
                c.armBinders[i]!)
              (Telescope.lambda c.armDelta[i]! es[i]!))
        | BinderRole.target i => some (Term.free xs[i]!)
        | BinderRole.side => sideTerm)
      c.declaredPositions;
  let args :=
    (List.foldl
        (fun acc role =>
          let argsSoFar := acc.fst;
          let nextParameter := acc.snd.fst;
          let nextOther := acc.snd.snd;
          match role with
          | BinderRole.parameter =>
            (argsSoFar ++ [c.values[nextParameter]!], nextParameter + 1, nextOther)
          | x => (argsSoFar ++ [actual[nextOther]!], nextParameter, nextOther + 1))
        ([], 0, 0) c.declaredPositions).fst;
  Term.apps (Term.apps (Term.const E c.declaration.levels) args)
    (Telescope.arguments c.delta)
```

## Constructor and eliminator declarations

### SingleConstructor

A declared single-constructor unit. No theorem assumes its applications sound.

```text
SingleConstructor
typeName : Name
constructor : Name
levels : List Level
parameters : Telescope
fields : Telescope
resultSort : Level
noDefinitions : ∀ (e : Entry), e ∈ parameters ++ fields → e.value = none
distinct : List.Nodup (Telescope.names (parameters ++ fields))
```

### SingleConstructor.result

Apply the declared type constructor to its parameters.

```text
SingleConstructor.result (s : SingleConstructor) :=
  Term.apps (Term.const s.typeName s.levels) (Telescope.arguments s.parameters)
```

### SingleConstructor.typeType

The type constructor abstracts over the parameters and returns its declared sort.

```text
SingleConstructor.typeType (s : SingleConstructor) :=
  Telescope.pi s.parameters (Term.sort s.resultSort)
```

### SingleConstructor.constructorType

The constructor abstracts over the parameters and fields and returns the applied type.

```text
SingleConstructor.constructorType (s : SingleConstructor) :=
  Telescope.pi s.parameters (Telescope.pi s.fields (SingleConstructor.result s))
```

### BinderRole

A role locates an eliminator argument in the displayed case rule.

```text
BinderRole : Type
-- A parameter read before case analysis.
parameter : BinderRole
-- The predicate applied to the targets.
motive : BinderRole
-- The premise proved by arm i.
minor : Nat → BinderRole
-- The variable analyzed at position i.
target : Nat → BinderRole
-- The optional side obligation.
side : BinderRole
```

### Eliminator

An eliminator records its original binder order, roles, target types and the names and arities of its cases.

```text
Eliminator
name : Name
levels : List Level
binders : Telescope
roles : List BinderRole
roleCount : List.length roles = List.length binders
motiveName : Name
targets : Telescope
caseNames : List Name
binderCounts : List Nat
caseCount : List.length caseNames = List.length binderCounts
codomain : Term
-- Permutation indexes for the displayed order (parameters, motive, minors, targets, side);
-- original binders retain their types and names.
displayed : List Nat
permutation : List.Perm displayed (List.range (List.length binders))
```

### Eliminator.entries

Select the binders with a given role in declaration order.

```text
Eliminator.entries (E : Eliminator) (role : BinderRole) :=
  List.filterMap (fun p => if p.snd = role then some p.fst else none)
    (List.zip E.binders E.roles)
```

### Eliminator.indices

Select the original positions of binders with a given role.

```text
Eliminator.indices (E : Eliminator) (role : BinderRole) :=
  List.filter (fun i => E.roles[i]! == role) (List.range (List.length E.binders))
```

### Eliminator.Valid

The role and arity checks give the declared shape. The last three clauses are D0, D1 and D2. D0 allows parameter types to depend only on parameters among the binders. D1 excludes target and side names from motive and minor types. D2 excludes each minor name from every later binder type.

```text
Eliminator.Valid (E : Eliminator) :=
  (∀ (e : Entry), e ∈ E.binders → Term.locallyClosedAt 0 e.type) ∧
  (List.Nodup (Telescope.names E.binders)) ∧
  (∀ (e : Entry), e ∈ E.binders → e.value = none) ∧
  (Eliminator.entries E BinderRole.motive =
    [{ name := E.motiveName, type := Telescope.pi E.targets Term.prop, value := none,
        equationFor := none }]) ∧
  (E.targets =
    List.flatMap (fun i => Eliminator.entries E (BinderRole.target i))
      (List.range (List.length E.targets))) ∧
  (E.codomain = Term.apps (Term.free E.motiveName) (Telescope.arguments E.targets)) ∧
  (∀ (i : Nat),
    List.length (Eliminator.entries E (BinderRole.minor i)) =
      if i < List.length E.caseNames then 1 else 0) ∧
  (∀ (i : Nat),
    List.length (Eliminator.entries E (BinderRole.target i)) =
      if i < List.length E.targets then 1 else 0) ∧
  (List.length (Eliminator.entries E BinderRole.side) ≤ 1) ∧
  (E.displayed =
    Eliminator.indices E BinderRole.parameter ++ Eliminator.indices E BinderRole.motive ++
          List.flatMap (fun i => Eliminator.indices E (BinderRole.minor i))
            (List.range (List.length E.caseNames)) ++
        List.flatMap (fun i => Eliminator.indices E (BinderRole.target i))
          (List.range (List.length E.targets)) ++
      Eliminator.indices E BinderRole.side) ∧
  (∀ (e : Entry),
    e ∈ Eliminator.entries E BinderRole.parameter →
      ∀ (x : Name),
        x ∈ Telescope.names E.binders →
          Term.occurs x e.type →
            x ∈ Telescope.names (Eliminator.entries E BinderRole.parameter)) ∧
  (∀ (p : Entry × BinderRole),
    p ∈ List.zip E.binders E.roles →
      (p.snd = BinderRole.motive ∨ ∃ i, p.snd = BinderRole.minor i) →
        ∀ (x : Name),
          x ∈
              Telescope.names E.targets ++
                Telescope.names (Eliminator.entries E BinderRole.side) →
            ¬Term.occurs x p.fst.type) ∧
  (∀ (i j : Nat),
    i < List.length E.binders →
      j < List.length E.binders →
        i < j →
          (∃ k, E.roles[i]! = BinderRole.minor k) →
            ¬Term.occurs E.binders[i]!.name E.binders[j]!.type)
```

### Eliminator.SameDeclaration

A rule instance may alpha-rename the declaration's binders. Its closed host type, role positions, universe instance, and cases remain identical.

```text
Eliminator.SameDeclaration (E : Eliminator) (D : Eliminator) :=
  (E.name = D.name) ∧
  (E.levels = D.levels) ∧
  (E.roles = D.roles) ∧
  (E.caseNames = D.caseNames) ∧
  (E.binderCounts = D.binderCounts) ∧
  (E.displayed = D.displayed) ∧
  (Telescope.pi E.binders E.codomain = Telescope.pi D.binders D.codomain)
```

### Eliminator.displayedBinders

Arrange the original binders in the order used to display the eliminator.

```text
Eliminator.displayedBinders (E : Eliminator) :=
  List.map (fun i => E.binders[i]!) E.displayed
```

## Restriction, dependency and exposure

### RestrictionCandidate

A candidate for Γ restricted to K and ψ retains the required entries and their dependencies.

```text
RestrictionCandidate (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (K : List Name) (ψ :
    Term) (Δ : Telescope) :=
  (List.Sublist Δ Γ) ∧
  (∀ (e : Entry),
    e ∈ Γ →
      Option.isSome e.value = true ∨
          ¬Host.IsProp H Σ U Γ e.type ∨ e.name ∈ K ∨ Term.occurs e.name ψ →
        e ∈ Δ) ∧
  (∀ (e : Entry), e ∈ Δ → ∀ (d : Entry), d ∈ Γ → Telescope.mentions e d.name → d ∈ Δ)
```

### Restriction

Γ restricted to K and ψ is the least candidate in the subsequence order.

```text
Restriction (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (K : List Name) (ψ : Term) (Δ :
    Telescope) :=
  (RestrictionCandidate H Σ U Γ K ψ Δ) ∧
  (∀ (Δ' : Telescope), RestrictionCandidate H Σ U Γ K ψ Δ' → List.Sublist Δ Δ')
```

### Dependents

Least forward dependent set, before removing the targets.

```text
Dependents (Γ : Telescope) (xs : List Name) (Δ : Telescope) :=
  (List.Sublist Δ Γ) ∧
  (∀ (e : Entry), e ∈ Γ → (∃ x, x ∈ xs ∧ Telescope.mentions e x) → e ∈ Δ) ∧
  (∀ (e : Entry), e ∈ Γ → (∃ d, d ∈ Δ ∧ Telescope.mentions e d.name) → e ∈ Δ) ∧
  (∀ (Δ' : List Entry),
    List.Sublist Δ' Γ →
      (∀ (e : Entry), e ∈ Γ → (∃ x, x ∈ xs ∧ Telescope.mentions e x) → e ∈ Δ') →
        (∀ (e : Entry), e ∈ Γ → (∃ d, d ∈ Δ' ∧ Telescope.mentions e d.name) → e ∈ Δ') →
          List.Sublist Δ Δ')
```

### Closure

A dependency closure includes entire declaration units.

```text
Closure (Σ : Signature) (seeds : Name → Prop) : Name → Prop
-- Every seed belongs to its closure.
seed : ∀ (c : Name), seeds c → Closure Σ seeds c
-- Include the constants in the type of an included declaration.
type : ∀ (c : Name), ∀ (d : Declaration), ∀ (k : Name), Closure Σ seeds c → d ∈ Σ → d.name = c →
    k occurs as a constant in d.type → Closure Σ seeds k
-- Include the constants in its transparent body.
value : ∀ (c : Name), ∀ (d : Declaration), ∀ (a : Term), ∀ (k : Name), Closure Σ seeds c → d ∈ Σ
    → d.name = c → d.value = some a → k occurs as a constant in a → Closure Σ seeds k
-- Include every declaration in the same unit.
unit : ∀ (c : Name), ∀ (d : Declaration), ∀ (d' : Declaration), Closure Σ seeds c → d ∈ Σ →
    d.name = c → d' ∈ Σ → d'.unit = d.unit → Closure Σ seeds d'.name
```

### Exposes

Expose each binder by weak-head reduction and open it with its arm name. After the last binder, normalize the body once more before comparing it with the motive application.

```text
Exposes (H : Host) (Σ : Signature) (U : Nat) : Term → Telescope → Term → Prop
-- With no binders left to expose, the weak-head form is T'.
done : ∀ (T : Term), ∀ (T' : Term), whnf[Σ; U](T) = T' → Exposes H Σ U T [] T'
-- Expose a product, open its body at x and continue through Δ.
bind : ∀ (T : Term), ∀ (A : Term), ∀ (B : Term), ∀ (x : Name), ∀ (Δ : Telescope), ∀ (T' : Term),
    whnf[Σ; U](T) = (Π y : A · B) → Exposes H Σ U (Term.openAt (Term.free x) 0 B) Δ T' → Exposes
    H Σ U T ({ name := x, type := A, value := none, equationFor := none } :: Δ) T'
```

### HeadType

The type of an application head comes from its instantiated declaration or its local entry.

```text
HeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ c us, head = Term.const c us ∧ Declared Σ U c us T) ∨
    ∃ e, e ∈ Γ ∧ head = Term.free e.name ∧ T = e.type
```

### GenerationHeadType

An eligible head for X2(c) is a constant at the universe instance used or a local entry without a definition (a variable or a fact).

```text
GenerationHeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ c us, head = Term.const c us ∧ Declared Σ U c us T) ∨
    ∃ e, e ∈ Γ ∧ head = Term.free e.name ∧ T = e.type ∧ e.value = none
```

### HasBinders

The declared type has at least n syntactic binders, before any arguments are substituted. The remaining body need not be a proposition or a product.

```text
HasBinders : Nat → Term → Prop
-- Every type has at least zero leading binders.
zero : ∀ (T : Term), HasBinders 0 T
-- A product adds one binder to those in its codomain.
succ : ∀ (n : Nat), ∀ (B : Term), ∀ (A : Term), HasBinders n B → HasBinders (n + 1) (Term.pi A
    B)
```

### productPrefix

Consume only actual leading products; used by generation X2(c).

```text
productPrefix (t : Term) (xs : List Term) :=
  match t, xs with
  | T, [] => some T
  | Term.pi A B, a :: as => productPrefix (Term.openAt a 0 B) as
  | x, head :: tail => none
```

### Head.term

Interpret a local head as a free variable and a result as a signature constant.

```text
Head.term (x : Head) :=
  match x with
  | Head.fact h => Term.free h
  | Head.result r us => Term.const r us
```

## Telescopes and signatures

### Entry

A local declaration records a name, its type, an optional definiens and an optional equation mark.

```text
Entry
name : Name
type : Term
value : Option Term
equationFor : Option Name
```

### Entry.unmark

Erase the equation mark of an assumption, and leave a definition as it is.

```text
Entry.unmark (e : Entry) :=
  match e.value with
  | none => { name := e.name, type := e.type, value := e.value, equationFor := none }
  | some val => e
```

### Telescope

A telescope Γ lists entries in dependency order, oldest first.

```text
Telescope :=
  List Entry
```

### Telescope.names

List the bound names in telescope order.

```text
Telescope.names (Γ : Telescope) :=
  List.map Entry.name Γ
```

### Telescope.fresh

A name is fresh for Γ when no entry in Γ binds it.

```text
Telescope.fresh (Γ : Telescope) (x : Name) :=
  ¬x ∈ Telescope.names Γ
```

### Telescope.bind

Extend Γ with the assumption x : A.

```text
Telescope.bind (Γ : Telescope) (x : Name) (A : Term) :=
  Γ ++ [{ name := x, type := A, value := none, equationFor := none }]
```

### Telescope.define

Extend Γ with the local definition x : A := a.

```text
Telescope.define (Γ : Telescope) (x : Name) (A : Term) (a : Term) :=
  Γ ++ [{ name := x, type := A, value := some a, equationFor := none }]
```

### Telescope.mark

Extend Γ with a fact h : A marked as the equation of x.

```text
Telescope.mark (Γ : Telescope) (h : Name) (x : Name) (A : Term) :=
  Γ ++ [{ name := h, type := A, value := none, equationFor := some x }]
```

### Telescope.equation

Marks survive subsequences and substitution. On assumptions they do not affect typing or equality.

```text
Telescope.equation (Γ : Telescope) (x : Name) (h : Name) :=
  ∃ e, e ∈ Γ ∧ e.name = h ∧ e.equationFor = some x
```

### Telescope.mentions

An entry mentions x when x occurs in its type or definiens.

```text
Telescope.mentions (e : Entry) (x : Name) :=
  Term.occurs x e.type ∨ ∃ a, e.value = some a ∧ Term.occurs x a
```

### Telescope.mentionsConst

An entry mentions c when c occurs in its type or definiens.

```text
Telescope.mentionsConst (e : Entry) (c : Name) :=
  Term.constant c e.type ∨ ∃ a, e.value = some a ∧ Term.constant c a
```

### Telescope.pi

Form Π Δ · G, retaining local definitions as lets.

```text
Telescope.pi (Δ : Telescope) (t : Term) :=
  match Δ, t with
  | [], G => G
  | e :: Δ, G =>
    match e.value with
    | none => Term.all e.name e.type (Telescope.pi Δ G)
    | some a => Term.lets e.name e.type a (Telescope.pi Δ G)
```

### Telescope.lambda

Form λ Δ · e, retaining local definitions as lets.

```text
Telescope.lambda (Δ : Telescope) (t : Term) :=
  match Δ, t with
  | [], e => e
  | d :: Δ, e =>
    match d.value with
    | none => Term.lambda d.name d.type (Telescope.lambda Δ e)
    | some a => Term.lets d.name d.type a (Telescope.lambda Δ e)
```

### Telescope.arguments

The arguments ⟨Δ⟩ are the free names of entries without a definiens.

```text
Telescope.arguments (Δ : Telescope) :=
  List.filterMap
    (fun e => if Option.isNone e.value = true then some (Term.free e.name) else none) Δ
```

### Telescope.subst

Substitute a for x in the types and definientia throughout Γ.

```text
Telescope.subst (x : Name) (a : Term) (Γ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.subst x a e.type,
        value := Option.map (Term.subst x a) e.value, equationFor := e.equationFor })
    Γ
```

### Telescope.substMany

Substitute simultaneously in every type and definiens of Δ.

```text
Telescope.substMany (σ : List (Name × Term)) (Δ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.substMany σ e.type,
        value := Option.map (Term.substMany σ) e.value, equationFor := e.equationFor })
    Δ
```

### Declaration

A signature declaration records a constant, its universe arity, type, optional body and declaration unit.

```text
Declaration
name : Name
universeParams : Nat
type : Term
value : Option Term
unit : Name
```

### Signature

A signature Σ lists global declarations in dependency order.

```text
Signature :=
  List Declaration
```

### Declared

The constant c has type A at a universe instance us of the declared arity whose levels are in scope in U.

```text
Declared (Σ : Signature) (U : Nat) (c : Name) (us : List Level) (A : Term) :=
  ∃ d,
    d ∈ Σ ∧
      d.name = c ∧
        d.universeParams = List.length us ∧
          (∀ (l : Level), l ∈ us → Level.wf U l) ∧ Term.instantiateLevels us d.type = A
```

### SigContains

The signature Σ contains a declaration for c.

```text
SigContains (Σ : Signature) (c : Name) :=
  ∃ d, d ∈ Σ ∧ d.name = c
```

### ClosedIn

A subsequence is closed when it contains exactly its dependency closure in the ambient signature.

```text
ClosedIn (ambient : Signature) (subset : Signature) :=
  ∀ (c : Name), Closure ambient (SigContains subset) c ↔ SigContains subset c
```

### SigClosed

A signature is closed under its own declaration dependencies.

```text
SigClosed (Σ : Signature) :=
  ClosedIn Σ Σ
```

### WellFormed

A well-formed telescope Γ extends the empty telescope with typed, fresh entries.

```text
WellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop) (Σ : Signature) (U : Nat)
    : Telescope → Prop
-- The empty telescope is well formed.
nil : WFtel(Σ; U; [])
-- Extend Γ by a fresh assumption of a well-sorted type, carrying any equation mark.
bind : ∀ (Γ : Telescope), ∀ (x : Name), ∀ (A : Term), ∀ (u : Level), ∀ (equationMark : Option
    Name), WFtel(Σ; U; Γ) → x fresh for Γ → (Σ; U; Γ ⊢ A : Sort u) → WFtel(Σ; U; Γ ++ [{ name :=
    x, type := A, value := none, equationFor := equationMark }])
-- Extend Γ by a fresh definition with a typed value.
define : ∀ (Γ : Telescope), ∀ (x : Name), ∀ (a : Term), ∀ (A : Term), WFtel(Σ; U; Γ) → x fresh
    for Γ → (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ, x : A := a)
```

### SigWellFormed

A well-formed signature Σ extends the empty signature with fresh, typed declarations.

```text
SigWellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop) : Signature → Prop
-- The empty signature is well formed.
nil : WFsig([])
-- Declare a fresh opaque constant of a type sorted under its own universe parameters.
opaque : ∀ (Σ : Signature), ∀ (c : Name), ∀ (parameterCount : Nat), ∀ (A : Term), ∀ (u : Level),
    ∀ (unit : Name), WFsig(Σ) → ¬(SigContains Σ c) → (Σ; parameterCount; [] ⊢ A : Sort u) →
    WFsig(Σ ++
  [{ name := c, universeParams := parameterCount, type := A, value := none,
      unit := unit }])
-- Declare a fresh transparent constant whose body is typed under its own universe parameters.
transparent : ∀ (Σ : Signature), ∀ (c : Name), ∀ (parameterCount : Nat), ∀ (a : Term), ∀ (A :
    Term), ∀ (unit : Name), WFsig(Σ) → ¬(SigContains Σ c) → (Σ; parameterCount; [] ⊢ a : A) →
    WFsig(Σ ++
  [{ name := c, universeParams := parameterCount, type := A, value := some a,
      unit := unit }])
```

### Host.WF

WF Σ U Γ means that Γ is a well-formed telescope for an item with U universe parameters in Σ.

```text
Host.WF (H : Host) :=
  WellFormed H.typing
```

### Host.SWF

SWF Σ means that Σ is a well-formed signature.

```text
Host.SWF (H : Host) :=
  SigWellFormed H.typing
```

### Host.IsProp

A is a proposition in Γ when the host assigns it Prop.

```text
Host.IsProp (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  H ⟦Σ; U; Γ ⊢ A : Term.prop⟧
```

### Host.IsType

A is a type in Γ when the host assigns it some sort.

```text
Host.IsType (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  ∃ u, H ⟦Σ; U; Γ ⊢ A : Term.sort u⟧
```

## Host terms and one-hole contexts

### Name

A natural number identifies a free variable or a signature constant.

```text
Name :=
  Nat
```

### Level

Universe expressions give the level u of Sort u and the instances of polymorphic constants.

```text
Level : Type
-- The bottom universe level, 0.
zero : Level
-- The successor u + 1.
succ : Level → Level
-- The maximum of two levels.
max : Level → Level → Level
-- The impredicative maximum used for dependent products.
imax : Level → Level → Level
-- The universe parameter at position i in a declaration.
param : Nat → Level
```

### Level.ofNat

The numeral n denotes n successors of universe zero.

```text
Level.ofNat (i : Nat) :=
  match i with
  | 0 => Level.zero
  | Nat.succ n => Level.succ (Level.ofNat n)
```

### Level.wf

A level is in scope when each of its parameters is among the item's U parameters.

```text
Level.wf (U : Nat) (u : Level) :=
  match u with
  | Level.zero => True
  | Level.param i => i < U
  | Level.succ u => Level.wf U u
  | Level.max u v => Level.wf U u ∧ Level.wf U v
  | Level.imax u v => Level.wf U u ∧ Level.wf U v
```

### Level.instantiate

Substitute the levels of one universe instance for the parameters of a declaration.

```text
Level.instantiate (us : List Level) (u : Level) :=
  match u with
  | Level.param n => us[n]!
  | Level.succ u => Level.succ (Level.instantiate us u)
  | Level.max u v => Level.max (Level.instantiate us u) (Level.instantiate us v)
  | Level.imax u v => Level.imax (Level.instantiate us u) (Level.instantiate us v)
  | Level.zero => Level.zero
```

### Term

Host syntax for names, sorts, application, dependent products, functions and local definitions.

```text
Term : Type
-- The variable bound index binders outward, with zero for the nearest binder.
bound : Nat → Term
-- The local variable x.
free : Name → Term
-- The constant c at universe instance us.
const : Name → List Level → Term
-- The sort at level u.
sort : Level → Term
-- Application f a.
app : Term → Term → Term
-- The dependent product Π x : A · B, with x bound in B.
pi : Term → Term → Term
-- The abstraction λ x : A · e, with x bound in e.
lam : Term → Term → Term
-- The local definition let x : A := a in e, with x bound in e.
letE : Term → Term → Term → Term
```

### Term.prop

Prop is the sort at universe zero.

```text
Term.prop :=
  Term.sort 0
```

### Term.apps

The spine f a₁ … aₙ associates to the left.

```text
Term.apps (f : Term) (as : List Term) :=
  List.foldl Term.app f as
```

### Term.all

Form Π x : A · B by closing the free name x in B.

```text
Term.all (x : Name) (A : Term) (B : Term) :=
  Term.pi A (Term.close x 0 B)
```

### Term.lambda

Form λ x : A · e by closing the free name x in e.

```text
Term.lambda (x : Name) (A : Term) (e : Term) :=
  Term.lam A (Term.close x 0 e)
```

### Term.lets

Form let x : A := a in e by closing x in the body.

```text
Term.lets (x : Name) (A : Term) (a : Term) (e : Term) :=
  Term.letE A a (Term.close x 0 e)
```

### Term.arrow

Form A → B. A locally closed B has no loose indices to shift under the binder.

```text
Term.arrow (A : Term) (B : Term) :=
  Term.pi A B
```

### Term.close

Close a free telescope name under `depth` binders.

```text
Term.close (x : Name) (depth : Nat) (t : Term) :=
  match t with
  | Term.free y => if y = x then Term.bound depth else Term.free y
  | Term.app f a => Term.app (Term.close x depth f) (Term.close x depth a)
  | Term.pi A B => Term.pi (Term.close x depth A) (Term.close x (depth + 1) B)
  | Term.lam A b => Term.lam (Term.close x depth A) (Term.close x (depth + 1) b)
  | Term.letE A a b =>
    Term.letE (Term.close x depth A) (Term.close x depth a) (Term.close x (depth + 1) b)
  | t => t
```

### Term.openAt

Open one binder with a locally closed term. No shifting is needed for it.

```text
Term.openAt (a : Term) (depth : Nat) (t : Term) :=
  match t with
  | Term.bound i => if i = depth then a else Term.bound i
  | Term.app f b => Term.app (Term.openAt a depth f) (Term.openAt a depth b)
  | Term.pi A B => Term.pi (Term.openAt a depth A) (Term.openAt a (depth + 1) B)
  | Term.lam A b => Term.lam (Term.openAt a depth A) (Term.openAt a (depth + 1) b)
  | Term.letE A v b =>
    Term.letE (Term.openAt a depth A) (Term.openAt a depth v)
      (Term.openAt a (depth + 1) b)
  | t => t
```

### Term.subst

Substitute a for each free occurrence of x in a term.

```text
Term.subst (x : Name) (a : Term) (t : Term) :=
  match t with
  | Term.free y => if y = x then a else Term.free y
  | Term.app f b => Term.app (Term.subst x a f) (Term.subst x a b)
  | Term.pi A B => Term.pi (Term.subst x a A) (Term.subst x a B)
  | Term.lam A b => Term.lam (Term.subst x a A) (Term.subst x a b)
  | Term.letE A v b => Term.letE (Term.subst x a A) (Term.subst x a v) (Term.subst x a b)
  | t => t
```

### Term.substMany

Simultaneous substitution replaces only free names, never bound indices.

```text
Term.substMany (σ : List (Name × Term)) (t : Term) :=
  match t with
  | Term.free x => Option.getD (List.lookup x σ) (Term.free x)
  | Term.app f a => Term.app (Term.substMany σ f) (Term.substMany σ a)
  | Term.pi A B => Term.pi (Term.substMany σ A) (Term.substMany σ B)
  | Term.lam A b => Term.lam (Term.substMany σ A) (Term.substMany σ b)
  | Term.letE A a b =>
    Term.letE (Term.substMany σ A) (Term.substMany σ a) (Term.substMany σ b)
  | t => t
```

### Term.instantiateLevels

Instantiate all universe parameters in the sorts and constants of a term.

```text
Term.instantiateLevels (us : List Level) (t : Term) :=
  match t with
  | Term.sort u => Term.sort (Level.instantiate us u)
  | Term.const c vs => Term.const c (List.map (Level.instantiate us) vs)
  | Term.app f a => Term.app (Term.instantiateLevels us f) (Term.instantiateLevels us a)
  | Term.pi A B => Term.pi (Term.instantiateLevels us A) (Term.instantiateLevels us B)
  | Term.lam A b => Term.lam (Term.instantiateLevels us A) (Term.instantiateLevels us b)
  | Term.letE A a b =>
    Term.letE (Term.instantiateLevels us A) (Term.instantiateLevels us a)
      (Term.instantiateLevels us b)
  | t => t
```

### Term.levelsWF

Every sort and every instance of a constant uses levels in the item's universe context.

```text
Term.levelsWF (U : Nat) (t : Term) :=
  match t with
  | Term.bound index => True
  | Term.free x => True
  | Term.sort u => Level.wf U u
  | Term.const c us => ∀ (l : Level), l ∈ us → Level.wf U l
  | Term.app f a => Term.levelsWF U f ∧ Term.levelsWF U a
  | Term.pi f a => Term.levelsWF U f ∧ Term.levelsWF U a
  | Term.lam f a => Term.levelsWF U f ∧ Term.levelsWF U a
  | Term.letE A a b => Term.levelsWF U A ∧ Term.levelsWF U a ∧ Term.levelsWF U b
```

### Term.locallyClosedAt

At depth n every bound index must refer to one of the enclosing binders.

```text
Term.locallyClosedAt (i : Nat) (t : Term) :=
  match i, t with
  | n, Term.bound i => i < n
  | x, Term.free x_1 => True
  | x, Term.const c us => True
  | x, Term.sort u => True
  | n, Term.app f a => Term.locallyClosedAt n f ∧ Term.locallyClosedAt n a
  | n, Term.pi A B => Term.locallyClosedAt n A ∧ Term.locallyClosedAt (n + 1) B
  | n, Term.lam A B => Term.locallyClosedAt n A ∧ Term.locallyClosedAt (n + 1) B
  | n, Term.letE A a b =>
    Term.locallyClosedAt n A ∧ Term.locallyClosedAt n a ∧ Term.locallyClosedAt (n + 1) b
```

### Term.occurs

The name x occurs free in the term.

```text
Term.occurs (x : Name) (t : Term) :=
  match t with
  | Term.free y => y = x
  | Term.app f a => Term.occurs x f ∨ Term.occurs x a
  | Term.pi f a => Term.occurs x f ∨ Term.occurs x a
  | Term.lam f a => Term.occurs x f ∨ Term.occurs x a
  | Term.letE A a b => Term.occurs x A ∨ Term.occurs x a ∨ Term.occurs x b
  | x => False
```

### Term.constant

The term mentions the signature constant c at some universe instance.

```text
Term.constant (c : Name) (t : Term) :=
  match t with
  | Term.const d us => d = c
  | Term.app f a => Term.constant c f ∨ Term.constant c a
  | Term.pi f a => Term.constant c f ∨ Term.constant c a
  | Term.lam f a => Term.constant c f ∨ Term.constant c a
  | Term.letE A a b => Term.constant c A ∨ Term.constant c a ∨ Term.constant c b
  | x => False
```

### TermContext

Named one-hole contexts close names only when crossing their binder.

```text
TermContext : Type
-- The hole itself.
hole : TermContext
-- The hole in the function of an application.
appLeft : TermContext → Term → TermContext
-- The hole in an argument.
appRight : Term → TermContext → TermContext
-- The hole in a product domain.
piDomain : TermContext → Term → TermContext
-- The hole in a product codomain under x.
piBody : Name → Term → TermContext → TermContext
-- The hole in a parameter type.
lamDomain : TermContext → Term → TermContext
-- The hole in a function body under x.
lamBody : Name → Term → TermContext → TermContext
-- The hole in a local definition’s type.
letType : TermContext → Term → Term → TermContext
-- The hole in its value.
letValue : Term → TermContext → Term → TermContext
-- The hole in its body under x.
letBody : Name → Term → Term → TermContext → TermContext
```

### TermContext.fill

C[a] fills the hole with a and closes the names bound along the path to it.

```text
TermContext.fill (C : TermContext) (t : Term) :=
  match C, t with
  | TermContext.hole, a => a
  | TermContext.appLeft C b, a => Term.app (TermContext.fill C a) b
  | TermContext.appRight b C, a => Term.app b (TermContext.fill C a)
  | TermContext.piDomain C B, a => Term.pi (TermContext.fill C a) B
  | TermContext.piBody x A C, a => Term.all x A (TermContext.fill C a)
  | TermContext.lamDomain C b, a => Term.lam (TermContext.fill C a) b
  | TermContext.lamBody x A C, a => Term.lambda x A (TermContext.fill C a)
  | TermContext.letType C v b, a => Term.letE (TermContext.fill C a) v b
  | TermContext.letValue A C b, a => Term.letE A (TermContext.fill C a) b
  | TermContext.letBody x A v C, a => Term.lets x A v (TermContext.fill C a)
```

### TermContext.binders

The binder telescope of C lists the variables and definitions in scope at its hole.

```text
TermContext.binders (C : TermContext) :=
  match C with
  | TermContext.hole => []
  | TermContext.appLeft C a => TermContext.binders C
  | TermContext.appRight a C => TermContext.binders C
  | TermContext.piDomain C a => TermContext.binders C
  | TermContext.lamDomain C a => TermContext.binders C
  | TermContext.letType C a a_1 => TermContext.binders C
  | TermContext.letValue a C a_1 => TermContext.binders C
  | TermContext.piBody x A C =>
    [{ name := x, type := A, value := none, equationFor := none }] ++
      TermContext.binders C
  | TermContext.lamBody x A C =>
    [{ name := x, type := A, value := none, equationFor := none }] ++
      TermContext.binders C
  | TermContext.letBody x A v C =>
    [{ name := x, type := A, value := some v, equationFor := none }] ++
      TermContext.binders C
```

## Builtin names and applications

### Builtin

Fixed identifiers here belong to the model's signature, not Lean's environment.

```text
Builtin : Type
-- Sequence a claim and its continuation.
note : Builtin
-- Apply a reduction of the goal.
suffices : Builtin
-- Eliminate an existential proof into the goal.
choose : Builtin
-- Introduce an existential witness.
take : Builtin
-- The host existential quantifier.
exists : Builtin
-- Host negation.
not : Builtin
-- The empty proposition.
false : Builtin
-- Host equality.
eq : Builtin
-- Reflexivity of host equality.
refl : Builtin
```

### Builtin.name

Only distinctness matters for these fixed identifiers. Identifier 4 is unused.

```text
Builtin.name (x : Builtin) :=
  match x with
  | Builtin.note => 0
  | Builtin.suffices => 1
  | Builtin.choose => 2
  | Builtin.take => 3
  | Builtin.exists => 5
  | Builtin.not => 6
  | Builtin.false => 7
  | Builtin.eq => 8
  | Builtin.refl => 9
```

### Builtin.term

Use a builtin constant at the given universe instance.

```text
Builtin.term (b : Builtin) (us : List Level) :=
  Term.const (Builtin.name b) us
```

### Builtin.existsTerm

Build Exists A P at the universe level of A.

```text
Builtin.existsTerm (u : Level) (A : Term) (P : Term) :=
  Term.apps (Builtin.term Builtin.exists [u]) [A, P]
```

### Builtin.eqTerm

Build Eq A a b at the universe level of A.

```text
Builtin.eqTerm (u : Level) (A : Term) (a : Term) (b : Term) :=
  Term.apps (Builtin.term Builtin.eq [u]) [A, a, b]
```

### Builtin.notTerm

Build the host term Not G.

```text
Builtin.notTerm (G : Term) :=
  Term.app (Builtin.term Builtin.not) G
```

## Realizations in FullHost

### Realization

The identities required of a realization are supplied as sets of units and fixed constants (the three axioms and the rule constants).

```text
Realization (typing : Signature → Nat → Telescope → Term → Term → Prop) (equal : Signature → Nat
    → Telescope → Term → Term → Prop) (S : Signature) (E : Signature) (U : Nat) (units : List
    Name) (fixed : List Name) (σ : Name → List Level → Term)
closed : ∀ (d : Declaration), d ∈ S → ∀ (us : List Level), List.length us = d.universeParams →
    (∀ (l : Level), l ∈ us → Level.wf U l) → Term.locallyClosedAt 0 (σ d.name us) ∧ (∀ (x :
    Name), ¬(x free in σ d.name us))
typed : ∀ (d : Declaration), d ∈ S → ∀ (us : List Level), List.length us = d.universeParams → (∀
    (l : Level), l ∈ us → Level.wf U l) → E; U; [] ⊢ σ d.name us : Term.realize σ
    (Term.instantiateLevels us d.type)
transparent : ∀ (d : Declaration), d ∈ S → ∀ (a : Term), ∀ (us : List Level), List.length us =
    d.universeParams → (∀ (l : Level), l ∈ us → Level.wf U l) → d.value = some a → E; U; [] ⊢ σ
    d.name us ≡ Term.realize σ (Term.instantiateLevels us a)
identity : ∀ (d : Declaration), d ∈ S → ∀ (us : List Level), List.length us = d.universeParams →
    (∀ (l : Level), l ∈ us → Level.wf U l) → d.unit ∈ units ∨ d.name ∈ fixed → σ d.name us =
    d.name.⟨us⟩
-- Equal instances of the same source declaration have equal images in the target. In Lean this
-- includes instances at pointwise equivalent universe levels.
congruent : ∀ (d : Declaration), d ∈ S → ∀ (us : List Level), ∀ (vs : List Level), List.length
    us = d.universeParams → List.length vs = d.universeParams → (∀ (l : Level), l ∈ us →
    Level.wf U l) → (∀ (l : Level), l ∈ vs → Level.wf U l) → (S; U; [] ⊢ d.name.⟨us⟩ ≡
    d.name.⟨vs⟩) → E; U; [] ⊢ σ d.name us ≡ σ d.name vs
```

### RealizedTelescope

Interpret every type and definiens in Γ through the realization σ.

```text
RealizedTelescope (σ : Name → List Level → Term) (Γ : Telescope) :=
  List.map
    (fun e =>
      { name := e.name, type := Term.realize σ e.type,
        value := Option.map (Term.realize σ) e.value, equationFor := e.equationFor })
    Γ
```

### Term.realize

Interpretation of constants leaves local binding syntax intact.

```text
Term.realize (σ : Name → List Level → Term) (t : Term) :=
  match t with
  | Term.const c us => σ c us
  | Term.app f a => Term.app (Term.realize σ f) (Term.realize σ a)
  | Term.pi A B => Term.pi (Term.realize σ A) (Term.realize σ B)
  | Term.lam A b => Term.lam (Term.realize σ A) (Term.realize σ b)
  | Term.letE A a b => Term.letE (Term.realize σ A) (Term.realize σ a) (Term.realize σ b)
  | t => t
```
