# Appendix D Auxiliary definitions

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The sections of `definitions.md` come from the private metatheory at commit 59b079d45,
with `Entry.unmark` and `Telescope.equation` reprinted after the correction to equation marks.
They appear verbatim except for the title and links. Appendix C prints the realizations beside
FullHost. The last section is not yet mechanized and is written by hand.*

A record requires every listed field. A field written with := is fixed by its defining equality. In a defining equation, braces bind parameters inferred from the explicit arguments. Plain Σ; U; Γ ⊢ a : A and Σ; U; Γ ⊢ a ≡ b denote typing and conversion of the judgment relation in scope (the ambient checker or the `typing` parameter); `H ⟦…⟧` explicitly qualifies the verifier `H` in `Host.IsProp` and `Host.IsType`. U counts the item’s universe parameters. Γ, Δ concatenates telescopes in context position; `⧺` concatenates lists. |xs| is the length of xs, xsᵢ (or xs[i]) is its ith element from zero, nth?(xs, i) is its optional lookup, take(i, xs) and drop(i, xs) take and drop i elements, and range(n) is 0, …, n − 1. List comprehensions write `[e | x ∈ xs]` for mapping, `[x ∈ xs | P]` for filtering, `[e | x ∈ xs, P]` for filtering and mapping, `[a | some a ∈ xs]` for present options, and `(i, x) ∈ indexed(xs)` for zero-based index–element pairs; `o ?? d` returns `a` for `some a` and `d` for `none`. t[a/x] substitutes a for x; simultaneous substitution t[vs/xs] (and Δ[vs/xs]) zips xs with vs, stopping at the shorter list, and t[vs₁/xs₁, vs₂/xs₂] concatenates those pair lists in order. Entries write `⟨x : A⟩`, `⟨x : A := a⟩` and `⟨h : A [equation of x]⟩`, and `Π Δ · G` and `λ Δ · e` abstract a telescope while retaining local definitions as lets. `case … of | pat ↦ rhs` matches ordered clauses top to bottom. Each indexed family of subderivations has a bound.

## Reasons and the language

### Language

The language supplies the reader state and opened names, the raw-input test and the obligation that every stated parse tree is raw (no theorem depends on that obligation), together with finite lists of registered declarations, core results, closer theories and equations. Each registration of a single-constructor type or eliminator fixes one universe instance. A use at another instance requires its own registration.

```text
Language (J : Judgments)
reader : J.ReaderState
names : J.OpenNames
-- The language supplies the raw parse-tree test on a written input.
raw : Signature → Telescope → String → Prop
-- Every stated parse tree is also raw.
stated_raw : ∀ (Σ : Signature) (Γ : Telescope) (s : String), statedTree(Σ; names; Γ; s) → raw(Σ;
    Γ; s)
units : List SingleConstructor
eliminators : List Eliminator
core : List Name
closerTheory : Name → Option (List Name)
-- Library equations offered for each data constant.
equations : Name → List Name
```

### Language.met

Read citations and the proof with the same fact-use judgment. An assumption or result cites itself. A definition cites its normalized facts. Hence requires a used local fact.

```text
Language.met {J : Judgments} (L : Language J) (Σ : Signature) (U : Nat) (Γ : Telescope) (R :
    Reason) (e : Term) :=
  let cited := citedFact(Σ; U; Γ);
  let used := usedFact(Σ; U; Γ; e);
  (∀ h ∈ R.facts, cited binder(h) binder(h) ∧ used binder(h)) ∧ (∀ c ∈ R.citations, case c of
    | result r ↦ cited global(r) global(r) ∧ used global(r)
    | data f ↦
      isData(Σ; f) ∧ DefinitionMet(cited global(f), used, λ ref · case ref of
        | global(q) ↦ q ∈ L.equations f
        | binder(_) ↦ False)
    | definition x ↦
      isDefinition(Γ; x) ∧ DefinitionMet(cited binder(x), used, λ ref · case ref of
        | binder(h) ↦ equation(Γ; x; h)
        | global(_) ↦ False)) ∧ (R.word = hence → ∃ (h : Name), used binder(h))
```

### Credit.DefinitionMet

A definition cites any one of the facts in its normal form. If that set is empty, the proof must use an equation belonging to this definition.

```text
Credit.DefinitionMet (cited : Credit.Reference → Prop) (used : Credit.Reference → Prop)
    (equation : Credit.Reference → Prop) :=
  (∃ (ref : Credit.Reference), cited ref ∧ used ref) ∨ (∃ (ref : Credit.Reference), equation ref
      ∧ used ref)
```

### Judgments.citedFact

A citation names a local in Γ or a global declaration. A global name carries no universe arguments, so read its closed term at the declaration's own parameters.

```text
Judgments.citedFact (J : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (ref :
    Credit.Reference) (ref_1 : Credit.Reference) :=
  case ref, ref_1 of
    | binder(x), ref ↦ usedFact(Σ; U; Γ; x, ref)
    | global(c), ref ↦ ∃ (d : Declaration), declaration(Σ, c) = some d ∧ usedFact(Σ;
        d.universeParams; []; c.⟨[param(i) | i ∈ range(d.universeParams)]⟩, ref)
```

### Judgments.usedFact

The facts used by a term are the fact references credited by the occurrence judgment.

```text
Judgments.usedFact (J : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (e : Term) (ref :
    Credit.Reference) :=
  (Fact(J.typing; Σ; U; Γ; ref)) ∧
  (credited(ref, uses(Σ; U; Γ; e)))
```

### Language.isFact

A fact is an undefined local entry of propositional type.

```text
Language.isFact (J : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (x : Name) :=
  Fact(J.typing; Σ; U; Γ; binder(x))
```

### Language.isResult

A result is a signature declaration whose type is a proposition.

```text
Language.isResult (J : Judgments) (Σ : Signature) (c : Name) :=
  Fact(J.typing; Σ; 0; []; global(c))
```

### Language.isData

A data constant has a declaration whose type Arta classifies as data.

```text
Language.isData (J : Judgments) (Σ : Signature) (c : Name) :=
  ∃ d ∈ Σ, d.name = c ∧ d.type is data in Σ; d.universeParams; []
```

### Language.isDefinition

A local definition is an entry with a definiens.

```text
Language.isDefinition (Γ : Telescope) (x : Name) :=
  ∃ e ∈ Γ, e.name = x ∧ e.value ≠ none
```

### Language.base

Σ₀ is the closure of all data constants and the declared core.

```text
Language.base {J : Judgments} (L : Language J) (Σ : Signature) (c : Name) :=
  Closure(Σ, λ c · c ∈ L.core ∨ (∃ d ∈ Σ, d.name = c ∧ d.type is data in Σ; d.universeParams;
      []), c)
```

## Premises of applications, tuples, closers, split and cases

### ApplicationInstance

c ā records a declared head and one value per position, including the implicit positions.

```text
ApplicationInstance (premises : Judgments) (L : Language premises) (Σ : Signature) (U : Nat) (Γ
    : Telescope) (c : Head) (as : List Argument)
headType : Term
headDeclared : HeadType(Σ; U; Γ; c; headType)
allowed : case c of
  | fact(h) ↦ isFact(Σ; U; Γ; h)
  | r.⟨_⟩ ↦ isResult(Σ; r) ∧ (∀ E ∈ L.eliminators, E.name ≠ r)
-- The spine ē contains one elaborated term at each position.
values : List Term
-- A written argument occupies each explicit slot. An empty slot takes its recorded value from
-- ē.
slots : List (Option Argument)
count : |slots| = |values|
written : [a | some a ∈ slots] = as
visibility : [s ≠ none | s ∈ slots] = callVisibility(Σ; c; |slots|)
positions : ∀ i < |values|, ∃ (A B : Term), productPrefix(headType, take(i, values)) = some (Π y
    : A · B)
```

### TupleInstance

⟨b̄⟩ requires the expected type to expose a registered single-constructor type at these parameters.

```text
TupleInstance (premises : Judgments) (L : Language premises) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (ψ : Term)
unit : SingleConstructor
registered : unit ∈ L.units
typeDeclared : Declared(Σ; U; unit.typeName; unit.levels; typeType(unit))
constructorDeclared : Declared(Σ; U; unit.constructor; unit.levels; constructorType(unit))
-- These are the parameters d̄ in the exposed type S d̄.
parameters : List Term
arity : |parameters| = |unit.parameters|
exposed : whnf[Σ; U](ψ) = unit.typeName.⟨unit.levels⟩ parameters…
```

### CloserInstance

κ[t̄] records the readings and the smallest permitted signature and telescope for the returned term.

```text
CloserInstance (premises : Judgments) (L : Language premises) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (κ : Name) (ts : List Input) (ψ : Term)
theory : List Name
declared : L.closerTheory κ = some theory
readings : List Term
readingCount : |readings| = |ts|
readTerms : ∀ i < |ts|, Σ; U; Γ ⊢ read[raw](tsᵢ, none) = readingsᵢ
-- K consists of the facts credited in the bracketed readings.
facts : List Name
factsExact : ∀ (h : Name), h ∈ facts ↔ isFact(Σ; U; Γ; h) ∧ (∃ d ∈ readings, d uses local h in
    Σ; U; Γ)
-- The bracketed results are the credited results outside Σ₀.
results : List Name
resultsExact : ∀ (r : Name), r ∈ results ↔ isResult(Σ; r) ∧ ¬(base(Σ; r)) ∧ (∃ d ∈ readings, d
    uses global r in Σ; U; Γ)
-- Γ″ is Γ restricted to K and the goal ψ.
restricted : Telescope
restricts : Restriction(Σ; U; Γ; facts, ψ, restricted)
-- C consists of the constants mentioned by ψ or an entry of Γ″.
mentioned : Name → Prop
mentionedExact : ∀ (c : Name), mentioned c ↔ c occurs as a constant in ψ ∨ (∃ e ∈ restricted,
    mentionsConst(e, c))
-- The closer checks its term in the closure of Σ₀, its theory, the bracketed results and C.
signature : Signature
-- Closure selects ambient declarations unchanged and in ambient order.
inOrder : Sublist(signature, Σ)
closes : ∀ (c : Name), SigContains(signature, c) ↔ Closure(Σ, λ c · base(Σ; c) ∨ c ∈ theory ∨ c
    ∈ results ∨ mentioned c, c)
```

### SplitInstance

Split uses the same one-constructor shape, with proposition-valued fields.

```text
SplitInstance (premises : Judgments) (L : Language premises) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (G : Term) (parts : List (SplitPart Proof))
toTupleInstance : TupleInstance(Σ; U; Γ; G)
proposition : toTupleInstance.unit.resultSort = 0
fieldProps : ∀ i < |toTupleInstance.unit.fields|, Σ; U; toTupleInstance.unit.parameters, take(i,
    toTupleInstance.unit.fields) ⊢ toTupleInstance.unit.fieldsᵢ.type : Prop
labels : |parts| = |toTupleInstance.unit.fields|
freshLabels : Nodup(names(Γ) ⧺ [p.label | p ∈ parts])
-- The ith entry binds the label hᵢ at the field type Fᵢ instantiated with earlier labels.
instantiated : Telescope
instantiatedExact : instantiated = [⟨partsᵢ.label :
    f.type[toTupleInstance.parameters/names(toTupleInstance.unit.parameters), [part.label | part
    ∈ take(i, parts)]/names(toTupleInstance.unit.fields)]⟩ | (i, f) ∈
    indexed(toTupleInstance.unit.fields)]
```

### CasesInstance

A Cases instance renames the dependent telescope and goal before substituting the targets. A field followed by a defining equality is determined by the preceding fields: for example, the read parameters determine the target telescope, and the fresh names determine the renamed goal. The arm shape determines each substituted telescope and goal pointwise.

```text
CasesInstance (premises : Judgments) (L : Language premises) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (G : Term) (xs : List Name) (vs : List Name) (E : Name) (bs : List Input) (arms :
    List (CaseArm Proof))
-- E carries the case names, binder counts and role of each argument in its original order.
declaration : Eliminator
registered : ∃ D ∈ L.eliminators, SameDeclaration(declaration, D)
declarationValid : Valid(declaration)
declarationFresh : ∀ x ∈ names(declaration.binders), x fresh for Γ
nameMatches : declaration.name = E
declared : Declared(Σ; U; E; declaration.levels; Π declaration.binders · declaration.codomain)
-- parameterRoles fixes parameters.
parameters : Telescope := [p.1 | p ∈ zip(declaration.binders, declaration.roles), p.2 =
    parameter]
-- The list b̄′ contains the readings of the written parameters b̄.
values : List Term
parameterCount : |bs| = |parameters| ∧ |values| = |bs|
parameterRead : ∀ i < |bs|, Σ; U; Γ ⊢ read[stated](bsᵢ, some parametersᵢ.type[take(i,
    values)/names(parameters)]) = valuesᵢ
-- Z̄ is the target telescope after substituting the read parameters.
-- targetsExact fixes targets.
targets : Telescope := declaration.targets[values/names(parameters)]
-- minorEntriesExact fixes minorEntries.
minorEntries : Telescope := concat([entries(declaration, minor(i)) | i ∈
    range(|declaration.caseNames|)])[values/names(parameters)]
-- motiveTypeExact fixes motiveType.
motiveType : Term := Π targets · Prop
-- Mᵢ is the type of the ith minor premise after parameter substitution.
-- minorsExact fixes minors.
minors : List Term := [e.type | e ∈ minorEntries]
-- Q, when present, is the side condition after parameter substitution.
-- sideExact fixes side.
side : Option Term := map(λ e · e.type[values/names(parameters)], head?(entries(declaration,
    side)))
-- Eᶜ abstracts in displayed order and applies E in declaration order.
-- canonicalExact fixes canonical.
canonical : Term := λ displayedBinders(declaration) · E.⟨declaration.levels⟩ ([e.name | e ∈
    declaration.binders])…
canonicalTyped : Σ; U; Γ ⊢ canonical values… : Π declaration.motiveName : motiveType · foldr(→,
    Π targets · case side of
  | none ↦ declaration.motiveName arguments(targets)…
  | some Q ↦ Q → declaration.motiveName arguments(targets)…, minors)
sideProp : ∀ (Q : Term), side = some Q → Σ; U; Γ, declaration.motiveName : motiveType, targets ⊢
    Q : Prop
motiveNotInSide : ∀ (Q : Term), side = some Q → ¬(declaration.motiveName free in Q)
targetCount : |xs| = |targets|
distinctTargets : Nodup(xs)
targetVariables : ∀ i < |xs|, ∃ e ∈ Γ, e.name = xsᵢ ∧ e.value = none ∧ e.type is data in Σ; U; Γ
    ∧ (Σ; U; Γ ⊢ e.name : targetsᵢ.type[take(i, xs)/names(targets)])
forVariables : ∀ v ∈ vs, v ∉ xs ∧ (∃ e ∈ Γ, e.name = v ∧ e.value = none ∧ e.type is data in Σ;
    U; Γ)
dependents : Telescope
dependentExact : Dependents(Γ; xs ⧺ vs; dependents)
-- Δ retains the generalized variables and the dependents of both them and the targets, in Γ’s
-- order, excluding the targets themselves.
-- deltaExact fixes delta.
delta : Telescope := [e ∈ [e ∈ Γ | e.name ∈ vs ∨ e ∈ dependents] | e.name ∉ xs]
noTargets : xs = [] → vs = [] ∧ delta = []
freshTargets : List Name
freshDelta : List Name
freshCounts : |freshTargets| = |xs| ∧ |freshDelta| = |delta|
freshAll : Nodup(names(Γ) ⧺ names(declaration.binders) ⧺ freshTargets ⧺ freshDelta)
-- Δ° is the dependent telescope at fresh target and entry names, with its equation marks
-- renamed.
-- renameDelta fixes renamedDelta.
renamedDelta : Telescope := [{e with name := freshDeltaᵢ, equationFor := map(λ x · lookup(x,
    zip(names(delta), freshDelta)) ?? x, e.equationFor)} | (i, e) ∈
    indexed(delta[freshTargets/xs, freshDelta/names(delta)])]
-- G° is the goal under the same simultaneous renaming.
-- renameGoal fixes renamedGoal.
renamedGoal : Term := G[freshTargets/xs, freshDelta/names(delta)]
-- C₀ abstracts the fresh targets in the dependent goal Π Δ° · G°.
-- motiveExact fixes motive.
motive : Term := λ [{e with name := freshTargetsᵢ} | (i, e) ∈
    indexed(targets[freshTargets/names(targets)])] · Π renamedDelta · renamedGoal
motiveTyped : Σ; U; Γ ⊢ motive : motiveType
armCount : |arms| = |declaration.caseNames| ∧ |minors| = |arms|
-- Ȳᵢ is the telescope exposed by minor premise i at its written binder names.
armBinders : List Telescope
-- τ̄ᵢ is the argument list of the motive at the end of minor premise i.
armTargets : List (List Term)
-- Δᵢ substitutes the arm targets in Δ°.
armDelta : List Telescope
-- Gᵢ substitutes the arm targets in G°.
armGoal : List Term
armDataCount : |armBinders| = |arms| ∧ |armTargets| = |arms| ∧ |armDelta| = |arms| ∧ |armGoal| =
    |arms|
armFresh : ∀ i < |arms|, Nodup(names(Γ) ⧺ names(declaration.binders) ⧺ freshTargets ⧺
    names(armBindersᵢ) ⧺ names(armDeltaᵢ))
armShapes : ∀ i < |arms|, armsᵢ.caseName = declaration.caseNamesᵢ ∧ |armsᵢ.binders| =
    declaration.binderCountsᵢ ∧ names(armBindersᵢ) = armsᵢ.binders ∧ |armTargetsᵢ| = |xs| ∧ (∀ t
    ∈ armTargetsᵢ, ¬(declaration.motiveName free in t)) ∧ Exposes(Σ; U; minorsᵢ, armBindersᵢ,
    declaration.motiveName armTargetsᵢ…) ∧ armDeltaᵢ = renamedDelta[armTargetsᵢ/freshTargets] ∧
    armGoalᵢ = renamedGoal[armTargetsᵢ/freshTargets]
-- `declaredPositions` puts values, motive, arm lambdas, targets, and the optional side proof
-- into E's declaration order.
-- originalOrder fixes declaredPositions.
declaredPositions : List BinderRole := declaration.roles
```

## Assembly and substitution

### TupleInstance.fieldsAt

Instantiate each field type with the parameters and the values of the preceding fields.

```text
TupleInstance.fieldsAt {premises : Judgments} {L : Language premises} {Σ : Signature} {U : Nat}
    {Γ : Telescope} {ψ : Term} (s : TupleInstance(Σ; U; Γ; ψ)) (es : List Term) :=
  [f.type[s.parameters/names(s.unit.parameters), take(i, es)/names(s.unit.fields)] | (i, f) ∈
      indexed(s.unit.fields)]
```

### TupleInstance.assembled

Assemble k d̄ ē by applying the constructor to its parameters and field values.

```text
TupleInstance.assembled {premises : Judgments} {L : Language premises} {Σ : Signature} {U : Nat}
    {Γ : Telescope} {ψ : Term} (s : TupleInstance(Σ; U; Γ; ψ)) (es : List Term) :=
  s.unit.constructor.⟨s.unit.levels⟩ s.parameters… es…
```

### SplitInstance.assembled

Sequence the field proofs with note, then apply the constructor to the named fields.

```text
SplitInstance.assembled {premises : Judgments} {L : Language premises} {Σ : Signature} {U : Nat}
    {Γ : Telescope} {G : Term} {parts : List (SplitPart Proof)} (s : SplitInstance(Σ; U; Γ; G,
    parts)) (es : List Term) :=
  let final := s.toTupleInstance.unit.constructor.⟨s.toTupleInstance.unit.levels⟩
      s.toTupleInstance.parameters… ([part.label | part ∈ parts])…;
  foldr(λ fieldAndProof rest · let field := fieldAndProof.1;
    let proof := fieldAndProof.2;
    let h := field.name;
    note field.type whnf[Σ; U](G) proof (λ h : field.type · rest), final, zip(s.instantiated,
        es))
```

### CasesInstance.sideGoal

Substitute the actual target variables in the type of the side obligation.

```text
CasesInstance.sideGoal {premises : Judgments} {L : Language premises} {Σ : Signature} {U : Nat}
    {Γ : Telescope} {G : Term} {xs : List Name} {vs : List Name} {E : Name} {bs : List Input}
    {arms : List (CaseArm Proof)} (c : CasesInstance(Σ; U; Γ; G, xs, vs, E, bs, arms)) (Q :
    Term) :=
  Q[xs/names(c.targets)]
```

### CasesInstance.assembled

Apply E to the parameters, motive, arm functions, targets and side proof in declaration order, then to the arguments of Δ.

```text
CasesInstance.assembled {premises : Judgments} {L : Language premises} {Σ : Signature} {U : Nat}
    {Γ : Telescope} {G : Term} {xs : List Name} {vs : List Name} {E : Name} {bs : List Input}
    {arms : List (CaseArm Proof)} (c : CasesInstance(Σ; U; Γ; G, xs, vs, E, bs, arms)) (sideTerm
    : Option Term) (es : List Term) :=
  let actual := filterMap(λ role · case role of
        | parameter ↦ none
        | motive ↦ some c.motive
        | minor(i) ↦ some (λ c.armBindersᵢ[c.motive/c.declaration.motiveName] · λ c.armDeltaᵢ ·
            esᵢ)
        | target(i) ↦ some xsᵢ
        | side ↦ sideTerm, c.declaredPositions);
  let args := foldl(λ acc role · let argsSoFar := acc.1;
      let nextParameter := acc.2.1;
      let nextOther := acc.2.2;
      case role of
        | parameter ↦ (argsSoFar ⧺ [c.values[nextParameter]], (nextParameter + 1, nextOther))
        | _ ↦ (argsSoFar ⧺ [actual[nextOther]], (nextParameter, nextOther + 1)), ([], (0, 0)),
            c.declaredPositions).1;
  E.⟨c.declaration.levels⟩ args… arguments(c.delta)…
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
noDefinitions : ∀ e ∈ parameters ⧺ fields, e.value = none
distinct : Nodup(names(parameters ⧺ fields))
```

### SingleConstructor.result

Apply the declared type constructor to its parameters.

```text
SingleConstructor.result (s : SingleConstructor) :=
  s.typeName.⟨s.levels⟩ arguments(s.parameters)…
```

### SingleConstructor.typeType

The type constructor abstracts over the parameters and returns its declared sort.

```text
SingleConstructor.typeType (s : SingleConstructor) :=
  Π s.parameters · Sort s.resultSort
```

### SingleConstructor.constructorType

The constructor abstracts over the parameters and fields and returns the applied type.

```text
SingleConstructor.constructorType (s : SingleConstructor) :=
  Π s.parameters · Π s.fields · result(s)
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
roleCount : |roles| = |binders|
motiveName : Name
targets : Telescope
caseNames : List Name
binderCounts : List Nat
caseCount : |caseNames| = |binderCounts|
codomain : Term
-- Permutation indexes for the displayed order (parameters, motive, minors, targets, side);
-- original binders retain their types and names.
displayed : List Nat
permutation : Perm(displayed, range(|binders|))
```

### Eliminator.entries

Select the binders with a given role in declaration order.

```text
Eliminator.entries (E : Eliminator) (role : BinderRole) :=
  [p.1 | p ∈ zip(E.binders, E.roles), p.2 = role]
```

### Eliminator.indices

Select the original positions of binders with a given role.

```text
Eliminator.indices (E : Eliminator) (role : BinderRole) :=
  [i ∈ range(|E.binders|) | E.rolesᵢ = role]
```

### Eliminator.Valid

The role and arity checks give the declared shape. The last three clauses are D0, D1 and D2. D0 allows parameter types to depend only on parameters among the binders. D1 excludes target and side names from motive and minor types. D2 excludes each minor name from every later binder type.

```text
Eliminator.Valid (E : Eliminator) :=
  (∀ e ∈ E.binders, locallyClosedAt(0, e.type)) ∧
  (Nodup(names(E.binders))) ∧
  (∀ e ∈ E.binders, e.value = none) ∧
  (entries(E, motive) = [⟨E.motiveName : Π E.targets · Prop⟩]) ∧
  (E.targets = concat([entries(E, target(i)) | i ∈ range(|E.targets|)])) ∧
  (E.codomain = E.motiveName arguments(E.targets)…) ∧
  (∀ (i : Nat), |entries(E, minor(i))| = (if i < |E.caseNames| then 1 else 0)) ∧
  (∀ (i : Nat), |entries(E, target(i))| = (if i < |E.targets| then 1 else 0)) ∧
  (|entries(E, side)| ≤ 1) ∧
  (E.displayed = indices(E, parameter) ⧺ indices(E, motive) ⧺ concat([indices(E, minor(i)) | i ∈
      range(|E.caseNames|)]) ⧺ concat([indices(E, target(i)) | i ∈ range(|E.targets|)]) ⧺
      indices(E, side)) ∧
  (∀ e ∈ entries(E, parameter), ∀ x ∈ names(E.binders), x free in e.type → x ∈ names(entries(E,
      parameter))) ∧
  (∀ p ∈ zip(E.binders, E.roles), p.2 = motive ∨ (∃ (i : Nat), p.2 = minor(i)) → ∀ x ∈
      names(E.targets) ⧺ names(entries(E, side)), ¬(x free in p.1.type)) ∧
  (∀ (i j : Nat), i < |E.binders| → j < |E.binders| → i < j → (∃ (k : Nat), E.rolesᵢ = minor(k))
      → ¬(E.bindersᵢ.name free in E.bindersⱼ.type))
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
  ((Π E.binders · E.codomain) = (Π D.binders · D.codomain))
```

### Eliminator.displayedBinders

Arrange the original binders in the order used to display the eliminator.

```text
Eliminator.displayedBinders (E : Eliminator) :=
  [E.bindersᵢ | i ∈ E.displayed]
```

## Restriction, dependency and exposure

### RestrictionCandidate

A candidate for Γ restricted to K and ψ retains the required entries and their dependencies.

```text
RestrictionCandidate (premises : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (K : List
    Name) (ψ : Term) (Δ : Telescope) :=
  (Sublist(Δ, Γ)) ∧
  (∀ e ∈ Γ, e.value ≠ none ∨ ¬(Σ; U; Γ ⊢ e.type : Prop) ∨ e.name ∈ K ∨ e.name free in ψ → e ∈ Δ)
      ∧
  (∀ e ∈ Δ, ∀ d ∈ Γ, mentions(e, d.name) → d ∈ Δ)
```

### Restriction

Γ restricted to K and ψ is the least candidate in the subsequence order.

```text
Restriction (premises : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (K : List Name) (ψ
    : Term) (Δ : Telescope) :=
  (RestrictionCandidate(Σ; U; Γ; K, ψ, Δ)) ∧
  (∀ (Δ' : Telescope), RestrictionCandidate(Σ; U; Γ; K, ψ, Δ') → Sublist(Δ, Δ'))
```

### Dependents

Least forward dependent set, before removing the targets.

```text
Dependents (Γ : Telescope) (xs : List Name) (Δ : Telescope) :=
  (Sublist(Δ, Γ)) ∧
  (∀ e ∈ Γ, (∃ x ∈ xs, mentions(e, x)) → e ∈ Δ) ∧
  (∀ e ∈ Γ, (∃ d ∈ Δ, mentions(e, d.name)) → e ∈ Δ) ∧
  (∀ (Δ' : List Entry), Sublist(Δ', Γ) → (∀ e ∈ Γ, (∃ x ∈ xs, mentions(e, x)) → e ∈ Δ') → (∀ e ∈
      Γ, (∃ d ∈ Δ', mentions(e, d.name)) → e ∈ Δ') → Sublist(Δ, Δ'))
```

### Closure

A dependency closure includes entire declaration units.

```text
Closure (Σ : Signature) (seeds : Name → Prop) : Name → Prop
-- Every seed belongs to its closure.
seed : ∀ (c : Name), seeds c → Closure(Σ, seeds, c)
-- Include the constants in the type of an included declaration.
type : ∀ (c : Name) (d : Declaration) (k : Name), Closure(Σ, seeds, c) → d ∈ Σ → d.name = c → k
    occurs as a constant in d.type → Closure(Σ, seeds, k)
-- Include the constants in its transparent body.
value : ∀ (c : Name) (d : Declaration) (a : Term) (k : Name), Closure(Σ, seeds, c) → d ∈ Σ →
    d.name = c → value(d) = some a → k occurs as a constant in a → Closure(Σ, seeds, k)
-- Include every declaration in the same unit.
unit : ∀ (c : Name) (d d' : Declaration), Closure(Σ, seeds, c) → d ∈ Σ → d.name = c → d' ∈ Σ →
    d'.unit = d.unit → Closure(Σ, seeds, d'.name)
```

### Exposes

Expose each binder by weak-head reduction and open it with its arm name. After the last binder, normalize the body once more before comparing it with the motive application.

```text
Exposes (premises : Judgments) (Σ : Signature) (U : Nat) : Term → Telescope → Term → Prop
-- With no binders left to expose, the weak-head form is T'.
done : ∀ (T T' : Term), whnf[Σ; U](T) = T' → Exposes(Σ; U; T, [], T')
-- Expose a product, open its body at x and continue through Δ.
bind : ∀ (T A B : Term) (x : Name) (Δ : Telescope) (T' : Term), whnf[Σ; U](T) = (Π y : A · B) →
    Exposes(Σ; U; B[x/y], Δ, T') → Exposes(Σ; U; T, ⟨x : A⟩ :: Δ, T')
```

### HeadType

The type of an application head comes from its instantiated declaration or its local entry.

```text
HeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ (c : Name) (us : List Level), head = c.⟨us⟩ ∧ Declared(Σ; U; c; us; T)) ∨ (∃ e ∈ Γ, head =
      e.name ∧ T = e.type)
```

### GenerationHeadType

An eligible head for X2(c) is a constant at the universe instance used or a local entry without a definition (a variable or a fact).

```text
GenerationHeadType (Σ : Signature) (U : Nat) (Γ : Telescope) (head : Term) (T : Term) :=
  (∃ (c : Name) (us : List Level), head = c.⟨us⟩ ∧ Declared(Σ; U; c; us; T)) ∨ (∃ e ∈ Γ, head =
      e.name ∧ T = e.type ∧ e.value = none)
```

### HasBinders

The declared type has at least n syntactic binders, before any arguments are substituted. The remaining body need not be a proposition or a product.

```text
HasBinders : Nat → Term → Prop
-- Every type has at least zero leading binders.
zero : ∀ (T : Term), HasBinders(0, T)
-- A product adds one binder to those in its codomain.
succ : ∀ (n : Nat) (B A : Term), HasBinders(n, B) → HasBinders(n + 1, Π y : A · B)
```

### productPrefix

Consume only actual leading products; used by generation X2(c).

```text
productPrefix (t : Term) (xs : List Term) :=
  case t, xs of
    | T, [] ↦ some T
    | Π y : _ · B, a :: as ↦ productPrefix(B[a/y], as)
    | _, _ :: _ ↦ none
```

### Head.term

Interpret a local head as a free variable and a result as a signature constant.

```text
Head.term (x : Head) :=
  case x of
    | fact(h) ↦ h
    | r.⟨us⟩ ↦ r.⟨us⟩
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
  case e.value of
    | none ↦ {e with equationFor := none}
    | some _ ↦ e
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
  [e.name | e ∈ Γ]
```

### Telescope.fresh

A name is fresh for Γ when no entry in Γ binds it.

```text
Telescope.fresh (Γ : Telescope) (x : Name) :=
  x ∉ names(Γ)
```

### Telescope.bind

Extend Γ with the assumption x : A.

```text
Telescope.bind (Γ : Telescope) (x : Name) (A : Term) :=
  Γ ⧺ [⟨x : A⟩]
```

### Telescope.define

Extend Γ with the local definition x : A := a.

```text
Telescope.define (Γ : Telescope) (x : Name) (A : Term) (a : Term) :=
  Γ ⧺ [⟨x : A := a⟩]
```

### Telescope.unfoldDefinitions

Substitute local definitions from newest to oldest. A value can refer to earlier entries, so this also expands chains of aliases.

```text
Telescope.unfoldDefinitions (Δ : Telescope) (t : Term) :=
  case Δ, t of
    | [], t ↦ t
    | e :: rest, t ↦
      let t' := unfoldDefinitions(rest, t);
      case e.value of
        | some v ↦ t'[v/e.name]
        | none ↦ t'
```

### Telescope.mark

Extend Γ with a fact h : A marked as the equation of x.

```text
Telescope.mark (Γ : Telescope) (h : Name) (x : Name) (A : Term) :=
  Γ ⧺ [⟨h : A [equation of x]⟩]
```

### Telescope.equation

Marks survive subsequences and substitution. On assumptions they do not affect typing or equality.

```text
Telescope.equation (Γ : Telescope) (x : Name) (h : Name) :=
  ∃ e ∈ Γ, e.name = h ∧ e.equationFor = some x
```

### Telescope.mentions

An entry mentions x when x occurs in its type or definiens.

```text
Telescope.mentions (e : Entry) (x : Name) :=
  x free in e.type ∨ (∃ (a : Term), e.value = some a ∧ x free in a)
```

### Telescope.mentionsConst

An entry mentions c when c occurs in its type or definiens.

```text
Telescope.mentionsConst (e : Entry) (c : Name) :=
  c occurs as a constant in e.type ∨ (∃ (a : Term), e.value = some a ∧ c occurs as a constant in
      a)
```

### Telescope.pi

Form Π Δ · G, retaining local definitions as lets.

```text
Telescope.pi (Δ : Telescope) (t : Term) :=
  case Δ, t of
    | [], G ↦ G
    | e :: Δ, G ↦
      case e.value of
        | none ↦ Π e.name : e.type · Π Δ · G
        | some a ↦ let e.name : e.type := a in Π Δ · G
```

### Telescope.lambda

Form λ Δ · e, retaining local definitions as lets.

```text
Telescope.lambda (Δ : Telescope) (t : Term) :=
  case Δ, t of
    | [], e ↦ e
    | d :: Δ, e ↦
      case d.value of
        | none ↦ λ d.name : d.type · λ Δ · e
        | some a ↦ let d.name : d.type := a in λ Δ · e
```

### Telescope.arguments

The arguments ⟨Δ⟩ are the free names of entries without a definiens.

```text
Telescope.arguments (Δ : Telescope) :=
  [e.name | e ∈ Δ, e.value = none]
```

### Telescope.subst

Substitute a for x in the types and definientia throughout Γ.

```text
Telescope.subst (x : Name) (a : Term) (Γ : Telescope) :=
  [{e with type := e.type[a/x], value := map(λ t · t[a/x], e.value)} | e ∈ Γ]
```

### Telescope.substMany

Substitute simultaneously in every type and definiens of Δ.

```text
Telescope.substMany (σ : List (Name × Term)) (Δ : Telescope) :=
  [{e with type := e.type[σ], value := map(λ t · t[σ], e.value)} | e ∈ Δ]
```

### RecursorEquation

One constructor equation of a recursor. Its right-hand side abstracts over the recursor's parameters, motives, minor premises and the constructor's fields.

```text
RecursorEquation
constructorName : Name
fields : Nat
rhs : Term
```

### RecursorInfo

The major premise follows the parameters, motives, minor premises and indices. An empty equation list belongs to an eliminator of an empty inductive.

```text
RecursorInfo
inductiveName : Name
parameters : Nat
motives : Nat
minors : Nat
indices : Nat
equations : List RecursorEquation
kLike : Bool
```

### RecursorInfo.rulePrefixSize

These leading recursor arguments are passed to its constructor equation.

```text
RecursorInfo.rulePrefixSize (info : RecursorInfo) :=
  info.parameters + info.motives + info.minors
```

### RecursorInfo.majorIndex

The indices precede the major premise in the recursor's telescope.

```text
RecursorInfo.majorIndex (info : RecursorInfo) :=
  rulePrefixSize(info) + info.indices
```

### DeclarationBody

The equations available at a constant head. Theorems and other opaque constants expose only their statements. A named projection takes its structure after its parameters.

```text
DeclarationBody : Type
-- An axiom, theorem, or sealed constant exposes its type alone.
opaqueHead : DeclarationBody
-- A transparent constant unfolds to its body at the supplied universe levels.
definition : Term → DeclarationBody
-- An eliminator reduces by its registered constructor equations.
recursor : RecursorInfo → DeclarationBody
-- A named projection selects a field of the specified constructor.
projection : Name → Nat → Nat → DeclarationBody
```

### Declaration

A declaration carries the visibility of the binders of its declared signature, including those exposed through transparent signature values with the parameters left abstract. A later binder exposed by instantiation is explicit.

```text
Declaration
name : Name
universeParams : Nat
type : Term
body : DeclarationBody
unit : Name
explicitBinders : List Bool
```

### Declaration.value

Only a transparent definition supplies a body for δ.

```text
Declaration.value (d : Declaration) :=
  case d.body of
    | definition(a) ↦ some a
    | _ ↦ none
```

### Signature

A signature Σ lists global declarations in dependency order.

```text
Signature :=
  List Declaration
```

### Signature.declaration

Look up a constant in declaration order. Well-formed signatures have fresh names.

```text
Signature.declaration (Σ : Signature) (c : Name) :=
  find?(λ d · d.name = c, Σ)
```

### Signature.declaredVisibility

A variable head has no declared implicit positions.

```text
Signature.declaredVisibility (Σ : Signature) (t : Term) :=
  case t of
    | c.⟨_⟩ ↦ map(λ d · d.explicitBinders, declaration(Σ, c)) ?? []
    | _ ↦ []
```

### Signature.explicitAt

A position past the declared telescope is explicit.

```text
Signature.explicitAt (Σ : Signature) (head : Term) (index : Nat) :=
  nth?(declaredVisibility(Σ, head), index) ?? true
```

### Signature.callVisibility

An application fills the declared positions. Positions exposed beyond the declaration by instantiation are explicit.

```text
Signature.callVisibility (Σ : Signature) (head : Term) (arity : Nat) :=
  let declared := declaredVisibility(Σ, head);
  declared ⧺ replicate(arity - |declared|, true)
```

### Declared

The constant c has type A at a universe instance us of the declared arity whose levels are in scope in U.

```text
Declared (Σ : Signature) (U : Nat) (c : Name) (us : List Level) (A : Term) :=
  ∃ d ∈ Σ, d.name = c ∧ d.universeParams = |us| ∧ (∀ l ∈ us, levelWF(U, l)) ∧
      instantiateLevels(us, d.type) = A
```

### SigContains

The signature Σ contains a declaration for c.

```text
SigContains (Σ : Signature) (c : Name) :=
  ∃ d ∈ Σ, d.name = c
```

### ClosedIn

A subsequence is closed when it contains exactly its dependency closure in the ambient signature.

```text
ClosedIn (ambient : Signature) (subset : Signature) :=
  ∀ (c : Name), Closure(ambient, SigContains(subset), c) ↔ SigContains(subset, c)
```

### SigClosed

A signature is closed under its own declaration dependencies.

```text
SigClosed (Σ : Signature) :=
  ClosedIn(Σ, Σ)
```

### WellFormed

A well-formed telescope Γ extends the empty telescope with typed, fresh entries.

```text
WellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop) (Σ : Signature) (U : Nat)
    : Telescope → Prop
-- The empty telescope is well formed.
nil : WFtel(Σ; U; [])
-- Extend Γ by a fresh assumption of a well-sorted type, carrying any equation mark.
bind : ∀ (Γ : Telescope) (x : Name) (A : Term) (u : Level) (equationMark : Option Name),
    WFtel(Σ; U; Γ) → x fresh for Γ → (Σ; U; Γ ⊢ A : Sort u) → WFtel(Σ; U; Γ, ⟨x : A, eq :=
    equationMark⟩)
-- Extend Γ by a fresh definition with a typed value.
define : ∀ (Γ : Telescope) (x : Name) (a A : Term), WFtel(Σ; U; Γ) → x fresh for Γ → (Σ; U; Γ ⊢
    a : A) → WFtel(Σ; U; Γ, x : A := a)
```

### SigWellFormed

A well-formed signature Σ extends the empty signature with fresh, typed declarations.

```text
SigWellFormed (typing : Signature → Nat → Telescope → Term → Term → Prop) : Signature → Prop
-- The empty signature is well formed.
nil : WFsig([])
-- Declare a fresh opaque constant of a type sorted under its own universe parameters.
opaque : ∀ (Σ : Signature) (u : Level) (d : Declaration), WFsig(Σ) → ¬(SigContains(Σ, d.name)) →
    (Σ; d.universeParams; [] ⊢ d.type : Sort u) → value(d) = none → WFsig(Σ ⧺ [d])
-- Declare a fresh transparent constant whose body is typed under its own universe parameters.
transparent : ∀ (Σ : Signature) (c : Name) (parameterCount : Nat) (a A : Term) (unit : Name)
    (visibility : List Bool), WFsig(Σ) → ¬(SigContains(Σ, c)) → (Σ; parameterCount; [] ⊢ a : A)
    → WFsig(Σ ⧺ [⟨name := c, params := parameterCount, type := A, body := definition(a), unit :=
    unit, explicit := visibility⟩])
```

### Host.WF

WF Σ U Γ means that Γ is a well-formed telescope for an item with U universe parameters in Σ.

```text
Host.WF (H : Host) :=
  WellFormed(H.typing)
```

### Host.SWF

SWF Σ means that Σ is a well-formed signature.

```text
Host.SWF (H : Host) :=
  SigWellFormed(H.typing)
```

### Host.IsProp

A is a proposition in Γ when the host assigns it Prop.

```text
Host.IsProp (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  H ⟦Σ; U; Γ ⊢ A : Prop⟧
```

### Host.IsType

A is a type in Γ when the host assigns it some sort.

```text
Host.IsType (H : Host) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  ∃ (u : Level), H ⟦Σ; U; Γ ⊢ A : Sort u⟧
```

### Classification

A source type is propositional, is data at a known sort, or has no classification.

```text
Classification : Type
-- The type has sort Prop.
proposition : Classification
-- The type is data at the given universe level.
data : Level → Classification
-- The checker has established neither role.
neither : Classification
```

### Uses

The local binders and signature constants credited by one reading of a term.

```text
Uses
locals : Name → Prop
globals : Name → Prop
```

### Judgments.IsData

A data premise carries the level returned by the source classifier.

```text
Judgments.IsData (J : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) :=
  ∃ (u : Level), classify(Σ; U; Γ; A) = data(u)
```

### Judgments.RootContext

A root assumption marked as the equation of x must refer to a preceding local definition of x. The equality and its type are checked in the prefix where the marked assumption was admitted.

```text
Judgments.RootContext (J : Judgments) (Σ : Signature) (U : Nat) (Γ : Telescope) :=
  (WFtel(Σ; U; Γ)) ∧
  (∀ (earlier : Telescope) (entry : Entry) (tail : Telescope) (x : Name), Γ = earlier ⧺ entry ::
      tail → entry.equationFor = some x → entry.value = none ∧ (∃ original ∈ earlier,
      original.name = x ∧ (∃ (body : Term) (u : Level), original.value = some body ∧ (Σ; U;
      earlier ⊢ original.type : Sort u) ∧ (Σ; U; earlier ⊢ entry.type ≡ Eq.⟨u⟩ original.type x
      body))))
```

## Live uses in a reading

### Credit.Reference

Local and global names occupy distinct namespaces in a reading.

```text
Credit.Reference : Type
-- A reference to a telescope entry.
binder : Name → Credit.Reference
-- A reference to a signature declaration.
global : Name → Credit.Reference
```

### Credit.Reference.credited

Select the corresponding component of the checker's use judgment.

```text
Credit.Reference.credited (ref : Credit.Reference) (used : Uses) :=
  case ref of
    | binder(x) ↦ x ∈ used.locals
    | global(c) ↦ c ∈ used.globals
```

### Credit.GlobalFact

A global fact's declared type is propositional at its own universe parameters.

```text
Credit.GlobalFact (typing : TermRelation) (Σ : Signature) (d : Declaration) :=
  Σ; d.universeParams; [] ⊢ d.type : Prop
```

### Credit.Fact

The role belongs to the referenced declaration. A local definition has its own citation form even if its type is a proposition.

```text
Credit.Fact (typing : TermRelation) (Σ : Signature) (U : Nat) (Γ : Telescope) (ref :
    Credit.Reference) :=
  case ref of
    | binder(x) ↦ ∃ e ∈ Γ, e.name = x ∧ e.value = none ∧ (Σ; U; Γ ⊢ e.type : Prop)
    | global(c) ↦ ∃ d ∈ Σ, d.name = c ∧ GlobalFact(typing; Σ; d)
```

### Term.spine

The head and arguments of a left-associated application, in call order.

```text
Term.spine (term : Term) :=
  spine.go(term, [])
```

### Term.spine.go

Collect the arguments already crossed while walking toward the head.

```text
Term.spine.go (t : Term) (xs : List Term) :=
  case t, xs of
    | f a, args ↦ spine.go(f, a :: args)
    | head, args ↦ (head, args)
```

### Credit.Expose

Weak-head exposure uses the item's signature and universe parameters.

```text
Credit.Expose :=
  Signature → Nat → Term → Term
```

### Credit.exposeType

A type inferred in Γ can itself be an alias for a sort or a product.

```text
Credit.exposeType (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ : Telescope) (T : Term) :=
  whnf[Σ; U](unfoldDefinitions(Γ, T))
```

### Credit.RecursorResult

Ordinary ι substitutes the constructor fields. For K, the registered nullary constructor must have the major premise's type at the same indices.

```text
Credit.RecursorResult (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat)
    (Γ : Telescope) (elim : RecursorInfo) (us : List Level) (args : List Term) (major : Term)
    (rhs : Term) :=
  ∃ rule ∈ elim.equations, ∃ (fields : List Term), ((∃ (vs : List Level) (ctorArgs : List Term),
      spine(major) = (rule.constructorName.⟨vs⟩, ctorArgs) ∧ |ctorArgs| = elim.parameters +
      rule.fields ∧ fields = drop(elim.parameters, ctorArgs)) ∨ elim.kLike = true ∧
      elim.equations = [rule] ∧ rule.fields = 0 ∧ fields = [] ∧ (∃ (T : Term) (vs : List Level)
      (typeArgs : List Term), (Σ; U; Γ ⊢ major : T) ∧ spine(exposeType(whnf; Σ; U; Γ; T)) =
      (elim.inductiveName.⟨vs⟩, typeArgs) ∧ (Σ; U; Γ ⊢ rule.constructorName.⟨vs⟩
      (take(elim.parameters, typeArgs))… : T))) ∧ rhs = instantiateLevels(us, rule.rhs)
      (take(rulePrefixSize(elim), args))… fields…
```

### Credit.Step

One head reduction for credit. A global fact is opaque, including a transparent definition at a propositional type. A recursor or projection may inspect its major premise.

```text
Credit.Step (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (t : Term) (t_1 : Term) :=
  case t, t_1 of
    | c.⟨us⟩, rhs ↦ ∃ (d : Declaration) (body : Term), declaration(Σ, c) = some d ∧ value(d) =
        some body ∧ ¬(GlobalFact(typing; Σ; d)) ∧ |us| = d.universeParams ∧ (∀ l ∈ us,
        levelWF(U, l)) ∧ rhs = instantiateLevels(us, body)
    | let y : _ := value in body, rhs ↦ rhs = body[value/y]
    | f a, rhs ↦
      (∃ (f' : Term), Step(typing, whnf; Σ; U; Γ; f, f') ∧ rhs = f' a) ∨ (case f of
        | λ y : _ · b ↦ rhs = b[a/y]
        | _ ↦
          case spine(f) of
            | (c.⟨us⟩, args) ↦
              case declaration(Σ, c) of
                | some d ↦
                  |us| = d.universeParams ∧ (∀ l ∈ us, levelWF(U, l)) ∧ (case d.body of
                    | recursor(elim) ↦ |args| = majorIndex(elim) ∧ ((∃ (a' : Term), Step(typing,
                        whnf; Σ; U; Γ; a, a') ∧ rhs = f a') ∨ RecursorResult(typing, whnf; Σ; U;
                        Γ; elim, us, args, a, rhs))
                    | projection(ctor, params, field) ↦ |args| = params ∧ ((∃ (a' : Term),
                        Step(typing, whnf; Σ; U; Γ; a, a') ∧ rhs = f a') ∨ (∃ (vs : List Level)
                        (ctorArgs : List Term), spine(a) = (ctor.⟨vs⟩, ctorArgs) ∧
                        nth?(ctorArgs, params + field) = some rhs))
                    | _ ↦ False)
                | none ↦ False
            | _ ↦ False)
    | _, _ ↦ False
```

### Credit.Former

A type or predicate former ends in a sort after exposure. Opening a product with a fresh name keeps the declared parameters abstract.

```text
Credit.Former (whnf : Credit.Expose) (Σ : Signature) (U : Nat) : Telescope → Term → Prop
-- A sort is a former.
sort : ∀ (Γ : Telescope) (A : Term) (u : Level), exposeType(whnf; Σ; U; Γ; A) = Sort u →
    Credit.Former(whnf; Σ; U; Γ; A)
-- A function into a former is a former.
pi : ∀ (Γ : Telescope) (A D B : Term) (x : Name), exposeType(whnf; Σ; U; Γ; A) = (Π y : D · B) →
    x fresh for Γ → ¬(x free in B) → Credit.Former(whnf; Σ; U; Γ, x : D; B[x/y]) →
    Credit.Former(whnf; Σ; U; Γ; A)
```

### Credit.Live

A subterm is live only if it has a type and no type assigned to it forms types or predicates.

```text
Credit.Live (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (e : Term) :=
  (∃ (T : Term), Σ; U; Γ ⊢ e : T) ∧
  (¬(∃ (T : Term), (Σ; U; Γ ⊢ e : T) ∧ Credit.Former(whnf; Σ; U; Γ; T)))
```

### Credit.Normal

A normal head can be inspected only at a live site.

```text
Credit.Normal (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (e : Term) :=
  (Live(typing, whnf; Σ; U; Γ; e)) ∧
  (¬(∃ (next : Term), Step(typing, whnf; Σ; U; Γ; e, next)))
```

### Credit.argumentDomain

The domain at this call site comes from the constant's declared type. Substitute each preceding argument before exposing the next product.

```text
Credit.argumentDomain (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ : Telescope) (t :
    Term) (xs : List Term) :=
  case exposeType(whnf; Σ; U; Γ; t) of
    | Π y : D · B ↦
      case xs of
        | [] ↦ some D
        | a :: rest ↦ argumentDomain(whnf; Σ; U; Γ; B[a/y], rest)
    | _ ↦ none
```

### Credit.Argument

No reference is credited in a goal, motive, or argument past a stuck empty elimination. An inferred slot can credit data. Only declarations supply visibility.

```text
Credit.Argument (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (f : Term) (ref : Credit.Reference) :=
  let head := spine(f).1;
  let args := spine(f).2;
  (Fact(typing; Σ; U; Γ; ref) → explicitAt(Σ, head, |args|) = true) ∧ (case head of
    | c.⟨us⟩ ↦ ∃ (d : Declaration) (D : Term), declaration(Σ, c) = some d ∧ |us| =
        d.universeParams ∧ (∀ l ∈ us, levelWF(U, l)) ∧ argumentDomain(whnf; Σ; U; Γ;
        instantiateLevels(us, d.type), args) = some D ∧ ¬(Credit.Former(whnf; Σ; U; Γ; D)) ∧ (∀
        (elim : RecursorInfo), d.body = recursor(elim) → elim.equations = [] → |args| ≤
        majorIndex(elim))
    | _ ↦ True)
```

### Credit.Path

A use is a live occurrence in credit normal form. Normalize at each visited head and follow only permitted argument positions. There is no use in a sort or in a binder's type. Under a lambda, open the body with a fresh local.

```text
Credit.Path (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) : Telescope
    → Term → Credit.Reference → Prop
-- A live redex has the uses of its reduct.
reduce : ∀ (Γ : Telescope) (e next : Term) (ref : Credit.Reference), Live(typing, whnf; Σ; U; Γ;
    e) → Step(typing, whnf; Σ; U; Γ; e, next) → Credit.Path(typing, whnf; Σ; U; Γ; next; ref) →
    Credit.Path(typing, whnf; Σ; U; Γ; e; ref)
-- A live local leaf credits its binder.
binder : ∀ (Γ : Telescope) (x : Name), Credit.Normal(typing, whnf; Σ; U; Γ; x) → x ∈ names(Γ) →
    Credit.Path(typing, whnf; Σ; U; Γ; x; binder(x))
-- A live constant leaf credits its declaration.
global : ∀ (Γ : Telescope) (c : Name) (us : List Level), Credit.Normal(typing, whnf; Σ; U; Γ;
    c.⟨us⟩) → declaration(Σ, c) ≠ none → Credit.Path(typing, whnf; Σ; U; Γ; c.⟨us⟩; global(c))
-- A neutral application credits uses in its function.
function : ∀ (Γ : Telescope) (f a : Term) (ref : Credit.Reference), Credit.Normal(typing, whnf;
    Σ; U; Γ; f a) → Credit.Path(typing, whnf; Σ; U; Γ; f; ref) → Credit.Path(typing, whnf; Σ; U;
    Γ; f a; ref)
-- The head's convention and the domain at this call determine argument credit.
argument : ∀ (Γ : Telescope) (f a : Term) (ref : Credit.Reference), Credit.Normal(typing, whnf;
    Σ; U; Γ; f a) → Argument(typing, whnf; Σ; U; Γ; f; ref) → Credit.Path(typing, whnf; Σ; U; Γ;
    a; ref) → Credit.Path(typing, whnf; Σ; U; Γ; f a; ref)
-- Uses in the opened body refer back to the outer context.
lambda : ∀ (Γ : Telescope) (A b : Term) (x : Name) (ref : Credit.Reference),
    Credit.Normal(typing, whnf; Σ; U; Γ; λ y : A · b) → x fresh for Γ → ¬(x free in λ y : A · b)
    → ref ≠ binder(x) → Credit.Path(typing, whnf; Σ; U; Γ, x : A; b[x/y]; ref) →
    Credit.Path(typing, whnf; Σ; U; Γ; λ y : A · b; ref)
```

### Credit.Occurs

A reading and a returned proof both unfold Γ's definitions before testing liveness or argument positions. In particular, a bracket [d] with d := h reads h.

```text
Credit.Occurs (typing : TermRelation) (whnf : Credit.Expose) (Σ : Signature) (U : Nat) (Γ :
    Telescope) (e : Term) (ref : Credit.Reference) :=
  Credit.Path(typing, whnf; Σ; U; Γ; unfoldDefinitions(Γ, e); ref)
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
  case i of
    | 0 ↦ 0
    | n + 1 ↦ succ(ofNat(n))
```

### Level.wf

A level is in scope when each of its parameters is among the item's U parameters.

```text
Level.wf (U : Nat) (l : Level) :=
  case l of
    | 0 ↦ True
    | param(i) ↦ i < U
    | succ(u) ↦ levelWF(U, u)
    | max(u, v) ↦ levelWF(U, u) ∧ levelWF(U, v)
    | imax(u, v) ↦ levelWF(U, u) ∧ levelWF(U, v)
```

### Level.instantiate

Substitute the levels of one universe instance for the parameters of a declaration.

```text
Level.instantiate (us : List Level) (l : Level) :=
  case l of
    | param(n) ↦ usₙ
    | succ(u) ↦ succ(instantiate(us, u))
    | max(u, v) ↦ max(instantiate(us, u), instantiate(us, v))
    | imax(u, v) ↦ imax(instantiate(us, u), instantiate(us, v))
    | 0 ↦ 0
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
  Sort 0
```

### Term.apps

The spine f a₁ … aₙ associates to the left.

```text
Term.apps (f : Term) (as : List Term) :=
  foldl(app, f, as)
```

### Term.all

Form Π x : A · B by closing the free name x in B.

```text
Term.all (x : Name) (A : Term) (B : Term) :=
  Π y : A · close(x, 0, B)
```

### Term.lambda

Form λ x : A · e by closing the free name x in e.

```text
Term.lambda (x : Name) (A : Term) (e : Term) :=
  λ y : A · close(x, 0, e)
```

### Term.lets

Form let x : A := a in e by closing x in the body.

```text
Term.lets (x : Name) (A : Term) (a : Term) (e : Term) :=
  let y : A := a in close(x, 0, e)
```

### Term.arrow

Form A → B. A locally closed B has no loose indices to shift under the binder.

```text
Term.arrow (A : Term) (B : Term) :=
  Π y : A · B
```

### Term.close

Close a free telescope name under `depth` binders.

```text
Term.close (x : Name) (depth : Nat) (t : Term) :=
  case t of
    | free(y) ↦ if y = x then bound(depth) else y
    | f a ↦ close(x, depth, f) close(x, depth, a)
    | Π y : A · B ↦ Π y : close(x, depth, A) · close(x, depth + 1, B)
    | λ y : A · b ↦ λ y : close(x, depth, A) · close(x, depth + 1, b)
    | let y : A := a in b ↦ let y : close(x, depth, A) := close(x, depth, a) in close(x, depth +
        1, b)
    | t ↦ t
```

### Term.openAt

Open one binder with a locally closed term. No shifting is needed for it.

```text
Term.openAt (a : Term) (depth : Nat) (t : Term) :=
  case t of
    | bound(i) ↦ if i = depth then a else bound(i)
    | f b ↦ openAt(a, depth, f) openAt(a, depth, b)
    | Π y : A · B ↦ Π y : openAt(a, depth, A) · openAt(a, depth + 1, B)
    | λ y : A · b ↦ λ y : openAt(a, depth, A) · openAt(a, depth + 1, b)
    | let y : A := v in b ↦ let y : openAt(a, depth, A) := openAt(a, depth, v) in openAt(a,
        depth + 1, b)
    | t ↦ t
```

### Term.subst

Substitute a for each free occurrence of x in a term.

```text
Term.subst (x : Name) (a : Term) (t : Term) :=
  case t of
    | free(y) ↦ if y = x then a else y
    | f b ↦ f[a/x] b[a/x]
    | Π y : A · B ↦ Π y : A[a/x] · B[a/x]
    | λ y : A · b ↦ λ y : A[a/x] · b[a/x]
    | let y : A := v in b ↦ let y : A[a/x] := v[a/x] in b[a/x]
    | t ↦ t
```

### Term.substMany

Simultaneous substitution replaces only free names, never bound indices.

```text
Term.substMany (σ : List (Name × Term)) (t : Term) :=
  case t of
    | free(x) ↦ lookup(x, σ) ?? x
    | f a ↦ f[σ] a[σ]
    | Π y : A · B ↦ Π y : A[σ] · B[σ]
    | λ y : A · b ↦ λ y : A[σ] · b[σ]
    | let y : A := a in b ↦ let y : A[σ] := a[σ] in b[σ]
    | t ↦ t
```

### Term.instantiateLevels

Instantiate all universe parameters in the sorts and constants of a term.

```text
Term.instantiateLevels (us : List Level) (t : Term) :=
  case t of
    | Sort u ↦ Sort instantiate(us, u)
    | c.⟨vs⟩ ↦ c.⟨[instantiate(us, l) | l ∈ vs]⟩
    | f a ↦ instantiateLevels(us, f) instantiateLevels(us, a)
    | Π y : A · B ↦ Π y : instantiateLevels(us, A) · instantiateLevels(us, B)
    | λ y : A · b ↦ λ y : instantiateLevels(us, A) · instantiateLevels(us, b)
    | let y : A := a in b ↦ let y : instantiateLevels(us, A) := instantiateLevels(us, a) in
        instantiateLevels(us, b)
    | t ↦ t
```

### Term.levelsWF

Every sort and every instance of a constant uses levels in the item's universe context.

```text
Term.levelsWF (U : Nat) (t : Term) :=
  case t of
    | bound(_) ↦ True
    | free(_) ↦ True
    | Sort u ↦ levelWF(U, u)
    | _.⟨us⟩ ↦ ∀ l ∈ us, levelWF(U, l)
    | f a ↦ levelsWF(U, f) ∧ levelsWF(U, a)
    | Π y : f · a ↦ levelsWF(U, f) ∧ levelsWF(U, a)
    | λ y : f · a ↦ levelsWF(U, f) ∧ levelsWF(U, a)
    | let y : A := a in b ↦ levelsWF(U, A) ∧ levelsWF(U, a) ∧ levelsWF(U, b)
```

### Term.locallyClosedAt

At depth n every bound index must refer to one of the enclosing binders.

```text
Term.locallyClosedAt (i : Nat) (t : Term) :=
  case i, t of
    | n, bound(i) ↦ i < n
    | _, free(_) ↦ True
    | _, _.⟨_⟩ ↦ True
    | _, Sort _ ↦ True
    | n, f a ↦ locallyClosedAt(n, f) ∧ locallyClosedAt(n, a)
    | n, Π y : A · B ↦ locallyClosedAt(n, A) ∧ locallyClosedAt(n + 1, B)
    | n, λ y : A · B ↦ locallyClosedAt(n, A) ∧ locallyClosedAt(n + 1, B)
    | n, let y : A := a in b ↦ locallyClosedAt(n, A) ∧ locallyClosedAt(n, a) ∧ locallyClosedAt(n
        + 1, b)
```

### Term.occurs

The name x occurs free in the term.

```text
Term.occurs (x : Name) (t : Term) :=
  case t of
    | free(y) ↦ y = x
    | f a ↦ x free in f ∨ x free in a
    | Π y : f · a ↦ x free in f ∨ x free in a
    | λ y : f · a ↦ x free in f ∨ x free in a
    | let y : A := a in b ↦ x free in A ∨ x free in a ∨ x free in b
    | _ ↦ False
```

### Term.constant

The term mentions the signature constant c at some universe instance.

```text
Term.constant (c : Name) (t : Term) :=
  case t of
    | d.⟨_⟩ ↦ d = c
    | f a ↦ c occurs as a constant in f ∨ c occurs as a constant in a
    | Π y : f · a ↦ c occurs as a constant in f ∨ c occurs as a constant in a
    | λ y : f · a ↦ c occurs as a constant in f ∨ c occurs as a constant in a
    | let y : A := a in b ↦ c occurs as a constant in A ∨ c occurs as a constant in a ∨ c occurs
        as a constant in b
    | _ ↦ False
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
  case C, t of
    | hole, a ↦ a
    | appLeft(C, b), a ↦ C[a] b
    | appRight(b, C), a ↦ b C[a]
    | piDomain(C, B), a ↦ Π y : C[a] · B
    | piBody(x, A, C), a ↦ Π x : A · C[a]
    | lamDomain(C, b), a ↦ λ y : C[a] · b
    | lamBody(x, A, C), a ↦ λ x : A · C[a]
    | letType(C, v, b), a ↦ let y : C[a] := v in b
    | letValue(A, C, b), a ↦ let y : A := C[a] in b
    | letBody(x, A, v, C), a ↦ let x : A := v in C[a]
```

### TermContext.binders

The binder telescope of C lists the variables and definitions in scope at its hole.

```text
TermContext.binders (C : TermContext) :=
  case C of
    | hole ↦ []
    | appLeft(C, _) ↦ binders(C)
    | appRight(_, C) ↦ binders(C)
    | piDomain(C, _) ↦ binders(C)
    | lamDomain(C, _) ↦ binders(C)
    | letType(C, _, _) ↦ binders(C)
    | letValue(_, C, _) ↦ binders(C)
    | piBody(x, A, C) ↦ [⟨x : A⟩] ⧺ binders(C)
    | lamBody(x, A, C) ↦ [⟨x : A⟩] ⧺ binders(C)
    | letBody(x, A, v, C) ↦ [⟨x : A := v⟩] ⧺ binders(C)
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
  case x of
    | note ↦ 0
    | suffices ↦ 1
    | choose ↦ 2
    | take ↦ 3
    | Exists ↦ 5
    | Not ↦ 6
    | False ↦ 7
    | Eq ↦ 8
    | Eq.refl ↦ 9
```

### Builtin.term

Use a builtin constant at the given universe instance.

```text
Builtin.term (b : Builtin) (us : List Level) :=
  Builtin.name(b).⟨us⟩
```

### Builtin.existsTerm

Build Exists A P at the universe level of A.

```text
Builtin.existsTerm (u : Level) (A : Term) (P : Term) :=
  Exists.⟨u⟩ A P
```

### Builtin.eqTerm

Build Eq A a b at the universe level of A.

```text
Builtin.eqTerm (u : Level) (A : Term) (a : Term) (b : Term) :=
  Eq.⟨u⟩ A a b
```

### Builtin.notTerm

Build the host term Not G.

```text
Builtin.notTerm (G : Term) :=
  Not G
```

## Names Chapter 6 uses

*Not yet mechanized.* Chapter 6 uses a relation and two closers that the private metatheory at
commit 59b079d45 does not define.

- **Reducible conversion.** F ≡ᵣ G is conversion that unfolds only the definitions the language
  registers as reducible. The source judgments supply it, and their contract requires every
  reducible conversion to be a conversion, so a check by ≡ᵣ is stricter than one by ≡. The
  language's list of reducible definitions and the judgment enter the private metatheory at
  commit 3736ceef6.
- **trans** and **evident** are closers the language registers: Language.closerTheory gives each
  a theory. trans proves the relation that a chain composes from the facts of its links ([Chapter 6, §6.4](6-derived-forms.md#64-chains)), and
  evident proves a claim by inspection from the facts it is given
  ([Chapter 6, §6.5](6-derived-forms.md#65-endings), [Chapter 6, §6.6](6-derived-forms.md#66-reasons)). Like every closer they
  are untrusted search, and J-Closer checks the type and the bounds of the term each returns,
  nothing else.[^closers]

[^closers]: In Arta Lean's manuscript reader `linarith`, `nlinarith` and `norm_num` find a proof
    that the check then often refuses, because the proof uses a lemma or an instance that the
    closer's list lacks. In tests `linarith` and `nlinarith` failed on every claim about natural
    numbers and on every equality, and `norm_num` on most claims. `omega` fails in the same way on
    some claims with `↔`, `%`, `/` or `∣`. Known nonconformance: a term in the brackets of `omega`
    counts there only if it names or quotes a fact that the proof has stated.
