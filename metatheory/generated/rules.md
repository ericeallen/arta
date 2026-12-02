[host]: host.md
[syntax]: syntax.md
[definitions]: definitions.md
[applicationinstance]: definitions.md#applicationinstance
[tupleinstance]: definitions.md#tupleinstance
[closerinstance]: definitions.md#closerinstance
[splitinstance]: definitions.md#splitinstance
[casesinstance]: definitions.md#casesinstance
[tupleinstanceassembled]: definitions.md#tupleinstanceassembled
[splitinstanceassembled]: definitions.md#splitinstanceassembled
[casesinstanceassembled]: definitions.md#casesinstanceassembled
[languagemet]: definitions.md#languagemet
[reading-and-setup]: host.md#reading-and-setup

# Inference rules

The five turnstiles distinguish a proof (⊢), an obligation (⊢ₒ), a justification (⊢ⱼ), an application argument (⊢ₐ), and a tuple component (⊢ᵦ). Figures 4–6 give each of the 21 derivation rules its own label. A-Term checks a term as an application argument and A-ComponentTerm checks one as a tuple component. Only a tuple component admits A-Just. Read the named premises above each line and the conclusion below it. Metavariables range over the rule. All Arta judgments share a host H, a language L, a signature Σ and the item’s universe context U. A parameter at index i is in scope when i < U.

In `read[mode](input, expected)`, true (stated) and false (raw) select parse-tree checks for written inputs. The expected type is some A or none. B[d/y] opens the body of an erased binder named y for display. A trailing … applies a list of arguments in order. A constant’s .⟨ ⟩ lists its universe instance. [When a reason is met][languagemet] · [Grammar][syntax] · [Definitions and assembly][definitions] · [Host contracts][host]

## O-Just

A justification discharges the obligation when its term meets the reason.

```text
justifies   Γ ⊢ⱼ j ⇒ e : ψ
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; j ⇐ ψ ⇝ e
```

## O-Block

A block discharges the obligation when its proof term meets the reason.

```text
proves   Γ ⊢ p ⇐ ψ ⇝ e
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; {p} ⇐ ψ ⇝ e
```

## J-Term

Read the term at the expected type.

```text
readsTerm   Σ; U; Γ ⊢ read[raw](t, some ψ) = e
──────────────────────────────────────────────
Γ ⊢ⱼ t ⇒ e : ψ
```

## J-App

Check each explicit argument at its instantiated domain and type the completed application.

```text
application   ApplicationInstance H L Σ U Γ c as
checksArguments   ∀ (i : Nat), i < List.length application.values → ∀ (a : Argument), ∀ (A :
    Term), ∀ (B : Term), application.slots[i]! = some a → productPrefix application.headType
    (List.take i application.values) = some (Π y : A · B) → Γ ⊢ₐ a ⇒ application.values[i]! ⇐ A
typed   Σ; U; Γ ⊢ c application.values… : ψ
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ⱼ c as ⇒ c application.values… : ψ
```

[ApplicationInstance][applicationinstance]

## J-Tuple

Check the components in order, substituting earlier values into later field types.

```text
tuple   TupleInstance H L Σ U Γ ψ
termCount   List.length es = List.length bs
fieldCount   List.length bs = List.length tuple.unit.fields
checksFields   ∀ (i : Nat), i < List.length bs → Γ ⊢ᵦ bs[i]! ⇒ es[i]! ⇐ (TupleInstance.fieldsAt
    tuple es)[i]!
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ⱼ ⟨bs⟩ ⇒ tuple.unit.constructor.⟨tuple.unit.levels⟩ (tuple.parameters ++ es)… : ψ
```

[TupleInstance][tupleinstance] · [Assembly equation][tupleinstanceassembled]

## J-Closer

Type the recorded term in the restricted signature and telescope and require every bracketed dependency.

```text
closer   CloserInstance H L Σ U Γ κ ts ψ
typed   closer.signature; U; closer.restricted ⊢ e : ψ
usesFacts   ∀ (h : Name), h ∈ closer.facts → h free in e
usesResults   ∀ (r : Name), r ∈ closer.results → r occurs as a constant in e
────────────────────────────────────────────────────────────────────────────
Γ ⊢ⱼ κ[ts] ⇒ e : ψ
```

[CloserInstance][closerinstance]

## A-Term

Read the explicit argument at its expected type.

```text
readsArgument   Σ; U; Γ ⊢ read[raw](t, some A) = e
──────────────────────────────────────────────────
Γ ⊢ₐ t ⇒ e ⇐ A
```

## A-Hole

Fill a data hole with a recorded term of the expected type.

```text
dataType   ¬(Σ; U; Γ ⊢ A : Prop)
typed   Σ; U; Γ ⊢ e : A
────────────────────────────────
Γ ⊢ₐ _ ⇒ e ⇐ A
```

## A-Closer

A closer may supply an argument whose type is a proposition.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ κ[ts] ⇒ e : A
────────────────────────────────
Γ ⊢ₐ κ[ts] ⇒ e ⇐ A
```

## A-ComponentTerm

A-Term also reads a term at the expected type of a tuple component.

```text
readsComponent   Σ; U; Γ ⊢ read[raw](t, some A) = e
───────────────────────────────────────────────────
Γ ⊢ᵦ t ⇒ e ⇐ A
```

## A-Just

A justification may supply a proposition-valued tuple component.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ j ⇒ e : A
────────────────────────────────
Γ ⊢ᵦ j ⇒ e ⇐ A
```

## Have

Bind the proof of φ as h in p, requiring p to use h in argument mode.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
fresh   h fresh for Γ
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e₁
continues   Γ, h : F ⊢ p ⇐ G ⇝ e₂
usesClaim   m = remark ∨ h free in e₂
────────────────────────────────────────────────────────────
Γ ⊢ have^m R h : φ by J · p ⇐ G ⇝ note F G e₁ (λ h : F · e₂)
```

## Show

An obligation for the stated claim closes a definitionally equal goal.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
sameGoal   Σ; U; Γ ⊢ F ≡ G
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ show R φ by J ⇐ G ⇝ e
```

## Suffices

Justify the reduction from G to φ and prove φ in the continuation.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
provesReduction   Γ ⊢ₒ R ; J ⇐ F → G ⇝ e₁
continues   Γ ⊢ p ⇐ F ⇝ e₂
─────────────────────────────────────────────────────
Γ ⊢ suffices R φ by J · p ⇐ G ⇝ suffices F G e₁ e₂
```

## Let

Open a product goal at a fresh data variable of the stated domain.

```text
readsDomain   Σ; U; Γ ⊢ read[stated](domain, none) = A
typeDomain   A is a type in Σ; U; Γ
fresh   x fresh for Γ
exposesProduct   whnf[Σ; U](G) = (Π y : A' · B)
sameDomain   Σ; U; Γ ⊢ A ≡ A'
dataDomain   ¬(Σ; U; Γ ⊢ A : Prop)
continues   Γ, x : A ⊢ p ⇐ B[x/y] ⇝ e
──────────────────────────────────────────────────────
Γ ⊢ let x : domain · p ⇐ G ⇝ λ x : A · e
```

## Suppose

Open a product goal at a fresh hypothesis of the stated proposition.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
fresh   h fresh for Γ
exposesProduct   whnf[Σ; U](G) = (Π y : F' · B)
sameDomain   Σ; U; Γ ⊢ F ≡ F'
continues   Γ, h : F ⊢ p ⇐ B[h/y] ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ suppose h : φ · p ⇐ G ⇝ λ h : F · e
```

## Choose

Prove existence, then use the witness or its property in the continuation.

```text
readsDomain   Σ; U; Γ ⊢ read[stated](domain, none) = A
typeDomain   Σ; U; Γ ⊢ A : Sort u
freshWitness   x fresh for Γ
readsProperty   Σ; U; Γ, x : A ⊢ read[stated](φ, some Prop) = F
freshFact   h fresh for Γ, x : A
provesExistence   Γ ⊢ₒ R ; J ⇐ Exists.⟨u⟩ A (λ x : A · F) ⇝ e₁
continues   Γ, x : A, h : F ⊢ p ⇐ G ⇝ e₂
usesWitnessOrFact   x free in e₂ ∨ h free in e₂
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ choose R x : domain, h : φ by J · p ⇐ G ⇝ choose.⟨u⟩ A (λ x : A · F) G e₁ (λ x : A · λ h : F
    · e₂)
```

## Take

Read a witness for an existential goal and prove the predicate at that witness.

```text
exposesExists   whnf[Σ; U](G) = Exists.⟨u⟩ A (λ y : A₁ · F)
readsWitness   Σ; U; Γ ⊢ read[stated](a, some A) = d
continues   Γ ⊢ p ⇐ F[d/y] ⇝ e
───────────────────────────────────────────────────────────
Γ ⊢ take a · p ⇐ G ⇝ take.⟨u⟩ A (λ y : A₁ · F) d e
```

## LetDef

Extend the continuation with a local definition and its marked equation.

```text
readsValue   Σ; U; Γ ⊢ read[stated](a, none) = d
typed   Σ; U; Γ ⊢ d : A
freshName   x fresh for Γ
freshEquation   h fresh for Γ, x : A := d
continues   Γ, x : A := d, h : Eq.⟨u⟩ A x d [equation of x] ⊢ p ⇐ G ⇝ e
typeDomain   Σ; U; Γ ⊢ A : Sort u
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ let x = a naming equation h · p ⇐ G ⇝ let x : A := d in note (Eq.⟨u⟩ A x d) G (Eq.refl.⟨u⟩ A
    x) (λ h : Eq.⟨u⟩ A x d · e)
```

## Split

Prove each field with the preceding field proofs available by name, then nest a note for each proof around the constructor applied to those names.

```text
split   SplitInstance H L Σ U Γ G parts
fieldCount   List.length es = List.length parts
provesParts   ∀ (i : Nat), i < List.length parts → Γ ++ List.take i split.instantiated ⊢
    parts[i]!.proof ⇐ split.instantiated[i]!.type ⇝ es[i]!
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ split {parts} ⇐ G ⇝ SplitInstance.assembled split es
```

[SplitInstance][splitinstance] · [Assembly equation][splitinstanceassembled]

## Cases

Apply the declared eliminator to the motive, arm proofs, targets and any side proof in declaration order, then apply the result to the nondefinition entries of Δ. With no side condition, sidePresent forces both side inputs to be absent.

```text
casesInstance   CasesInstance H L Σ U Γ G xs vs E bs arms
sidePresent   Option.isSome sideJ = Option.isSome casesInstance.side ∧ Option.isSome sideTerm =
    Option.isSome casesInstance.side
provesSide   ∀ (J : JustificationForm), ∀ (e₀ : Term), ∀ (Q : Term), sideJ = some J → sideTerm =
    some e₀ → casesInstance.side = some Q → Γ ⊢ₒ R ; J ⇐ CasesInstance.sideGoal casesInstance Q
    ⇝ e₀
armCount   List.length es = List.length arms
provesArms   ∀ (i : Nat), i < List.length arms → Γ ++
    Telescope.substMany [(casesInstance.declaration.motiveName, casesInstance.motive)]
      casesInstance.armBinders[i]! ++
  casesInstance.armDelta[i]! ⊢ arms[i]!.proof ⇐ casesInstance.armGoal[i]! ⇝ es[i]!
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ cases xs for vs via E bs (reason R, side sideJ) {arms} ⇐ G ⇝ CasesInstance.assembled
    casesInstance sideTerm es
```

[CasesInstance][casesinstance] · [Assembly equation][casesinstanceassembled]

## Reading an input

The language supplies raw and the host supplies statedTree. The document requires stated inputs to be raw, with no fact, result or reference. The model leaves this implication and its implementation open. [Reading contracts][reading-and-setup]

### Rd-written

Check the parse tree and record the host reader's answer.

```text
admissible   if mode = true then H.statedTree Σ L.names Γ s else L.raw Σ Γ s
reads   H.read Σ U L.reader L.names Γ s expected = some e
────────────────────────────────────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](written s, expected) = e
```

### Rd-suppliedAt

Check the supplied term against A.

```text
typed   Σ; U; Γ ⊢ e : A
────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, some A) = e
```

### Rd-suppliedInfer

Record a type for the supplied term.

```text
typed   Σ; U; Γ ⊢ e : A
──────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, none) = e
```
