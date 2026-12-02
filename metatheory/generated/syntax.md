[rules]: rules.md
[definitions]: definitions.md

# Abstract syntax

Each group of productions gives the types of its metavariables below the alternatives. Braces enclose a proof block or a list of branches. The brackets in κ[ts] belong to the closer syntax. A core let-definition names its equation explicitly. In Cases the for-list may be empty. The side field is some J or none. When it is none the stored reason R is unused and both the reason and by-clause disappear in surface syntax.

Fact references have already been resolved to names. The surface form `this` selects the last unmarked fact, and a quoted formula selects the last fact with that reading up to bound names, without unfolding. A marked fact still counts for hence and can be named in a closer’s brackets. The parser selects J-App only for an application with a closer argument. Other applications enter as terms.

Have and Suppose bind h in the continuation. Choose binds x there and in its property, and h in the continuation. Let binds x in its continuation, where a let-definition also binds its equation label. Split binds each label in the following parts, and each case arm binds its own names. [Inference rules][rules] · [Library and telescope definitions][definitions]

## Proof

A core proof p consists of the ten sentence forms below.

```text
Proof ::= have^m R h : φ by J · p
        | show R φ by J
        | suffices R φ by J · p
        | let x : A · p
        | suppose h : φ · p
        | choose R x : A, h : φ by J · p
        | take a · p
        | let x = a naming equation h · p
        | split {parts}
        | cases xs for vs via E bs (reason R, side sideJ) {arms}

  m : HaveMode
  R : Reason
  h x E : Name
  φ A a : Input
  J : JustificationForm
  p : Proof
  parts : List (SplitPart Proof)
  xs vs : List Name
  bs : List Input
  sideJ : Option JustificationForm
  arms : List (CaseArm Proof)
```

## HaveMode

The mode m determines whether the continuation must use the intermediate claim.

```text
HaveMode ::= arg
           | remark
```

## Reason

A reason R records its connective, the named facts and the citations.

```text
Reason ::= (word; facts; citations)

  word : Word
  facts : List Name
  citations : List Citation
```

## Input

Supplied readings are deliberately distinct from written parse trees.

```text
Input ::= written s
        | supplied e

  s : String
  e : Term
```

## JustificationForm

An obligation accepts a justification j or a proof block {p}.

```text
JustificationForm ::= j
                    | {p}

  j : Justification
  p : Proof
```

## SplitPart

A split part binds its label in the following parts and proves the corresponding field.

```text
SplitPart P ::= label : proof

  P : Type
  label : Name
  proof : P
```

## CaseArm

A case arm names its case and binds the listed names in its proof, in order.

```text
CaseArm P ::= caseName binders · proof

  P : Type
  caseName : Name
  binders : List Name
  proof : P
```

## Word

The connective tells whether the step must use some preceding fact.

```text
Word ::= plain
       | hence
```

## Citation

A citation names a library result, a data constant, or a local definition.

```text
Citation ::= result r
           | data f
           | definition x

  r f x : Name
```

## Justification

A justification j supplies a term, an application, a tuple or a closer call.

```text
Justification ::= t
                | c as
                | ⟨bs⟩
                | κ[ts]

  t : Input
  c : Head
  as : List Argument
  bs : List Component
  κ : Name
  ts : List Input
```

## Head

An application head c is a local fact or a library result at a universe instance.

```text
Head ::= h
       | r.⟨us⟩

  h r : Name
  us : List Level
```

## Argument

An application argument a is a term, a data hole or a closer call.

```text
Argument ::= t
           | _
           | κ[ts]

  t : Input
  κ : Name
  ts : List Input
```

## Component

A tuple component b is a term or a justification.

```text
Component ::= t
            | j

  t : Input
  j : Justification
```

## Rule and host constants

These are the values of `Builtin.type` at a symbolic universe u. At a use site with U universe parameters, u may use any of those parameters. The host syntax erases binder names and visibility. Fresh names display dependencies, and the types include every argument. The rule constants take the goal as written, except that Split and Take use the form exposed by weak-head reduction. In the semantics document, ¬φ abbreviates Not φ and x = d abbreviates Eq A x d.

```text
note : Π φ : Prop · Π G : Prop · φ → (φ → G) → G
suffices : Π φ : Prop · Π G : Prop · (φ → G) → φ → G
choose.⟨u⟩ : Π A : Sort u · Π P : A → Prop · Π G : Prop · Exists.⟨u⟩ A P → (Π x : A · P x → G) →
    G
take.⟨u⟩ : Π A : Sort u · Π P : A → Prop · Π x : A · P x → Exists.⟨u⟩ A P
Exists.⟨u⟩ : Π A : Sort u · (A → Prop) → Prop
Not : Prop → Prop
False : Prop
Eq.⟨u⟩ : Π A : Sort u · A → A → Prop
Eq.refl.⟨u⟩ : Π A : Sort u · Π x : A · Eq.⟨u⟩ A x x
```
