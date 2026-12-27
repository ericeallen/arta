# 5 Sentences

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The judgments, rules and one-sentence statements of this chapter are printed from the
private metatheory at commit 3736ceef6. Its `rules.md` prints the constructors of `Derivation`
in `Rules.lean` and `Reading` in `Syntax.lean`. Its `definitions.md` gives `HaveMode.Met`,
`Restated`, `UsesHypothesis` and `armContext`. [Appendix D](D-auxiliary-definitions.md) uses the
earlier private commit 59b079d45 except where it reprints the correction to equation marks.
The hand-written comments after Figures 5.5 and 5.7 explain
these four definitions. The comments and the rule statements add nothing to the rules.*

This chapter defines when a core proof proves a goal, and which host term it assembles. The core
has ten sentence forms (Chapter 3), and every sentence a book writes reaches this chapter through
a derived form of Chapter 6. A proof is accepted when its proof judgment has a derivation. The
term the derivation assembles is the proof's meaning. Under the hypotheses of Chapter 9, Theorem
T1⁺ gives it the goal as its type in the verifier. Formulas enter through one auxiliary judgment,
reading, whose rules are in Figure 5.1 and whose meaning is the reader contract of Chapter 4.

## 5.1 Judgments

Every judgment is made relative to three ambient parameters: a language L, which holds the
library's registrations (Appendix D, Language); a signature Σ of host declarations; and a universe
context U, the number of universe parameters of the item being checked. The rules write Σ and U
only where a premise uses them. A context Γ is a telescope, an ordered list of local entries, each
of them a variable, a fact or a definition (Appendix D, Entry and Telescope). The six judgments
are:

```text
Γ ⊢ p ⇐ G ⇝ e                       proof
Γ ⊢ₒ R ; J ⇐ ψ ⇝ e                  obligation
Γ ⊢ⱼ j ⇐ ψ ⇝ e                      justification
Γ ⊢ₐ a ⇐ A ⇝ e                      application argument
Γ ⊢ᵦ b ⇐ A ⇝ e                      tuple component
Σ; U; Γ ⊢ read[mode](input, E) = e  reading
```

The first says that in Γ the proof p proves the goal G and assembles the term e. The second says
that J, either a justification j or a block {p}, discharges an obligation to prove ψ for the reason
R and assembles e. The third says that the justification j assembles e, a term of type ψ. The
fourth and fifth say that an explicit argument a, or a component b of a tuple, supplies e at the
type A of its slot. The last says that reading an input in the given mode, at the expected type E
(some A, or none), yields e.

In every judgment the context, the subject and the expected type are inputs, and the assembled term
e is the output. In the five derivation judgments, ⇐ marks the expected type (a goal, an
obligation's formula, a domain or a field type) and ⇝ marks the assembled term e; no rule
synthesizes a type. The first five judgments are defined together, by the 21 rules of Figures 5.2
to 5.7, as one family of derivations; Chapter 9 proves soundness by induction over that family.
Reading has three rules of its own (Figure 5.1).

The assembled terms are host terms (Appendix D, Term). Besides the terms of their premises they use
four rule constants, note, suffices, choose and take, and the host constants Eq and Eq.refl, whose
types Chapter 3 gives.[^rule-constants] Exists occurs only in the obligation of Choose and the goal Take exposes.
Each rule wraps a fixed shape around the terms of its premises, so a sentence's term occurs
literally in its parent's. For example, Have assembles note F G e₁ (λ h : F · e₂) rather than the
β-redex it equals. The outline theorem T2 (Chapter 9) relies on these literal positions to attach
each sentence to its subterm.

**Notation.** The printed rules use the following conventions.

- Γ, x : A extends Γ by a variable or a fact, Γ, x : A := d by a definition, and a trailing
  [equation of x] marks the new fact as the equation of the definition x. Γ, Δ concatenates
  telescopes.
- Σ; U; Γ ⊢ a : A and Σ; U; Γ ⊢ a ≡ b are the source checker's typing and conversion judgments
  (Appendix C, Judgments). Σ; U; Γ ⊢ A : Prop is typing at Prop, "A is a type in Σ; U; Γ" says that
  A has some sort, and "A is data in Σ; U; Γ" says that the checker classifies A as data
  (Appendix C, Classification).
- `whnf[Σ; U](G)` is the weak-head normal form of G, under contract H5 (Appendix C).
- uses(Σ; U; Γ; e) is the credit e earns (Appendix D, Uses). "e uses local h in Σ; U; Γ" and
  "e uses global r in Σ; U; Γ" say that this credit includes the local fact h or the global
  result r, respectively.
- "R is met by e in Σ; U; Γ" is Language.met (Appendix D).
- B[d/y] opens the body B of a binder named y at d, and Δ[t/x] substitutes t for x in a telescope
  Δ. In f e… the arguments e… are applied to f in order. c.⟨us⟩ is the constant c at the universe
  instance us. |xs| is the length of xs, xsᵢ is its ith element counted from zero, and take(i, xs)
  is its prefix of length i.

## 5.2 Reading an input

Reading is the only way a written formula enters a derivation. Every written input in the later
figures reaches its derivation through a reading premise, in the rule itself or in an instance it
names (Appendix D), and every reading premise has one of two modes. Stated mode (read[stated])
reads what a sentence asserts: a claim, a supposition, a domain, a witness, a definiens or a
parameter of Cases. Raw mode (read[raw]) reads a term inside a justification.

**Figure 5.1: Reading an input.**

(Rd-written) A written input reads as the reader's answer, provided its parse tree is admissible in
the mode.

```text
admissible   if mode = stated then statedTree(Σ; L.names; Γ; s) else raw(Σ; Γ; s)
reads   read(Σ; U; L.reader; L.names; Γ; s, expected) = some e
─────────────────────────────────────────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](written s, expected) = e
```

(Rd-suppliedAt) A supplied term reads as itself at an expected type it has.

```text
typed   Σ; U; Γ ⊢ e : A
────────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, some A) = e
```

(Rd-suppliedInfer) A supplied term with no expected type reads as itself, provided it has a type.

```text
typed   Σ; U; Γ ⊢ e : A
──────────────────────────────────────────
Σ; U; Γ ⊢ read[mode](supplied e, none) = e
```

**Comments.**

**The answer is recorded.** Rd-written does not say how a formula is read. It records the answer
of read, and contract H6 (Appendix C) is all that the rules know of that answer: a reading at A has
type A, and a reading with no expected type has some type. Whether the reading is the one the
author meant is the question of Chapter 4, which no rule here can settle.

**Stated is stricter than raw.** A stated tree must satisfy statedTree, which excludes facts,
results and references from the written text. The restriction is on the text, not on the reading:
the reader may insert proof arguments, and only the stronger contract H6_proofArgument (Appendix C)
confines those outside instance-implicit positions to facts of Γ, at their exact formulas, that
occur in the reading. The language supplies raw and requires every stated parse tree to be raw
(Appendix D, Language), while the source judgments supply statedTree. Both parse-tree checks
remain parameters of the model, and no theorem of Chapter 9 depends on either check or on the
implication between them.

**Supplied inputs.** A supplied input is a host term with no text, and the rules check its type
and nothing else. Derived forms use it for what the text leaves implicit, such as the domain of
`Let x ∈ S`, which Chapter 6 takes from the goal.

## 5.3 Obligations

An obligation is a claim a sentence must prove, together with the reason the sentence gives for
it. Have, Show, Suffices and Choose each carry one, and so does the side condition of Cases.

**Figure 5.2: Obligations.**

(O-Just) A justification discharges an obligation when the term it assembles meets the reason.

```text
justifies   Γ ⊢ⱼ j ⇐ ψ ⇝ e
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; j ⇐ ψ ⇝ e
```

(O-Block) A block discharges an obligation when the term its proof assembles meets the reason.

```text
proves   Γ ⊢ p ⇐ ψ ⇝ e
meetsReason   R is met by e in Σ; U; Γ
──────────────────────────────────────
Γ ⊢ₒ R ; {p} ⇐ ψ ⇝ e
```

**Comments.**

**A reason is a claim about a term.** Both rules check the reason against the assembled term e,
not against the justification as written. Each name a reason gives must be a fact of Γ that e
uses, and each cited result a result that e uses. A cited data constant or local definition is met
when e uses a fact in the definition's normal form or one of its equations. The word hence
requires e to use some local fact. These clauses are Language.met and Credit.DefinitionMet
(Appendix D). The reason of a block is checked against the block's whole term.

**Credit is not mention.** What a term uses is decided by credit (Appendix D, Credit.Occurs), and
credit is narrower than occurrence. It is computed after head reduction (Credit.Step), with every
global fact kept opaque, so a fact that a redex discards earns nothing. And it counts only live
occurrences, whose types form neither types nor predicates (Credit.Live), at permitted positions
(Credit.Path). A citation that appears only in a type, or that the term mentions and then throws
away, therefore does not meet a reason.[^local-credit]

## 5.4 Justifications, arguments and components

A justification is the text after `:=`. It takes one of four forms (Chapter 3): a term, an
application of a fact or result to explicit arguments, a tuple, or a closer call.

**Figure 5.3: Justifications.**

(J-Term) A term justifies ψ when it reads at ψ.

```text
readsTerm   Σ; U; Γ ⊢ read[raw](t, some ψ) = e
──────────────────────────────────────────────
Γ ⊢ⱼ t ⇐ ψ ⇝ e
```

(J-App) An application justifies ψ when each written argument checks at its domain and the
completed application has type ψ.

```text
application   ApplicationInstance(Σ; U; Γ; c, as)
checksArguments   ∀ i < |application.values|, ∀ a A B, application.slotsᵢ = some a →
    productPrefix(application.headType, take(i, application.values)) = some (Π y : A · B) → Γ ⊢ₐ
    a ⇐ A ⇝ application.valuesᵢ
typed   Σ; U; Γ ⊢ c application.values… : ψ
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ⱼ c as ⇐ ψ ⇝ c application.values…
```

(J-Tuple) A tuple justifies ψ when ψ exposes a registered single-constructor type and each
component checks at its field, with earlier values substituted into later fields.

```text
tuple   TupleInstance(Σ; U; Γ; ψ)
termCount   |es| = |bs|
fieldCount   |bs| = |tuple.unit.fields|
checksFields   ∀ i < |bs|, Γ ⊢ᵦ bsᵢ ⇐ fieldsAt(tuple, es)ᵢ ⇝ esᵢ
────────────────────────────────────────────────────────────────────────────────
Γ ⊢ⱼ ⟨bs⟩ ⇐ ψ ⇝ tuple.unit.constructor.⟨tuple.unit.levels⟩ tuple.parameters… es…
```

(J-Closer) A closer call justifies ψ when its recorded term has type ψ in the restricted signature
and telescope and uses every fact, and every result outside Σ₀, that its bracketed readings credit.

```text
closer   CloserInstance(Σ; U; Γ; κ, ts, ψ)
typed   closer.signature; U; closer.restricted ⊢ e : ψ
usesFacts   ∀ h ∈ closer.facts, e uses local h in Σ; U; Γ
usesResults   ∀ r ∈ closer.results, e uses global r in Σ; U; Γ
──────────────────────────────────────────────────────────────
Γ ⊢ⱼ κ[ts] ⇐ ψ ⇝ e
```

**Figure 5.4: Arguments and components.**

(A-Term) A term argument supplies the term it reads as at its domain.

```text
readsArgument   Σ; U; Γ ⊢ read[raw](t, some A) = e
──────────────────────────────────────────────────
Γ ⊢ₐ t ⇐ A ⇝ e
```

(A-Hole) A hole supplies a recorded term at a data domain.

```text
dataType   A is data in Σ; U; Γ
typed   Σ; U; Γ ⊢ e : A
───────────────────────────────
Γ ⊢ₐ _ ⇐ A ⇝ e
```

(A-Closer) A closer call may supply an argument whose domain is a proposition.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ κ[ts] ⇐ A ⇝ e
────────────────────────────────
Γ ⊢ₐ κ[ts] ⇐ A ⇝ e
```

(A-ComponentTerm) A term component supplies the term it reads as at its field type.

```text
readsComponent   Σ; U; Γ ⊢ read[raw](t, some A) = e
───────────────────────────────────────────────────
Γ ⊢ᵦ t ⇐ A ⇝ e
```

(A-Just) Any justification may supply a component whose field type is a proposition.

```text
proposition   Σ; U; Γ ⊢ A : Prop
justifies   Γ ⊢ⱼ j ⇐ A ⇝ e
────────────────────────────────
Γ ⊢ᵦ j ⇐ A ⇝ e
```

**Comments.**

**Recorded terms.** Three rules accept a term they do not compute: the values at the implicit
positions of an application (J-App), the term filling a hole (A-Hole), and the term a closer
returns (J-Closer). Elaboration or a closer's search produces these terms, and the rules
check their types, and for a closer its scope, and nothing else about how they were found.

**Applications.** Neither the abstract syntax nor the premises of J-App require a closer call among
the arguments; the surface translation (Chapter 6) routes an application without one to J-Term.
ApplicationInstance (Appendix D) fixes the head, a local fact or a result that is not an
eliminator, and one value for each position. An argument in as fills each explicit position, and
each is checked at the domain left after the values before it, so later domains may depend on
earlier arguments.

**Holes stand for data.** A-Hole requires a data domain. A hole can supply an index or a function,
but never a proof, so every proof at an explicit position is either a term argument or a closer
call. A-Closer and A-Just are confined to propositions in turn, so a closer never supplies data.

**Closers are bounded twice.** A closer κ[t̄] is untrusted search, and CloserInstance (Appendix D)
bounds the search from both sides. Its bracketed readings fix K, the facts they credit, and the
results outside Σ₀ they credit. Its term is typed in a telescope restricted to K and the goal, and
in a signature closed over the base Σ₀, its declared theory, those results and the constants the
goal and that telescope mention. The last two premises of J-Closer then require the term to use each
of those facts and results, so a bracket is a promise as well as a permission. A name the brackets
write but their readings do not credit, and a result in Σ₀, carry no promise.[^closer-credit]

**Tuples.** A tuple ⟨b̄⟩ builds a value of a registered single-constructor type, such as a
conjunction or a structure, once weak-head reduction of ψ exposes that type. Only components
admit A-Just, so a component may be a whole justification, a nested tuple among them.

## 5.5 Claims

Three sentences prove a claim stated in the text: Have keeps it as a fact, Show closes the goal
with it, and Suffices proves that it implies the goal and then proves it.

**Figure 5.5: Claims.**

(Have) A proof of φ becomes the fact h for the continuation, which must use what the mode m
requires: h, h or a fact the claim restates, or nothing for a remark.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
fresh   h fresh for Γ
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e₁
continues   Γ, h : F ⊢ p ⇐ G ⇝ e₂
usesClaim   Met(m, uses(Σ; U; Γ, h : F; e₂), h, Restated(Σ; U; Γ; F, J, e₁))
────────────────────────────────────────────────────────────────────────────
Γ ⊢ have^m R h : φ by J · p ⇐ G ⇝ note F G e₁ (λ h : F · e₂)
```

(Show) An obligation for φ closes any goal definitionally equal to φ.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
sameGoal   Σ; U; Γ ⊢ F ≡ G
provesClaim   Γ ⊢ₒ R ; J ⇐ F ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ show R φ by J ⇐ G ⇝ e
```

(Suffices) An obligation for φ → G reduces the goal G to φ.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
provesReduction   Γ ⊢ₒ R ; J ⇐ F → G ⇝ e₁
continues   Γ ⊢ p ⇐ F ⇝ e₂
─────────────────────────────────────────────────────
Γ ⊢ suffices R φ by J · p ⇐ G ⇝ suffices F G e₁ e₂
```

**Comments.**

**Arguments, restatements and remarks.** A claim's continuation must use its fact h in argument
mode, h or a fact the claim restates in restating mode, and nothing for a remark (HaveMode.Met).
The disjunction in have^restate is the disjunction of Choose (Figure 5.6). A claim of formula F
restates the fact k of Γ when k's formula is F itself, as a term, or when the claim's
justification is a term that reads as k (Restated). [Chapter 6, §6.3](6-derived-forms.md#63-claims) gives an example.

**Equality, not identity.** Show compares the stated claim with the goal by the checker's
conversion, so a claim may state the goal with definitions folded or unfolded. Have and Suffices
read their claims at Prop and impose no comparison; instead, the obligation of Suffices, F → G,
links the claim to the goal.

## 5.6 Binders

Five sentences add an entry to the context. Let and Suppose open a product goal, Choose eliminates
an existential, Take introduces one, and LetDef defines a name.

**Figure 5.6: Binders.**

(Let) A fresh variable of a stated data type opens a product goal with a definitionally equal
domain.

```text
readsDomain   Σ; U; Γ ⊢ read[stated](domain, none) = A
typeDomain   A is a type in Σ; U; Γ
fresh   x fresh for Γ
exposesProduct   whnf[Σ; U](G) = (Π y : A' · B)
sameDomain   Σ; U; Γ ⊢ A ≡ A'
dataDomain   A is data in Σ; U; Γ
continues   Γ, x : A ⊢ p ⇐ B[x/y] ⇝ e
──────────────────────────────────────────────────────
Γ ⊢ let x : domain · p ⇐ G ⇝ λ x : A · e
```

(Suppose) A fresh fact of a stated proposition opens a product goal with a definitionally equal
domain.

```text
readsClaim   Σ; U; Γ ⊢ read[stated](φ, some Prop) = F
fresh   h fresh for Γ
exposesProduct   whnf[Σ; U](G) = (Π y : F' · B)
sameDomain   Σ; U; Γ ⊢ F ≡ F'
continues   Γ, h : F ⊢ p ⇐ B[h/y] ⇝ e
─────────────────────────────────────────────────────
Γ ⊢ suppose h : φ · p ⇐ G ⇝ λ h : F · e
```

(Choose) A proof of existence gives a witness and its property, and the continuation must use one
of them.[^choose-obligation]

```text
readsDomain   Σ; U; Γ ⊢ read[stated](domain, none) = A
typeDomain   Σ; U; Γ ⊢ A : Sort u
freshWitness   x fresh for Γ
readsProperty   Σ; U; Γ, x : A ⊢ read[stated](φ, some Prop) = F
freshFact   h fresh for Γ, x : A
provesExistence   Γ ⊢ₒ R ; J ⇐ Exists.⟨u⟩ A (λ x : A · F) ⇝ e₁
continues   Γ, x : A, h : F ⊢ p ⇐ G ⇝ e₂
usesWitnessOrFact   e₂ uses local x in Σ; U; Γ, x : A, h : F ∨ e₂ uses local h in Σ; U; Γ, x :
    A, h : F
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ choose R x : domain, h : φ by J · p ⇐ G ⇝ choose.⟨u⟩ A (λ x : A · F) G e₁ (λ x : A · λ h : F
    · e₂)
```

(Take) A witness for an existential goal leaves its property to prove.

```text
exposesExists   whnf[Σ; U](G) = Exists.⟨u⟩ A (λ y : A₁ · F)
readsWitness   Σ; U; Γ ⊢ read[stated](a, some A) = d
continues   Γ ⊢ p ⇐ F[d/y] ⇝ e
───────────────────────────────────────────────────────────
Γ ⊢ take a · p ⇐ G ⇝ take.⟨u⟩ A (λ y : A₁ · F) d e
```

(LetDef) A local definition and its marked equation extend the continuation's context.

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

**Comments.**

**Exposure, then conversion.** Let, Suppose and Take act on the goal's weak-head normal form, not
on the goal as written. Let and Suppose then compare the stated domain with the exposed one by
conversion. Weak-head reduction can stop before a binder that conversion would reach, and the
sentence then does not apply (Appendix C, Reading and setup).

**Let introduces data, Suppose a fact.** Let requires its domain to be data and Suppose its
proposition to be a proposition, so neither sentence can do the other's work, and a variable
cannot be introduced as a hypothesis, nor a hypothesis as a variable. Both assemble a plain λ, and
neither has an obligation or a reason.

**Choose must be used.** Choose requires the continuation to use the witness or its property. Its
domain is read at no expected type and must have some sort u, the universe at which Choose
instantiates Exists and choose. Take reads its witness at the domain A exposed by the goal, while
its term keeps the goal's own binder annotation A₁; the goal's typing makes the two convertible.

**Definitions are transparent, and named.** LetDef reads its definiens with no expected type and
accepts any type the checker gives it. The continuation sees x as a definition, so conversion may
unfold it, and sees the equation h : x = d with a mark that records whose equation it is. A
reason that cites x as a definition can be met through that mark (Credit.DefinitionMet). The
mark belongs to the fact h. The definition x := d carries no mark. Erasing the mark on h leaves
typing and equality unchanged in the verifier (Appendix C, Marks).

## 5.7 Splits and cases

Two sentences branch: Split proves each field of a single-constructor goal, and Cases applies a
registered eliminator.

**Figure 5.7: Splits and cases.**

(Split) Each part proves its field with the earlier parts in scope, and the assembled term nests a
note for each part around the constructor.

```text
split   SplitInstance(Σ; U; Γ; G, parts)
fieldCount   |es| = |parts|
provesParts   ∀ i < |parts|, Γ, take(i, split.instantiated) ⊢ partsᵢ.proof ⇐
    split.instantiatedᵢ.type ⇝ esᵢ
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ split {parts} ⇐ G ⇝ SplitInstance.assembled(split, es)
```

(Cases) Each arm proves its case under its binders, and the declared eliminator assembles the arms
with the motive, the targets and any side proof.

```text
casesInstance   CasesInstance(Σ; U; Γ; G, xs, vs, E, bs, arms)
sidePresent   (sideJ ≠ none ↔ casesInstance.side ≠ none) ∧ (sideTerm ≠ none ↔ casesInstance.side
    ≠ none)
provesSide   ∀ J e₀ Q, sideJ = some J → sideTerm = some e₀ → casesInstance.side = some Q → Γ ⊢ₒ
    R ; J ⇐ sideGoal(casesInstance, Q) ⇝ e₀
armCount   |es| = |arms|
provesArms   ∀ i < |arms|, armContext(casesInstance, i) ⊢ armsᵢ.proof ⇐ casesInstance.armGoalᵢ ⇝
    esᵢ
usesHypothesis   xs ≠ [] → UsesHypothesis(casesInstance, es)
────────────────────────────────────────────────────────────────────────────────────────────────
Γ ⊢ cases xs for vs via E bs (reason R, side sideJ) {arms} ⇐ G ⇝
    CasesInstance.assembled(casesInstance, sideTerm, es)
```

**Comments.**

**Registrations, one instance at a time.** Split and Cases depend on the language's registrations.
SplitInstance requires a registered single-constructor type, and CasesInstance a registered
eliminator, each at the universe instance it is used at (Appendix D). A use at another instance
needs its own registration. For a single-constructor type the library must ensure that the type and
its constructor share a declaration unit and that the constructor belongs to Σ₀ (Appendix C, Scope
notes); an eliminator need not belong to Σ₀.

**Later parts see earlier ones.** Each part of a Split is checked in Γ extended by the earlier
parts' instantiated fields, so a later part can cite an earlier part by its label. The assembled
term (SplitInstance.assembled) binds each part's proof with note and applies the constructor to
the bound names, which keeps every part's term at a literal position.

**Cases computes its arms.** CasesInstance derives the motive from the goal and the targets, and
from the eliminator each arm's binders, context and goal. An eliminator may declare one side
premise, a proposition about the targets that it needs besides the arms, and Cases takes that
premise as an obligation with the sentence's reason; sidePresent requires the side justification and
its term to be present exactly when the eliminator has a side premise. The for-list generalizes the
variables vs. Its telescope Δ holds them and every entry that depends on them or on the targets,
except the targets themselves; each arm sees Δ renamed and instantiated at its case, and the
assembled term applies the eliminator's result to Δ's nondefinition entries. Arm i is checked in
Γ extended by its binders, with the motive substituted, and its copy of Δ (armContext).

**Induction.** When Cases has targets, some arm's term uses a hypothesis that E declares
([Chapter 6, §6.12](6-derived-forms.md#612-cases-and-induction)). E declares x a hypothesis when x's type, its products exposed and opened at names
other than the motive's, concludes in E's motive applied to one argument for each target.

[^rule-constants]: Known nonconformance: Arta Lean's book reader builds a proof from the constants
    of its own module `ArtaReader/Rules.lean`. Among them are one for `Let` and one for `Suppose`,
    which this chapter assembles as a plain λ. No verdict depends on it.

[^local-credit]: Known nonconformance: Arta Lean's manuscript reader credits a local fact only when
    that binder occurs in the proof term, and credits a local definition only when the definition's
    binder or one of its marked equations occurs in the proof term (still checking syntactic
    occurrence rather than full head-reduced live credit; see
    [Chapter 6, §6.3](6-derived-forms.md#63-claims)). Arta Lean's book reader checks local fact
    use up to reducible type equality (`usesFact`), crediting any in-scope local fact whose type is
    reducibly definitionally equal to the type of a local occurring in the normalized proof term,
    and checks local definition use by definiens subexpression matching after expanding local
    definitions (`usesLocalValue`), crediting a local definition whenever its expanded definiens
    appears anywhere in the normalized proof term—even inside an implicit argument when the
    definition binder itself does not occur (as on an identical raw proof term whose implicit
    `Eq.symm` argument contains `v - u`, where only the book reader credits an unused local
    `w = v - u`). Settled in Round 1 of the Arta Lean in-sync plan (soundness — credit and
    closers). The certified check, which every `check` also runs, refuses a citation whose fact
    another fact of the same type replaces in the term. And the book reader refuses `By d` for a
    local definition d when the proof uses only its equation d_def; the manuscript reader accepts
    it.

[^closer-credit]: Known nonconformance: Arta Lean's manuscript reader collects every result constant
    outside Σ₀ (excluding base constants even when also classified as results, such as `Eq.symm`)
    and every local fact appearing anywhere in a closer's bracketed readings, including inside
    implicit and typeclass-instance arguments, and requires the closer's term to use each of them.
    Under [Appendix D](D-auxiliary-definitions.md) (`CloserInstance.resultsExact` and
    `Credit.Argument`), an argument credits a fact or result only at an explicit position. For Arta
    Lean's book reader, which accepts `by …` tactic scripts without `J-Closer`'s restriction or
    credit checks, see [Chapter 6, §6.2](6-derived-forms.md#62-justifications).

[^choose-obligation]: Known nonconformance: Arta Lean's manuscript reader constructs a `Choose`
    obligation's formula and raw justification expected type as Exists A (λ x : A · F) from the
    stated domain and property, as Figure 5.6 requires. Arta Lean's book reader validates the
    stated claim against Exists A (λ x : A · F), but its reading observer records the inferred type
    of the witness proof term instead of Exists A (λ x : A · F), leaving defined existential
    aliases and local predicates un-unfolded in the observed obligation formula and raw expected
    type. Settled in Round 7 of the Arta Lean in-sync plan (Chapter 6, §§6.8–6.13).
